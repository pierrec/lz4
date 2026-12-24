import Lz4.Spec.HC
import Lz4.Go.Fast
/-! The Go around the HC match finder: `compressBlockHC`, `hcDepth`, `next`, `longer`, `after`, `until` and `encodeHC` in `block.go` and
`hc_asm.go`, copied by hand, so a reviewer has to compare them. No dictionary: `t.start` is 0. `dst[:di]` is a list, and a store past
`len(dst)` is a panic, which `recoverBlock` turns into an error. -/
namespace Lz4.Hc
open Lz4.Block (Byte)
open Fmt (b nib ext encSeq encLast)
open Lz4.Enc (piece bound Result Good Seqs Valid)

/-! ## The Go code -/
/-- `m.pos + m.mLen` -/
@[reducible] def Match.stop (m : Match) : Nat := m.pos + m.len
/-- `after`: `gap` is never negative. -/
def Match.after (m m1 : Match) : Match :=
  let gap := m.pos - m1.pos
  if gap < 18 then
    let d := min (min m1.len 18) (gap + m.len - 4) - gap
    if 0 < d then ⟨m.pos + d, m.len - d, m.off⟩ else m
  else m
/-- `until` -/
def Match.until (m : Match) (pos : Nat) : Match := { m with len := min m.len (pos - m.pos) }

/-- `for ; l >= 0xFF; l -= 0xFF { … }`, and the byte after it. -/
def extGo (cap : Nat) : Nat → List Byte → Nat → Option (List Byte)
  | 0, _, _ => none
  | n + 1, d, l => if cap ≤ d.length then none else if 255 ≤ l then extGo cap n (d ++ [b 255]) (l - 255) else some (d ++ [b l])
/-- `encodeHC` of one match. -/
def encodeHC (cap : Nat) (src d : List Byte) (anchor : Nat) (m : Match) : Option (List Byte) :=
  let mLen := m.len - 4
  let lLen := m.pos - anchor
  if cap ≤ d.length then none else
  let d := d ++ [b ((if lLen < 15 then lLen * 16 else 240) + if mLen < 15 then mLen else 15)]
  (if lLen < 15 then some d else extGo cap (lLen + 1) d (lLen - 15)).bind fun d =>
  if cap < d.length + lLen + 2 then none else
  let d := d ++ piece src anchor lLen ++ [b (m.off % 256), b (m.off / 256)]
  if mLen < 15 then some d else extGo cap (mLen + 1) d (mLen - 15)

/-- `encodeHC`, with the new `anchor`. -/
def encodeAll (cap : Nat) (src : List Byte) : List Byte → Nat → List Match → Option (List Byte × Nat)
  | d, anchor, [] => some (d, anchor)
  | d, anchor, m :: ml => (encodeHC cap src d anchor m).bind fun d => encodeAll cap src d m.stop ml

/-- `hcDepths` -/
def hcDepths : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 16]
/-- `hcDepth`. `bits.Len32(n)` is `Nat.log2 n + 1` if `n` is not 0. -/
def hcDepth (level : Nat) : Nat × Bool :=
  if level = 0 then (16, true) else
  if level < 512 then (level, false) else
  (hcDepths.getD (min (Nat.log2 (level / 512) + 1) 9 - 1) 0, true)

abbrev Next := List Byte → Tabs → (start si low sn longest depth room : Nat) → Found
variable (find : Next)

/-- `p - winSize`, or 0. -/
@[irreducible] def back (p : Nat) : Nat := p - 65536
/-- `next`: the matches, `from` and the tables. `from` is never negative, so `max` with `si-winSize` is one with that or 0. -/
def next (src : List Byte) (t : Tabs) (start si low sn longest depth room : Nat) : List Match × Nat × Tabs :=
  let f := find src t (max start (back si)) si low sn longest depth room
  (f.ml, f.searched + 1, f.t)
/-- `longer` -/
def longer (src : List Byte) (t : Tabs) (start si low sn longest depth : Nat) : Match × Nat × Tabs :=
  if sn ≤ si then (⟨0, 0, 0⟩, start, t) else
  match next find src t start si low sn longest depth 1 with
  | (ml, start, t) => (ml.headD ⟨0, 0, 0⟩, start, t)

/-- Where the loop of `compressBlockHC` is: at its top, at `search2`, or at `search3`, with the matches that it may still use. -/
inductive At | top | search2 (m0 m1 : Match) | search3 (m1 m2 : Match)

/-- The loop of `compressBlockHC`, with `dst[:di]`, `from`, `anchor` and `credit`. `none` is a panic. `fuel` only shows Lean that it ends. -/
def loop (src : List Byte) (cap sn depth : Nat) (lookahead : Bool) : Nat → List Byte → Tabs → (start anchor credit : Nat) → At → Option (List Byte × Nat)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, d, t, start, anchor, credit, .top =>
    if sn ≤ anchor then some (d, anchor) else
    if credit = 0 then
      match next find src t start anchor anchor sn 3 depth 64 with
      | (ml, start, t) =>
        (encodeAll cap src d anchor ml).bind fun (d, anchor) =>
        if ml.length < 64 then some (d, anchor) else
        loop src cap sn depth lookahead fuel d t start anchor (if lookahead then 1 else 0) .top
    else
    match longer find src t start anchor anchor sn 3 depth with
    | (m1, start, t) =>
      if m1.len = 0 then some (d, anchor) else
      loop src cap sn depth lookahead fuel d t start anchor credit (.search2 m1 m1)
  | fuel + 1, d, t, start, anchor, credit, .search2 m0 m1 =>
    match longer find src t start (m1.stop - 2) m1.pos sn m1.len depth with
    | (m2, start, t) =>
      if m2.len = 0 then
        (encodeHC cap src d anchor m1).bind fun d =>
        loop src cap sn depth lookahead fuel d t start m1.stop (credit - 1) .top
      else
        let credit := min (credit + 3) 16
        let m1 := if m0.pos < m1.pos ∧ m2.pos < m1.pos + m0.len then m0 else m1
        if m2.pos < m1.pos + 3 then loop src cap sn depth lookahead fuel d t start anchor credit (.search2 m0 m2)
        else loop src cap sn depth lookahead fuel d t start anchor credit (.search3 m1 m2)
  | fuel + 1, d, t, start, anchor, credit, .search3 m1 m2 =>
    let m2 := m2.after m1
    match longer find src t start (m2.stop - 3) m2.pos sn m2.len depth with
    | (m3, start, t) =>
      if m3.len = 0 then
        (encodeAll cap src d anchor [m1.until m2.pos, m2]).bind fun (d, anchor) =>
        loop src cap sn depth lookahead fuel d t start anchor credit .top
      else
        let stop := m1.stop
        if m3.pos < stop + 3 then
          if m3.pos < stop then loop src cap sn depth lookahead fuel d t start anchor credit (.search3 m1 m3) else
          let m2 := if m2.pos < stop then
              let m2 : Match := ⟨stop, m2.len - (stop - m2.pos), m2.off⟩
              if m2.len < 4 then m3 else m2
            else m2
          (encodeHC cap src d anchor m1).bind fun d =>
          loop src cap sn depth lookahead fuel d t start stop credit (.search2 m2 m3)
        else
          (encodeHC cap src d anchor (m1.until m2.pos)).bind fun d =>
          loop src cap sn depth lookahead fuel d t start (m1.until m2.pos).stop credit (.search3 m2 m3)

/-- `compressBlockHC` for `len(dst) = cap`. `chain` is what the table was left with; `hashTable` has been cleared. -/
def compressBlockHC (chain : Nat → Nat) (src : List Byte) (cap level : Nat) : Result :=
  let notCompressible : Bool := decide (cap < bound src.length)
  let sn := src.length - 14
  let depth := (hcDepth level).1
  match (if src.length ≤ 14 then some ([], 0) else loop find src cap sn depth (hcDepth level).2 (2 * src.length + 2) [] ⟨fun _ => 0, chain⟩ 0 0 (if (hcDepth level).2 then 16 else 0) .top) with
  | none => .short
  | some (d, anchor) =>
    if 14 < src.length ∧ notCompressible ∧ d.length = 0 then .incompressible else
    if cap ≤ d.length then .short else
    let l := src.length - anchor
    match (if l < 15 then some (d ++ [b (l * 16)]) else extGo cap (l + 1) (d ++ [b 0xF0]) (l - 15)) with
    | none => .short
    | some d =>
      if notCompressible ∧ anchor ≤ d.length then .incompressible else
      if cap < d.length + src.length - anchor then .short else
      .block (d ++ src.drop anchor)

/-! ## Proofs -/
/-! ### The tables -/
def Tabs.setHash (t : Tabs) (h p : Nat) : Tabs := { t with hash := fun i => if i = h then p else t.hash i }
def Tabs.setChain (t : Tabs) (p v : Nat) : Tabs := { t with chain := fun i => if i = p % 65536 then v else t.chain i }
theorem Tabs.Ok.mono {t S a b'} (h : Tabs.Ok t S a) (hab : a ≤ b') : Tabs.Ok t S b' :=
  ⟨fun p hp => Nat.lt_of_lt_of_le (h.lt p hp) hab, h.hash, fun p hp hl => h.chain p hp (by omega)⟩
theorem Tabs.Ok.setHash {t S a} (h : Tabs.Ok t S a) {i p} (hp : S p) : Tabs.Ok (t.setHash i p) S a := by
  refine ⟨h.lt, fun j hj => ?_, h.chain⟩
  simp only [Tabs.setHash]; split
  · exact .inr hp
  · exact h.hash j hj
theorem Tabs.Ok.setChain {t S a} (h : Tabs.Ok t S a) {p v} (hp : a ≤ p) (hv : v = 0 ∨ S v) : Tabs.Ok (t.setChain p v) (fun q => S q ∨ q = p) (p + 1) := by
  refine ⟨fun q hq => ?_, fun j hj => (h.hash j hj).imp id .inl, fun q hq hl => ?_⟩
  · rcases hq with hq | hq
    · have := h.lt q hq; omega
    · omega
  · simp only [Tabs.setChain]
    rcases hq with hq | hq
    · have := h.lt q hq
      rw [ite_eq_right (by omega)]
      exact (h.chain q hq (by omega)).imp id fun ⟨a, b⟩ => ⟨.inl a, b⟩
    · subst hq; rw [ite_eq_left rfl]
      exact hv.imp id fun hv => ⟨.inl hv, by have := h.lt v hv; omega⟩

/-! ### What Go writes -/
theorem extGo_ok {cap} : ∀ n d l, l < n → match extGo cap n d l with
    | some r => r = d ++ (List.replicate (l / 255) (b 255) ++ [b (l % 255)]) ∧ r.length ≤ cap
    | none => cap ≤ d.length + l / 255 := by
  intro n
  induction n with
  | zero => intro d l h; omega
  | succ n ih =>
    intro d l h
    simp only [extGo]
    by_cases c : cap ≤ d.length
    · rw [ite_eq_left c]; dsimp only; omega
    · rw [ite_eq_right c]
      by_cases c' : 255 ≤ l
      · rw [ite_eq_left c']
        have := ih (d ++ [b 255]) (l - 255) (by omega)
        have q : l / 255 = (l - 255) / 255 + 1 := by omega
        have r : l % 255 = (l - 255) % 255 := by omega
        cases e : extGo cap n (d ++ [b 255]) (l - 255) with
        | some x => rw [e] at this; dsimp only at this ⊢; rw [q, r, List.replicate_succ]; simpa using this
        | none => rw [e] at this; simp only [List.length_append, List.length_singleton] at this; dsimp only; omega
      · rw [ite_eq_right c']; dsimp only; rw [show l / 255 = 0 by omega, show l % 255 = l by omega]; simp; omega

/-- With the length's bytes after `d`, or none. -/
theorem ext_step {cap d l n} (hn : n = l + 1) (hd : d.length ≤ cap) : match (if l < 15 then some d else extGo cap n d (l - 15)) with
    | some r => r = d ++ ext l ∧ r.length ≤ cap | none => cap < d.length + (ext l).length := by
  subst hn
  by_cases h : l < 15
  · rw [ite_eq_left h]; simp [ext, h, hd]
  · rw [ite_eq_right h]
    have := extGo_ok (cap := cap) (l + 1) d (l - 15) (by omega)
    rw [Enc.ext_length, ite_eq_right h]
    revert this; generalize extGo cap (l + 1) d (l - 15) = r; intro this
    cases r with
    | some r => dsimp only at this ⊢; unfold ext; rw [ite_eq_right h]; exact this
    | none => dsimp only at this ⊢; omega

theorem encodeHC_ok {cap src d a m} (hl : a ≤ m.pos) (hs : m.pos ≤ src.length) : match encodeHC cap src d a m with
    | some r => r = d ++ encSeq (piece src a (m.pos - a)) m.off m.len ∧ r.length ≤ cap
    | none => cap < (d ++ encSeq (piece src a (m.pos - a)) m.off m.len).length := by
  have pl : (piece src a (m.pos - a)).length = m.pos - a := Enc.piece_length (by omega)
  have el : (d ++ encSeq (piece src a (m.pos - a)) m.off m.len).length = d.length + 3 + (m.pos - a) + (ext (m.pos - a)).length + (ext (m.len - 4)).length := by
    rw [List.length_append, Enc.encSeq_length, pl]; omega
  rw [el]; unfold encodeHC; dsimp only
  by_cases c : cap ≤ d.length
  · rw [ite_eq_left c]; dsimp only; omega
  rw [ite_eq_right c]
  have T : ((if m.pos - a < 15 then (m.pos - a) * 16 else 240) + if m.len - 4 < 15 then m.len - 4 else 15) = nib (m.pos - a) * 16 + nib (m.len - 4) := by
    unfold nib; split <;> split <;> omega
  rw [T]
  generalize htk : b (nib (m.pos - a) * 16 + nib (m.len - 4)) = tk
  have e1 := ext_step (cap := cap) (d := d ++ [tk]) (l := m.pos - a) rfl (by simp; omega)
  revert e1; generalize (if m.pos - a < 15 then some (d ++ [tk]) else _ : Option (List Byte)) = r; intro e1
  cases r with
  | none => dsimp only [Option.bind] at e1 ⊢; simp only [List.length_append, List.length_singleton] at e1; omega
  | some r =>
    obtain ⟨rfl, e1⟩ := e1
    simp only [Option.bind_some]
    simp only [List.length_append, List.length_singleton] at e1 ⊢
    by_cases c2 : cap < d.length + 1 + (ext (m.pos - a)).length + (m.pos - a) + 2
    · rw [ite_eq_left c2]; dsimp only; omega
    rw [ite_eq_right c2]
    have e2 := ext_step (cap := cap) (d := d ++ [tk] ++ ext (m.pos - a) ++ piece src a (m.pos - a) ++ [b (m.off % 256), b (m.off / 256)]) (l := m.len - 4) rfl
      (by simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, pl]; omega)
    revert e2; generalize (if m.len - 4 < 15 then some _ else _ : Option (List Byte)) = r; intro e2
    cases r with
    | none => dsimp only at e2 ⊢; simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, pl] at e2; omega
    | some r =>
      obtain ⟨rfl, e2⟩ := e2
      refine ⟨?_, e2⟩
      simp only [encSeq, pl, ← htk, List.append_assoc, List.cons_append, List.nil_append]

/-! ### Matches -/
theorem Match.Ok.encode {cap src d a m} (h : Match.Ok src m) (s : Seqs src d a) (ha : a ≤ m.pos) : match encodeHC cap src d a m with
    | some r => Seqs src r m.stop ∧ r.length ≤ cap
    | none => cap < bound src.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have s' := Seqs.snoc s ha h1 h2 h3 h4 h5 h6 h7
  have q := encodeHC_ok (cap := cap) (src := src) (d := d) ha (by omega)
  revert q; generalize encodeHC cap src d a m = r; intro q
  cases r with
  | none => dsimp only at q ⊢; have := s'.size; have := s'.le; unfold bound; omega
  | some r => obtain ⟨rfl, q⟩ := q; exact ⟨s', q⟩
/-- What is left of a match without its first `d` bytes, or from its start. -/
theorem Match.Ok.drop {src p n o} (h : Match.Ok src ⟨p, n, o⟩) {d} (hd : d + 4 ≤ n) (hs : p + d + 12 ≤ src.length) : Match.Ok src ⟨p + d, n - d, o⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at *
  refine ⟨by dsimp only; omega, h2, h3, by dsimp only; omega, fun i hi => ?_, by dsimp only; omega, by dsimp only; omega⟩
  dsimp only at *
  rw [Nat.add_assoc]; exact h5 (d + i) (by omega)
theorem Match.Ok.until {src m} (h : Match.Ok src m) {p} (hp : m.pos + 4 ≤ p) : Match.Ok src (m.until p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, h2, h3, h4, fun i hi => h5 i ?_, h6, ?_⟩ <;> simp only [Match.until] at * <;> omega
/-- `after` moves only the start, and leaves room for `m1`. -/
theorem after_ok {src m m1} (h : Match.Ok src m) (h1 : Match.Ok src m1) (hp : m1.pos ≤ m.pos) (hg : m1.pos + 8 ≤ m.pos + m.len) (he : m1.stop + 12 ≤ src.length) :
    Match.Ok src (m.after m1) ∧ (m.after m1).stop = m.stop ∧ m.pos ≤ (m.after m1).pos ∧ m1.pos + 4 ≤ (m.after m1).pos ∧
      ((m.after m1).pos = m.pos ∧ (m.after m1).len = m.len ∨ (m.after m1).pos ≤ m1.stop) := by
  obtain ⟨p, n, o⟩ := m
  have l := h.len; have l1 := h1.len
  dsimp only [Match.stop] at l hp hg he
  unfold Match.after; dsimp only [Match.stop]
  split
  · split
    · refine ⟨h.drop (by omega) (by omega), ?_, ?_, ?_, .inr ?_⟩ <;> dsimp only <;> omega
    · refine ⟨h, rfl, Nat.le_refl _, ?_, .inl ⟨rfl, rfl⟩⟩; dsimp only; omega
  · refine ⟨h, rfl, Nat.le_refl _, ?_, .inl ⟨rfl, rfl⟩⟩; dsimp only; omega

variable {find}
/-- Matches in order, encoded. -/
theorem encodeAll_ok {cap src ml} : ∀ {d a e}, Matches src a ml e → Seqs src d a → d.length ≤ cap → match encodeAll cap src d a ml with
    | some (r, a') => a' = e ∧ Seqs src r e ∧ r.length ≤ cap
    | none => cap < bound src.length := by
  induction ml with
  | nil => intro d a e m s h; cases m; exact ⟨rfl, s, h⟩
  | cons x ml ih =>
    intro d a e m s h
    cases m with
    | cons m1 m2 m3 =>
    have E := m2.encode (cap := cap) s m1
    simp only [encodeAll]
    revert E; generalize encodeHC cap src d a x = r; intro E
    cases r with
    | none => exact E
    | some r => exact ih m3 E.1 E.2

/-- What `next` leaves: `from` is past what it searched. -/
theorem next_ok {max_ src t S start si low sn longest depth room} (hn : NextOk max_ find) (hm : src.length ≤ max_) (hs : sn + 14 ≤ src.length) (o : t.Ok S start)
    (h1 : start ≤ si) (h2 : low ≤ si) (h3 : 3 ≤ longest) (h4 : low + longest + 5 ≤ src.length) (hd : 1 ≤ depth) (hr : 1 ≤ room) (h5 : longest ≠ 3 → room = 1) (c : si < sn) :
    match next find src t start si low sn longest depth room with
    | (ml, start', t') => start < start' ∧ start' ≤ sn ∧ Found.Ok src si low sn longest room ⟨ml, start' - 1, t'⟩ ∧ ∃ S', t'.Ok S' start' := by
  unfold next
  have b : back si ≤ si := by unfold back; exact Nat.sub_le ..
  have F := hn src t S (max start (back si)) si low sn longest depth room hm hs (o.mono (Nat.le_max_left ..)) (Nat.max_le.2 ⟨h1, b⟩) h2 c h3 h4 hd hr h5
  dsimp only
  generalize find src t (max start (back si)) si low sn longest depth room = f at F
  have := F.ge; have := F.lt
  exact ⟨by omega, by omega, F, F.tabs⟩
/-- And `longer`: a match that it found has at least 4 bytes from there on. -/
theorem longer_ok {max_ src t S start si low sn longest depth} (hn : NextOk max_ find) (hm : src.length ≤ max_) (hs : sn + 14 ≤ src.length) (o : t.Ok S start)
    (h1 : start ≤ si) (h2 : low ≤ si) (h3 : 3 ≤ longest) (h4 : low + longest + 5 ≤ src.length) (hd : 1 ≤ depth) :
    match longer find src t start si low sn longest depth with
    | (m, start', t') => (∃ S', t'.Ok S' start') ∧ start ≤ start' ∧ (longest ≠ 3 → start' ≤ si + 1) ∧
        (m.len = 0 ∧ sn ≤ si ∧ start' = start ∨ si < sn ∧ start < start' ∧ start' ≤ sn ∧ (m.len ≠ 0 → m.Ok src ∧ low ≤ m.pos ∧ longest < m.len ∧ m.pos < start' ∧ start' + 3 ≤ m.stop)) := by
  unfold longer
  by_cases c : sn ≤ si
  · rw [ite_eq_left c]; exact ⟨⟨S, o⟩, Nat.le_refl _, fun _ => by omega, .inl ⟨rfl, c, rfl⟩⟩
  · rw [ite_eq_right c]
    have N := next_ok (room := 1) hn hm hs o h1 h2 h3 h4 hd (Nat.le_refl _) (fun _ => rfl) (by omega)
    revert N; generalize next find src t start si low sn longest depth 1 = r; obtain ⟨ml, start', t'⟩ := r
    intro ⟨n1, n2, F, T⟩
    dsimp only at n1 n2 F T ⊢
    refine ⟨T, by omega, fun h => by have := F.at_ h; dsimp only at this; omega, .inr ⟨by omega, n1, n2, fun h => ?_⟩⟩
    obtain ⟨_, _, _, _, _, f1, e, f2, f3⟩ := F
    dsimp only at f1 f2 f3
    cases f2 with
    | nil => exact absurd rfl h
    | @cons _ m l _ p1 p2 p3 =>
      have g := f1 m (List.mem_cons_self ..)
      have z : l = [] := by
        have : (m :: l).length ≤ 1 := by assumption
        cases l with
        | nil => rfl
        | cons => simp at this
      subst z
      cases p3
      have := f3 rfl
      exact ⟨p2, p1, g.1, by dsimp only [List.headD]; omega, by dsimp only [List.headD, Match.stop]; omega⟩

/-- What holds of the matches at each place in the loop. `stop` is the end of the last one, which the tables do not reach. -/
def At.Ok (src : List Byte) (sn start anchor : Nat) : At → Prop
  | .top => start ≤ anchor
  | .search2 m0 m1 => m0.Ok src ∧ m1.Ok src ∧ anchor ≤ m0.pos ∧ m0.pos ≤ m1.pos ∧ m1.pos ≤ m0.pos + 2 ∧ (m0 = m1 ∨ m0.len < m1.len) ∧ start + 3 ≤ m1.stop
  | .search3 m1 m2 => m1.Ok src ∧ m2.Ok src ∧ anchor ≤ m1.pos ∧ m1.pos ≤ m2.pos ∧ m1.pos + 8 ≤ m2.stop ∧
      (m2.pos ≤ m1.stop ∨ m2.pos ≤ m1.stop + 1 ∧ 6 ≤ m2.len) ∧ start + 3 ≤ m2.stop ∧ m1.stop + 12 ≤ src.length
/-- Enough steps to finish. -/
def At.fuel (sn start : Nat) : At → Nat | .top => 2 * (sn - start) + 1 | _ => 2 * (sn - start) + 2

theorem loop_ok {max_} (hn : NextOk max_ find) {src cap sn depth look} (hm : src.length ≤ max_) (hs : sn + 14 ≤ src.length) (hd : 1 ≤ depth) :
    ∀ fuel d t S start a credit (w : At), Seqs src d a → d.length ≤ cap → t.Ok S start → start ≤ sn → w.Ok src sn start a → w.fuel sn start ≤ fuel →
      match loop find src cap sn depth look fuel d t start a credit w with
      | some (d', a') => Seqs src d' a' ∧ d'.length ≤ cap | none => cap < bound src.length := by
  intro fuel
  induction fuel with
  | zero => intro d t S start a credit w _ _ _ _ _ h; cases w <;> simp only [At.fuel] at h <;> omega
  | succ fuel ih =>
    intro d t S start a credit w s hc ht h2 hw hf
    cases w with
    | top =>
      simp only [At.Ok, At.fuel] at hw hf
      simp only [loop]
      by_cases c0 : sn ≤ a
      · rw [ite_eq_left c0]; exact ⟨s, hc⟩
      rw [ite_eq_right c0]
      by_cases c1 : credit = 0
      · rw [ite_eq_left c1]
        have N := next_ok (longest := 3) (low := a) (room := 64) hn hm hs ht hw (Nat.le_refl _) (Nat.le_refl _) (by omega) hd (by decide) (fun h => absurd rfl h) (by omega)
        revert N; generalize next find src t start a a sn 3 depth 64 = r; obtain ⟨ml, start', t'⟩ := r
        intro ⟨n1, n2, F, S', T⟩
        obtain ⟨e, f2, f3⟩ := F.ml
        dsimp only at n1 n2 f2 f3 T ⊢
        have E := encodeAll_ok (cap := cap) f2 s hc
        revert E; generalize encodeAll cap src d a ml = r; intro E
        cases r with
        | none => exact E
        | some r =>
        obtain ⟨d', a'⟩ := r
        obtain ⟨rfl, E⟩ := E
        simp only [Option.bind_some]
        by_cases c2 : ml.length < 64
        · rw [ite_eq_left c2]; exact E
        · rw [ite_eq_right c2]
          have := f3 (Nat.le_antisymm F.size (by omega))
          exact ih _ _ S' _ _ _ _ E.1 E.2 T n2 (show start' ≤ a' by omega) (by simp only [At.fuel]; omega)
      rw [ite_eq_right c1]
      have N := longer_ok (longest := 3) (low := a) hn hm hs ht hw (Nat.le_refl _) (Nat.le_refl _) (by omega) hd
      revert N; generalize longer find src t start a a sn 3 depth = r; obtain ⟨m, start', t'⟩ := r
      intro ⟨⟨S', n1⟩, n2, _, n4⟩
      dsimp only
      by_cases c : m.len = 0
      · rw [ite_eq_left c]; exact ⟨s, hc⟩
      rw [ite_eq_right c]
      obtain ⟨_, n5, n6, n7⟩ := n4.resolve_left fun z => c z.1
      obtain ⟨p1, p2, p3, p4, p5⟩ := n7 c
      exact ih _ _ S' _ _ _ _ s hc n1 n6 ⟨p1, p1, p2, Nat.le_refl _, by omega, .inl rfl, p5⟩ (by simp only [At.fuel]; omega)
    | search2 m0 m1 =>
      obtain ⟨o0, o1, w1, w2, w3, w4, w5⟩ := hw
      simp only [At.fuel] at hf
      have l0 := o0.len; have l1 := o1.len; have e1 := o1.end_
      dsimp only [Match.stop] at w5
      simp only [loop]
      have N : match longer find src t start (m1.stop - 2) m1.pos sn m1.len depth with
          | (m, start', t') => (∃ S', t'.Ok S' start') ∧ start ≤ start' ∧ start' ≤ sn ∧ start' + 1 ≤ m1.stop ∧
              (m.len ≠ 0 → m1.stop + 12 ≤ src.length ∧ start < start' ∧ m.Ok src ∧ m1.pos ≤ m.pos ∧ m1.len < m.len ∧ m.pos < start' ∧ start' + 3 ≤ m.stop) := by
        have N := longer_ok (longest := m1.len) (low := m1.pos) (si := m1.stop - 2) hn hm hs ht (by dsimp only [Match.stop]; omega) (by dsimp only [Match.stop]; omega) (by omega) (by omega) hd
        revert N; generalize longer find src t start (m1.stop - 2) m1.pos sn m1.len depth = r; obtain ⟨m, start', t'⟩ := r
        intro ⟨n1, n2, n3, n4⟩
        have n3 := n3 (by omega)
        dsimp only [Match.stop] at n3 n4 ⊢
        refine ⟨n1, n2, by omega, by omega, fun c => ?_⟩
        obtain ⟨n0, n5, n6, n7⟩ := n4.resolve_left fun z => c z.1
        exact ⟨by omega, n5, n7 c⟩
      revert N; generalize longer find src t start (m1.stop - 2) m1.pos sn m1.len depth = r; obtain ⟨m2, start', t'⟩ := r
      intro ⟨⟨S', n1⟩, n2, n3, n4, n5⟩
      dsimp only at n1 n2 n3 n4 n5 ⊢
      by_cases c : m2.len = 0
      · rw [ite_eq_left c]
        have E := o1.encode (cap := cap) s (Nat.le_trans w1 w2)
        revert E; generalize encodeHC cap src d a m1 = r; intro E
        cases r with
        | none => exact E
        | some r => exact ih _ _ S' _ _ _ _ E.1 E.2 n1 n3 (show start' ≤ m1.stop by omega) (by simp only [At.fuel]; omega)
      rw [ite_eq_right c]
      obtain ⟨n0, n6, p1, p2, p3, p4, p5⟩ := n5 c
      have l2 := p1.len
      dsimp only [Match.stop] at n0 n4 p5
      by_cases c1 : m0.pos < m1.pos ∧ m2.pos < m1.pos + m0.len
      · rw [ite_eq_left c1]
        have w4 := w4.resolve_left fun e => by subst e; omega
        by_cases c2 : m2.pos < m0.pos + 3
        · rw [ite_eq_left c2]; exact ih _ _ S' _ _ _ _ s hc n1 n3 ⟨o0, p1, w1, by omega, by omega, .inr (by omega), p5⟩ (by simp only [At.fuel]; omega)
        · rw [ite_eq_right c2]; exact ih _ _ S' _ _ _ _ s hc n1 n3 ⟨o0, p1, w1, by omega, by dsimp only [Match.stop]; omega, by dsimp only [Match.stop]; omega, p5, by dsimp only [Match.stop]; omega⟩ (by simp only [At.fuel]; omega)
      · rw [ite_eq_right c1]
        have w4 : m0.len ≤ m1.len := by rcases w4 with e | e; · rw [e]; exact Nat.le_refl _
                                        · omega
        by_cases c2 : m2.pos < m1.pos + 3
        · rw [ite_eq_left c2]; exact ih _ _ S' _ _ _ _ s hc n1 n3 ⟨o0, p1, w1, by omega, by omega, .inr (by omega), p5⟩ (by simp only [At.fuel]; omega)
        · rw [ite_eq_right c2]; exact ih _ _ S' _ _ _ _ s hc n1 n3 ⟨o1, p1, by omega, by omega, by dsimp only [Match.stop]; omega, by dsimp only [Match.stop]; omega, p5, by dsimp only [Match.stop]; omega⟩ (by simp only [At.fuel]; omega)
    | search3 m1 m2 =>
      obtain ⟨o1, o2', w1, w2, w3, w4, w5, w6⟩ := hw
      simp only [At.fuel] at hf
      obtain ⟨o2, a1, a2, a3, a4⟩ := after_ok o2' o1 w2 w3 w6
      simp only [loop]
      dsimp only [Match.stop] at w4 w5 w6 a1 a4
      generalize m2.after m1 = m at *
      have l1 := o1.len; have l2 := o2.len; have e2 := o2.end_
      have N := longer_ok (longest := m.len) (low := m.pos) (si := m.stop - 3) hn hm hs ht (by dsimp only [Match.stop]; omega) (by dsimp only [Match.stop]; omega) (by omega) (by omega) hd
      revert N; generalize longer find src t start (m.stop - 3) m.pos sn m.len depth = r; obtain ⟨m3, start', t'⟩ := r
      intro ⟨⟨S', n1⟩, n2, n3, n4⟩
      have n3 := n3 (by omega)
      dsimp only [Match.stop] at n3 n4
      dsimp only
      have u : ∀ d, Seqs src d a → match encodeHC cap src d a (m1.until m.pos) with
          | some r => Seqs src r (m1.until m.pos).stop ∧ r.length ≤ cap | none => cap < bound src.length := fun d s => (o1.until a3).encode s w1
      have us : (m1.until m.pos).stop ≤ m.pos := by simp only [Match.until, Match.stop]; omega
      by_cases c : m3.len = 0
      · rw [ite_eq_left c]
        have M : Matches src a [m1.until m.pos, m] (m.pos + m.len) := .cons w1 (o1.until a3) (.cons us o2 .nil)
        have E := encodeAll_ok (cap := cap) M s hc
        revert E; generalize encodeAll cap src d a [m1.until m.pos, m] = r; intro E
        cases r with
        | none => exact E
        | some r =>
        obtain ⟨d2, a2⟩ := r
        obtain ⟨rfl, E⟩ := E
        exact ih _ _ S' _ _ _ _ E.1 E.2 n1 (by omega) (show start' ≤ m.pos + m.len by omega) (by simp only [At.fuel]; omega)
      rw [ite_eq_right c]
      obtain ⟨n0, n6, n7, n8⟩ := n4.resolve_left fun z => c z.1
      obtain ⟨p1, p2, p3, p4, p5⟩ := n8 c
      have l3 := p1.len
      by_cases c2 : m3.pos < m1.pos + m1.len + 3
      · rw [ite_eq_left c2]
        by_cases c3 : m3.pos < m1.pos + m1.len
        · rw [ite_eq_left c3]; exact ih _ _ S' _ _ _ _ s hc n1 n7 ⟨o1, p1, w1, by omega, by dsimp only [Match.stop]; omega, .inl (by dsimp only [Match.stop]; omega), p5, w6⟩ (by simp only [At.fuel]; omega)
        rw [ite_eq_right c3]
        have E := o1.encode (cap := cap) s w1
        revert E; generalize encodeHC cap src d a m1 = r; intro E
        cases r with
        | none => exact E
        | some d1 =>
        simp only [Option.bind_some]
        refine ih _ _ S' _ _ _ _ E.1 E.2 n1 n7 ?_ (by simp only [At.fuel]; omega)
        have e1 : m1.stop = m1.pos + m1.len := rfl
        by_cases c4 : m.pos < m1.pos + m1.len
        · rw [ite_eq_left c4]
          by_cases c5 : m.len - (m1.pos + m1.len - m.pos) < 4
          · rw [ite_eq_left c5]; exact ⟨p1, p1, by dsimp only [Match.stop]; omega, Nat.le_refl _, by omega, .inl rfl, p5⟩
          · rw [ite_eq_right c5]
            have := o2.drop (d := m1.pos + m1.len - m.pos) (by omega) (by omega)
            rw [show m.pos + (m1.pos + m1.len - m.pos) = m1.pos + m1.len by omega] at this
            exact ⟨this, p1, Nat.le_refl _, by dsimp only; omega, by dsimp only; omega, .inr (by dsimp only; omega), p5⟩
        · rw [ite_eq_right c4]; exact ⟨o2, p1, by dsimp only [Match.stop]; omega, p2, by omega, .inr p3, p5⟩
      · rw [ite_eq_right c2]
        have E := u d s
        revert E; generalize encodeHC cap src d a (m1.until m.pos) = r; intro E
        cases r with
        | none => exact E
        | some d1 =>
        exact ih _ _ S' _ _ _ _ E.1 E.2 n1 n7 ⟨o2, p1, us, p2, by dsimp only [Match.stop]; omega, .inl (by dsimp only [Match.stop]; omega), p5, by dsimp only [Match.stop]; omega⟩ (by simp only [At.fuel]; omega)

theorem hcDepth_pos (level : Nat) : 1 ≤ (hcDepth level).1 := by
  unfold hcDepth; split
  · decide
  · split
    · dsimp only; omega
    · dsimp only
      have : ∀ i : Fin 9, 1 ≤ hcDepths.getD i.val 0 := by decide
      exact this ⟨min (Nat.log2 (level / 512) + 1) 9 - 1, by omega⟩

/-- **If the assembly does its part, `CompressBlockHC` keeps the promise of `Good`**, for `src` of up to `max` bytes, whatever the
chain table was left with. -/
theorem compressBlockHC_ok {max_} (hn : NextOk max_ find) (chain src cap level) (hm : src.length ≤ max_) : Good src cap (compressBlockHC find chain src cap level) := by
  unfold compressBlockHC; dsimp only
  have core : match (if src.length ≤ 14 then some ([], 0) else loop find src cap (src.length - 14) (hcDepth level).1 (hcDepth level).2 (2 * src.length + 2) []
      ⟨fun _ => 0, chain⟩ 0 0 (if (hcDepth level).2 then 16 else 0) .top) with | some (d, a) => Seqs src d a ∧ d.length ≤ cap | none => cap < bound src.length := by
    by_cases h14 : src.length ≤ 14
    · rw [ite_eq_left h14]; exact ⟨.nil, Nat.zero_le _⟩
    · rw [ite_eq_right h14]
      exact loop_ok hn hm (by omega) (hcDepth_pos _) _ _ _ (fun _ => False) _ _ _ _ .nil (Nat.zero_le _) ⟨fun _ h => h.elim, fun _ _ => .inl rfl, fun _ h => h.elim⟩
        (Nat.zero_le _) (Nat.le_refl 0) (by simp only [At.fuel]; omega)
  revert core
  generalize (if src.length ≤ 14 then _ else _ : Option (List Byte × Nat)) = r
  intro core
  cases r with
  | none => exact core
  | some r =>
  obtain ⟨d, a⟩ := r
  obtain ⟨sq, hf⟩ := core
  dsimp only
  have hz := sq.size; have hl := sq.le
  split
  · next c => simpa [Good] using c.2.1
  split
  · simp only [Good, bound]; omega
  have tail : match (if src.length - a < 15 then some (d ++ [b ((src.length - a) * 16)])
      else extGo cap (src.length - a + 1) (d ++ [b 0xF0]) (src.length - a - 15)) with
      | some r => r ++ src.drop a = d ++ encLast (src.drop a) 0 ∧ r.length = d.length + 1 + (ext (src.length - a)).length
      | none => cap < bound src.length := by
    by_cases h : src.length - a < 15
    · rw [ite_eq_left h]; dsimp only
      refine ⟨?_, by rw [Enc.ext_length, ite_eq_left h]; simp⟩
      simp only [encLast, List.length_drop, nib, ext, h, ite_true, List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
      rw [show min (src.length - a) 15 = src.length - a by omega]
    · rw [ite_eq_right h]
      have t := extGo_ok (cap := cap) (src.length - a + 1) (d ++ [b 0xF0]) (src.length - a - 15) (by omega)
      revert t; generalize extGo cap _ _ _ = r; intro t
      cases r with
      | some r =>
        dsimp only at t ⊢; rw [t.1]
        refine ⟨?_, by rw [Enc.ext_length, ite_eq_right h]; simp; omega⟩
        simp only [encLast, List.length_drop, nib, ext, h, ite_false, List.append_assoc, List.cons_append, List.nil_append, Nat.add_zero]
        rw [show min (src.length - a) 15 = 15 by omega]
      | none => dsimp only at t ⊢; simp only [List.length_append, List.length_singleton] at t; simp only [bound]; omega
  revert tail
  generalize (if src.length - a < 15 then _ else _ : Option (List Byte)) = r
  intro tail
  cases r with
  | none => exact tail
  | some r =>
    dsimp only at tail ⊢
    rw [Enc.ext_length] at tail
    split
    · next c => simpa [Good] using c.1
    split
    · simp only [Good, bound]; have := tail.2; split at this <;> omega
    · refine ⟨⟨_, _, sq, tail.1⟩, ?_⟩
      rw [List.length_append, List.length_drop]; omega

/-- `NextOk` can be met, if only by finding nothing. -/
example {max_} : NextOk max_ fun _ t _ si _ _ _ _ _ => ⟨[], si, t⟩ :=
  fun _ _ S _ _ _ _ _ _ _ _ _ o h _ hs _ _ _ hr _ => ⟨Nat.le_refl _, hs, fun _ => rfl, ⟨S, o.mono (Nat.le_succ_of_le h)⟩, Nat.zero_le _, fun _ m => (nomatch m), ⟨_, .nil, fun z => absurd z (Nat.ne_of_lt hr)⟩⟩
#print axioms compressBlockHC_ok
end Lz4.Hc
