import Lz4.Spec.HC
import Lz4.Go.Fast
/-! The Go around the HC match finder: `compressBlockHC`, `findRunMatch`, `matchLength`, `runLength` and `encodeHC` in
`block.go`, copied by hand, so a reviewer has to compare them. No dictionary: `t.start` is 0. `dst[:di]` is a list, and a store
past `len(dst)` is a panic, which `recoverBlock` turns into an error. -/
namespace Lz4.Hc
open Lz4.Block (Byte)
open Fmt (b nib ext encSeq encLast)
open Lz4.Enc (piece bound Result Good Seqs Valid)

/-! ## The Go code -/
/-- `runLength` and `matchLength` load 8 bytes at a time; here they compare one. The first counts the bytes equal to `x` at
`src[i:]`, up to `n`, and the second those at `src[i:]` and `src[j:]` that are the same. -/
def runLength (src : List Byte) (x : Byte) : Nat → Nat → Nat
  | 0, _ => 0 | n + 1, i => if src.getD i 0 = x then runLength src x n (i + 1) + 1 else 0
def sameLength (src : List Byte) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0 | n + 1, i, j => if src.getD i 0 = src.getD j 0 then sameLength src n (i + 1) (j + 1) + 1 else 0
/-- `(sn - si + 7) &^ 7`, the most that `matchLength` returns. -/
def maxLen (sn si : Nat) : Nat := (sn - si + 7) / 8 * 8

def Tabs.setHash (t : Tabs) (h p : Nat) : Tabs := { t with hash := fun i => if i = h then p else t.hash i }
def Tabs.setChain (t : Tabs) (p v : Nat) : Tabs := { t with chain := fun i => if i = p % 65536 then v else t.chain i }
/-- `blockHashHC`. -/
def hashHC (x : Nat) : Nat := x * 2654435761 % 2 ^ 32 / 2 ^ 16

/-- `for try > 1 && next > 0 && si-next < winSize && next == last-1 && src[next] == b { … }`: `(last, next, try)` after it. The
first argument only shows Lean that it ends. -/
def follow (src : List Byte) (t : Tabs) (si : Nat) (x : Byte) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, last, next, try_ => (last, next, try_)
  | n + 1, last, next, try_ =>
    if 1 < try_ ∧ 0 < next ∧ si - next < 65536 ∧ next + 1 = last ∧ src.getD next 0 = x then
      follow src t si x n next (t.chain (next % 65536)) (try_ - 1)
    else (last, next, try_)

/-- The `for` of `findRunMatch`, with `mLen` and `offset` in `r`. -/
def runWalk (src : List Byte) (t : Tabs) (si sn : Nat) (x : Byte) (k : Nat) : Nat → Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, _, r => r
  | n + 1, next, try_, r =>
    if ¬ (0 < try_ ∧ 0 < next ∧ si - next < 65536) then r else
    let cand := next
    let next := t.chain (next % 65536)
    let put (ml cand next try_ : Nat) : Nat × Nat :=
      if ml < 4 ∨ ml ≤ r.1 then runWalk src t si sn x k n next (try_ - 1) r
      else if maxLen sn si ≤ ml then (ml, si - cand) else runWalk src t si sn x k n next (try_ - 1) (ml, si - cand)
    if next + 1 = cand ∧ src.getD cand 0 = x ∧ src.getD next 0 = x then
      let rc := if k < si - cand then runLength src x (k + 1) cand
        else if runLength src x (si - cand) cand < si - cand then runLength src x (si - cand) cand else k + 1
      match follow src t si x try_ cand next try_ with
      | (last, next, try_) =>
        if k < rc then put k cand next try_
        else if k - rc ≤ cand - last then put (sameLength src (maxLen sn si) (cand - (k - rc)) si) (cand - (k - rc)) next try_
        else put (rc + cand - last) last next try_
    else if src.getD (cand + r.1) 0 ≠ src.getD (si + r.1) 0 then runWalk src t si sn x k n next (try_ - 1) r
    else put (sameLength src (maxLen sn si) cand si) cand next try_

/-- `for ; l >= 0xFF; l -= 0xFF { … }`, and the byte after it. -/
def extGo (cap : Nat) : Nat → List Byte → Nat → Option (List Byte)
  | 0, _, _ => none
  | n + 1, d, l => if cap ≤ d.length then none else if 255 ≤ l then extGo cap n (d ++ [b 255]) (l - 255) else some (d ++ [b l])
/-- `encodeHC`, for one match. -/
def encodeOne (cap : Nat) (src d : List Byte) (anchor : Nat) (m : Match) : Option (List Byte) :=
  let mLen := m.len - 4
  let lLen := m.pos - anchor
  if cap ≤ d.length then none else
  let d := d ++ [b ((if lLen < 15 then lLen * 16 else 240) + if mLen < 15 then mLen else 15)]
  (if lLen < 15 then some d else extGo cap (lLen + 1) d (lLen - 15)).bind fun d =>
  if cap < d.length + lLen + 2 then none else
  let d := d ++ piece src anchor lLen ++ [b (m.off % 256), b (m.off / 256)]
  if mLen < 15 then some d else extGo cap (mLen + 1) d (mLen - 15)
def encodeHC (cap : Nat) (src : List Byte) : List Byte → Nat → List Match → Option (List Byte × Nat)
  | d, anchor, [] => some (d, anchor)
  | d, anchor, m :: l => (encodeOne cap src d anchor m).bind fun d => encodeHC cap src d (m.pos + m.len) l

/-- `p - winSize`, or 0. -/
@[irreducible] def back (p : Nat) : Nat := p - 65536
theorem back_le (p : Nat) : back p ≤ p := by unfold back; exact Nat.sub_le ..

variable (next : Next)

/-- `for j := si + 1; j <= si+n; j++ { t.chainTable[j&winMask] = T(j - 1) }` -/
def chainRun (t : Tabs) (si : Nat) : Nat → Tabs | 0 => t | n + 1 => (chainRun t si n).setChain (si + n + 1) (si + n)

/-- What follows a run's match of `mLen` bytes at `si`, which `t` already has: the tables, and `from`. -/
def afterRun (t : Tabs) (h si k mLen : Nat) : Tabs × Nat :=
  if si + 1 < back (si + mLen) then (t, back (si + mLen)) else
  ((chainRun t si (min (k - 4) (mLen - 1))).setHash h (si + min (k - 4) (mLen - 1)), si + 1 + min (k - 4) (mLen - 1))

/-- The loop of `compressBlockHC`, after `sn` and `depth` are set. `none` is a panic. -/
def loop (src : List Byte) (cap sn depth : Nat) : Nat → List Byte → Tabs → (start si anchor : Nat) → Int → Option (List Byte × Nat)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, d, t, start, si, anchor, runAt =>
    match next src t start si anchor sn depth runAt with
    | (ml, si, t) =>
      (encodeHC cap src d anchor ml).bind fun (d, anchor) =>
      if sn ≤ si then some (d, anchor) else
      if ml.length = 64 then loop src cap sn depth fuel d t (max ((ml.getLast?.map (·.pos + 1)).getD 0) (back si)) si anchor runAt else
      let x := src.getD si 0
      let k := runLength src x (maxLen sn si) si
      if k < 16 then loop src cap sn depth fuel d t si si anchor si else
      let h := hashHC (x.toNat * 0x01010101 % 2 ^ 32)
      let r := runWalk src t si sn x k depth (t.hash h) depth (0, 0)
      let t := (t.setChain si (t.hash h)).setHash h si
      if r.1 = 0 then
        let si := si + 1 + (si - anchor) / 128
        loop src cap sn depth fuel d t si si anchor runAt
      else
        (encodeHC cap src d anchor [⟨si, r.1, r.2⟩]).bind fun (d, anchor) =>
        loop src cap sn depth fuel d (afterRun t h si k r.1).1 (afterRun t h si k r.1).2 (si + r.1) anchor runAt

/-- `compressBlockHC` for `len(dst) = cap`. `chain` is what the table was left with; `hashTable` has been cleared. -/
def compressBlockHC (chain : Nat → Nat) (src : List Byte) (cap depth : Nat) : Result :=
  let notCompressible : Bool := decide (cap < bound src.length)
  let sn := src.length - 14
  let depth := if depth = 0 then 65536 else depth
  match (if src.length ≤ 14 then some ([], 0) else loop next src cap sn depth (2 * src.length + 2) [] ⟨fun _ => 0, chain⟩ 0 0 0 (-1)) with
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
theorem chainRun_ok {t S si} (h : Tabs.Ok t S (si + 1)) (hs : S si) : ∀ n, ∃ S', Tabs.Ok (chainRun t si n) S' (si + n + 1) ∧ S' (si + n)
  | 0 => ⟨S, h, hs⟩
  | n + 1 => by
    obtain ⟨S', h1, h2⟩ := chainRun_ok h hs n
    exact ⟨_, h1.setChain (p := si + n + 1) (Nat.le_refl _) (.inr h2), .inr rfl⟩

theorem afterRun_ok {t S si h k mLen} (o : Tabs.Ok t S (si + 1)) (hs : S si) (hm : 1 ≤ mLen) :
    ∃ S', Tabs.Ok (afterRun t h si k mLen).1 S' (afterRun t h si k mLen).2 ∧ (afterRun t h si k mLen).2 ≤ si + mLen := by
  unfold afterRun; split
  · next c => exact ⟨S, o.mono (Nat.le_of_lt c), back_le _⟩
  · obtain ⟨S2, t1, t2⟩ := chainRun_ok o hs (min (k - 4) (mLen - 1))
    exact ⟨S2, (t1.setHash t2).mono (by dsimp only; omega), by dsimp only; omega⟩

/-! ### Runs -/
theorem runLength_le {src x} : ∀ n i, runLength src x n i ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, i => by simp only [runLength]; have := runLength_le (src := src) (x := x) n (i + 1); split <;> omega
theorem runLength_eq {src x} : ∀ n i j, j < runLength src x n i → src.getD (i + j) 0 = x
  | 0, _, _, h => by simp [runLength] at h
  | n + 1, i, j, h => by
    simp only [runLength] at h; split at h
    · next e =>
      cases j with
      | zero => exact e
      | succ j => have := runLength_eq (src := src) (x := x) n (i + 1) j (by omega); rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · omega
theorem sameLength_le {src} : ∀ n i j, sameLength src n i j ≤ n
  | 0, _, _ => Nat.le_refl _
  | n + 1, i, j => by simp only [sameLength]; have := sameLength_le (src := src) n (i + 1) (j + 1); split <;> omega
theorem sameLength_eq {src} : ∀ n i j q, q < sameLength src n i j → src.getD (i + q) 0 = src.getD (j + q) 0
  | 0, _, _, _, h => by simp [sameLength] at h
  | n + 1, i, j, q, h => by
    simp only [sameLength] at h; split at h
    · next e =>
      cases q with
      | zero => exact e
      | succ q => have := sameLength_eq (src := src) n (i + 1) (j + 1) q (by omega); rwa [show i + 1 + q = i + (q + 1) by omega, show j + 1 + q = j + (q + 1) by omega] at this
    · omega

/-- What `findRunMatch` has found so far. -/
def Good' (src : List Byte) (si sn : Nat) (r : Nat × Nat) : Prop :=
  r.1 = 0 ∨ (4 ≤ r.1 ∧ r.1 ≤ maxLen sn si ∧ 1 ≤ r.2 ∧ r.2 ≤ 65535 ∧ r.2 ≤ si ∧ ∀ i, i < r.1 → src.getD (si + i) 0 = src.getD (si + i - r.2) 0)
/-- A candidate, or none: `0`, or added to the tables. -/
def Cand (S : Nat → Prop) (p : Nat) : Prop := p = 0 ∨ S p

theorem follow_ok {src t S si x} (h : Tabs.Ok t S si) : ∀ n last next try_, Cand S next → S last ∨ next + 1 ≠ last →
    match follow src t si x n last next try_ with
    | (last', next', _) => Cand S next' ∧ last' ≤ last ∧ (last' < last → S last' ∧ 0 < last' ∧ si - last' < 65536) ∧ ∀ q, last' ≤ q → q < last → src.getD q 0 = x := by
  intro n
  induction n with
  | zero => intro last next try_ h1 _; exact ⟨h1, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun q _ _ => by omega⟩
  | succ n ih =>
    intro last next try_ h1 h2
    simp only [follow]; split
    · next c =>
      obtain ⟨_, c1, c2, c3, c4⟩ := c
      have hs : S next := h1.resolve_left (by omega)
      have := ih next (t.chain (next % 65536)) (try_ - 1) ((h.chain next hs (by omega)).imp id (·.1)) (.inl hs)
      revert this
      generalize follow src t si x n next _ _ = r; obtain ⟨l', n', t'⟩ := r
      intro ⟨a1, a2, a3, a4⟩
      refine ⟨a1, by omega, fun _ => ?_, fun q q1 q2 => ?_⟩
      · by_cases e : l' < next
        · exact a3 e
        · have : l' = next := by omega
          subst this; exact ⟨hs, c1, c2⟩
      · by_cases e : q = next
        · subst e; exact c4
        · exact a4 q q1 (by omega)
    · exact ⟨h1, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun q _ _ => by omega⟩

theorem runWalk_ok {src t S si sn x k} (h : Tabs.Ok t S si) (hk : ∀ i, i < k → src.getD (si + i) 0 = x) (hm : k ≤ maxLen sn si) :
    ∀ n next try_ r, Cand S next → Good' src si sn r → Good' src si sn (runWalk src t si sn x k n next try_ r) := by
  intro n
  induction n with
  | zero => intro _ _ r _ g; exact g
  | succ n ih =>
    intro next try_ r hc g
    unfold runWalk
    split
    · exact g
    next c =>
    have c := Classical.not_not.1 c
    obtain ⟨_, c1, c2⟩ := c
    have hs : S next := hc.resolve_left (by omega)
    have hlt := h.lt next hs
    have hn : Cand S (t.chain (next % 65536)) := (h.chain next hs (by omega)).imp id (·.1)
    -- A match of `ml` bytes at `cand` is as good as the last.
    have P : ∀ ml cand next' try', Cand S next' → cand < si → si - cand ≤ 65535 → ml ≤ maxLen sn si →
        (∀ i, i < ml → src.getD (cand + i) 0 = src.getD (si + i) 0) → Good' src si sn
          (if ml < 4 ∨ ml ≤ r.1 then runWalk src t si sn x k n next' (try' - 1) r
            else if maxLen sn si ≤ ml then (ml, si - cand) else runWalk src t si sn x k n next' (try' - 1) (ml, si - cand)) := by
      intro ml cand next' try' h1 h2 h3 h4 h5
      split
      · exact ih _ _ _ h1 g
      · have G : Good' src si sn (ml, si - cand) := .inr ⟨by dsimp only; omega, h4, by dsimp only; omega, h3, by dsimp only; omega, fun i hi => by
          dsimp only; rw [show si + i - (si - cand) = cand + i by omega]; exact (h5 i hi).symm⟩
        split
        · exact G
        · exact ih _ _ _ h1 G
    dsimp only
    split
    · next e =>
      obtain ⟨e1, e2, e3⟩ := e
      have F := follow_ok (src := src) (x := x) h try_ next (t.chain (next % 65536)) try_ hn (.inl hs)
      revert F
      generalize follow src t si x try_ next _ try_ = f; obtain ⟨last, next', try'⟩ := f
      intro ⟨a1, a2, a3, a4⟩
      have L : S last ∧ 0 < last ∧ si - last < 65536 := by
        by_cases q : last < next
        · exact a3 q
        · have : last = next := by omega
          subst this; exact ⟨hs, c1, c2⟩
      dsimp only
      -- The run at `next` is of `rc` bytes, or of more than `k`.
      have R : ∀ rc, rc = (if k < si - next then runLength src x (k + 1) next else if runLength src x (si - next) next < si - next then runLength src x (si - next) next else k + 1) →
          ∀ i, i < rc → i ≤ k → src.getD (next + i) 0 = x := by
        intro rc hr i hi hik
        split at hr
        · exact runLength_eq _ _ i (hr ▸ hi)
        · split at hr
          · exact runLength_eq _ _ i (hr ▸ hi)
          · by_cases q : i < si - next
            · exact runLength_eq (si - next) next i (by omega)
            · rw [show next + i = si + (i - (si - next)) by omega]; exact hk _ (by omega)
      generalize (if k < si - next then runLength src x (k + 1) next else if runLength src x (si - next) next < si - next then runLength src x (si - next) next else k + 1) = rc at R ⊢
      have R := R rc rfl
      split
      · next q => exact P _ _ _ _ a1 hlt (by omega) hm fun i hi => by rw [R i (by omega) (by omega), hk i hi]
      · split
        · next q q2 => exact P _ _ _ _ a1 (by omega) (by omega) (sameLength_le ..) (sameLength_eq _ _ _)
        · next q q2 =>
          refine P _ _ _ _ a1 (h.lt _ L.1) (by omega) (by omega) fun i hi => ?_
          rw [hk i (by omega)]
          by_cases z : last + i < next
          · exact a4 _ (by omega) z
          · rw [show last + i = next + (last + i - next) by omega]; exact R _ (by omega) (by omega)
    · split
      · exact ih _ _ _ hn g
      · exact P _ _ _ _ hn hlt (by omega) (sameLength_le ..) (sameLength_eq _ _ _)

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

theorem encodeOne_ok {cap src d a m} (hl : a ≤ m.pos) (hs : m.pos ≤ src.length) : match encodeOne cap src d a m with
    | some r => r = d ++ encSeq (piece src a (m.pos - a)) m.off m.len ∧ r.length ≤ cap
    | none => cap < (d ++ encSeq (piece src a (m.pos - a)) m.off m.len).length := by
  have pl : (piece src a (m.pos - a)).length = m.pos - a := Enc.piece_length (by omega)
  have el : (d ++ encSeq (piece src a (m.pos - a)) m.off m.len).length = d.length + 3 + (m.pos - a) + (ext (m.pos - a)).length + (ext (m.len - 4)).length := by
    rw [List.length_append, Enc.encSeq_length, pl]; omega
  rw [el]; unfold encodeOne; dsimp only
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

theorem encodeHC_ok {cap src} : ∀ ml {d a e}, Matches src a ml e → Seqs src d a → match encodeHC cap src d a ml with
    | some (d', a') => a' = e ∧ Seqs src d' e ∧ (d.length ≤ cap → d'.length ≤ cap)
    | none => cap < bound src.length := by
  intro ml
  induction ml with
  | nil => intro d a e h s; cases h; exact ⟨rfl, s, id⟩
  | cons m l ih =>
    intro d a e h s
    cases h with
    | cons h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      rename_i p n off
      have s' := Seqs.snoc s h1 h2 h3 h4 h5 h6 h7 h8
      have q := encodeOne_ok (cap := cap) (src := src) (d := d) (a := a) (m := ⟨p, n, off⟩) h1 (by dsimp only; omega)
      simp only [encodeHC]
      revert q; generalize encodeOne cap src d a ⟨p, n, off⟩ = r; intro q
      cases r with
      | none =>
        dsimp only [Option.bind] at q ⊢
        have := s'.size; have := s'.le; unfold bound; omega
      | some r =>
        obtain ⟨rfl, q⟩ := q
        simp only [Option.bind_some]
        have := ih h9 s'
        revert this; generalize encodeHC cap src _ (p + n) l = r; intro this
        cases r with
        | none => exact this
        | some r => exact ⟨this.1, this.2.1, fun _ => this.2.2 q⟩

variable {next}
theorem last_le {src : List Byte} : ∀ {ml a e}, Matches src a ml e → a ≤ e ∧ ∀ m, ml.getLast? = some m → m.pos + 4 ≤ e := by
  intro ml
  induction ml with
  | nil => intro a e h; cases h; exact ⟨Nat.le_refl _, fun m h => by cases h⟩
  | cons x l ih =>
    intro a e h
    cases h with
    | cons h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      have ⟨i1, i2⟩ := ih h9
      refine ⟨by omega, fun m hm => ?_⟩
      cases l with
      | nil => cases hm; cases h9; exact Nat.add_le_add_left h2 _
      | cons y l => rw [List.getLast?_cons_cons] at hm; exact i2 m hm

theorem loop_ok {max} (hn : NextOk max next) {src cap sn depth} (hm : src.length ≤ max) (hs : sn + 14 ≤ src.length) (hd : 1 ≤ depth) :
    ∀ fuel d t S start si a runAt, Seqs src d a → d.length ≤ cap → t.Ok S start → start ≤ si → a ≤ si → si ≤ 2 * src.length →
      2 * (sn - si) + (if (si : Int) = runAt then 0 else 1) < fuel →
      match loop next src cap sn depth fuel d t start si a runAt with
      | some (d', a') => Seqs src d' a' ∧ d'.length ≤ cap | none => cap < bound src.length := by
  intro fuel
  induction fuel with
  | zero => intro d t S start si a runAt _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro d t S start si a runAt s hc ht h1 h2 h3 hf
    have N := hn src t S start si a sn depth runAt hm hs ht h1 h2 h3 hd
    simp only [loop]
    generalize loop next src cap sn depth fuel = L at ih ⊢
    revert N; generalize next src t start si a sn depth runAt = r; obtain ⟨ml, pos, t'⟩ := r
    intro ⟨e, n1, n2, n3, n4, n7, _, n5, n6⟩
    have E := encodeHC_ok (cap := cap) ml n2 s
    revert E; generalize encodeHC cap src d a ml = r; intro E
    cases r with
    | none => exact E
    | some r =>
    obtain ⟨d', a'⟩ := r
    obtain ⟨rfl, E1, E2⟩ := E
    simp only [Option.bind_some]
    have hc' := E2 hc
    by_cases c : sn ≤ pos
    · rw [ite_eq_left c]; exact ⟨E1, hc'⟩
    rw [ite_eq_right c]
    obtain ⟨S', T⟩ := n6 (by omega)
    have M := last_le n2
    by_cases c2 : ml.length = 64
    · rw [ite_eq_left c2]
      cases g : ml.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at g; subst g; simp at c2
      | some m =>
        have := M.2 m g
        have := n7 (fun q => by subst q; cases g)
        simp only [lim, c2, ite_true, g, Option.map_some, Option.getD_some] at T
        rw [show ((some m).map (fun m : Match => m.pos + 1)).getD 0 = m.pos + 1 from rfl]
        exact ih _ _ S' _ _ _ _ E1 hc' (T.mono (Nat.le_max_left ..)) (Nat.max_le.2 ⟨by omega, back_le ..⟩) n3 (by omega) (by split <;> split at hf <;> omega)
    rw [ite_eq_right c2]
    have T : t'.Ok S' pos := by simpa only [lim, c2, ite_false] using T
    have ml_ : maxLen sn pos ≤ sn - pos + 7 := by unfold maxLen; omega
    generalize hx : src.getD pos 0 = x
    generalize hk : runLength src x (maxLen sn pos) pos = k
    by_cases c3 : k < 16
    · rw [ite_eq_left c3]
      have n5 := n5.resolve_left (by omega)
      have ne : (pos : Int) ≠ runAt := (n5.resolve_left (by omega)).2
      refine ih _ _ S' _ _ _ _ E1 hc' T (Nat.le_refl _) n3 (by omega) ?_
      rw [ite_eq_left rfl]
      by_cases z : si = pos
      · subst z; rw [ite_eq_right ne] at hf; omega
      · omega
    rw [ite_eq_right c3]
    generalize hh : hashHC (x.toNat * 0x01010101 % 2 ^ 32) = h
    have hl : h < 65536 := by rw [← hh]; unfold hashHC; omega
    have G := runWalk_ok (src := src) (sn := sn) (x := x) (k := k) T (fun i hi => runLength_eq _ _ i (by rw [hk]; exact hi)) (by rw [← hk]; exact runLength_le ..)
      depth (t'.hash h) depth (0, 0) (T.hash h hl) (.inl rfl)
    revert G; generalize runWalk src t' pos sn x k depth (t'.hash h) depth (0, 0) = r; intro G
    have T1 := (T.setChain (p := pos) (v := t'.hash h) (Nat.le_refl _) (T.hash h hl)).setHash (i := h) (p := pos) (.inr rfl)
    by_cases c4 : r.1 = 0
    · rw [ite_eq_left c4]
      exact ih _ _ _ _ _ _ _ E1 hc' (T1.mono (by omega)) (Nat.le_refl _) (by omega) (by omega) (by split <;> split at hf <;> omega)
    rw [ite_eq_right c4]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := G.resolve_left c4
    obtain ⟨n, o⟩ := r
    dsimp only at g1 g2 g3 g4 g5 g6 c4 ⊢
    have e1 : pos + 12 ≤ src.length := by omega
    have e2 : pos + n + 5 ≤ src.length := by omega
    have M1 : Matches src a' [⟨pos, n, o⟩] (pos + n) := Matches.cons n3 g1 g3 g4 g5 g6 e1 e2 .nil
    have E := encodeHC_ok (cap := cap) (src := src) [⟨pos, n, o⟩] (d := d') M1 E1
    revert E; generalize encodeHC cap src d' a' [⟨pos, n, o⟩] = q; intro E
    cases q with
    | none => exact E
    | some q =>
    obtain ⟨d2, a2⟩ := q
    dsimp only at E
    have F0 := E.1; have F1 := E.2.1; have F2 := E.2.2
    subst F0
    simp only [Option.bind_some]
    have hc2 := F2 hc'
    obtain ⟨S2, t1, t2⟩ := afterRun_ok (h := h) (k := k) (mLen := n) T1 (.inr rfl) (by omega)
    exact ih _ _ S2 _ _ _ _ F1 hc2 t1 t2 (Nat.le_refl _) (by omega) (by split <;> split at hf <;> omega)

/-- **If the assembly does its part, `CompressBlockHC` keeps the promise of `Good`**, for `src` of up to `max` bytes, whatever the
chain table was left with. -/
theorem compressBlockHC_ok {max} (hn : NextOk max next) (chain src cap depth) (hm : src.length ≤ max) : Good src cap (compressBlockHC next chain src cap depth) := by
  unfold compressBlockHC; dsimp only
  have core : match (if src.length ≤ 14 then some ([], 0) else loop next src cap (src.length - 14) (if depth = 0 then 65536 else depth) (2 * src.length + 2) []
      ⟨fun _ => 0, chain⟩ 0 0 0 (-1)) with | some (d, a) => Seqs src d a ∧ d.length ≤ cap | none => cap < bound src.length := by
    by_cases h14 : src.length ≤ 14
    · rw [ite_eq_left h14]; exact ⟨.nil, Nat.zero_le _⟩
    · rw [ite_eq_right h14]
      exact loop_ok hn hm (by omega) (by split <;> omega) _ _ _ (fun _ => False) _ _ _ _ .nil (Nat.zero_le _) ⟨fun _ h => h.elim, fun _ _ => .inl rfl, fun _ h => h.elim⟩
        (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _) (by split <;> omega)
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
example {max} : NextOk max fun _ t _ si _ sn _ _ => ([], Nat.max si sn, t) := by
  intro src t S start si anchor sn depth runAt _ _ _ _ h _ _
  have a : si ≤ Nat.max si sn := Nat.le_max_left ..
  have c : sn ≤ Nat.max si sn := Nat.le_max_right ..
  exact ⟨anchor, by simp, .nil, by omega, a, fun h => absurd rfl h, Nat.max_le.2 ⟨by omega, by omega⟩, .inl c, fun h => by omega⟩
#print axioms compressBlockHC_ok
end Lz4.Hc
