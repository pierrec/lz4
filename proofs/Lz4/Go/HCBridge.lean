import Lz4.Go.Bridge
import Lz4.Go.HC
/-! The HC code's values, as go2lean models them, in the terms of `Lz4/Spec/HC.lean`, and what the steps of `encodeHC` do. -/
namespace HcGo
open Lz4.Enc Lz4.Hc Lz4.Block Bridge
open Fmt (b nib ext encSeq)

/-- An `hcSeq`, as `pos`, `mLen` and `offset`. -/
def M (m : Int × Int × Int) : Match := ⟨m.1.toNat, m.2.1.toNat, m.2.2.toNat⟩
def Pos (m : Int × Int × Int) : Prop := 0 ≤ m.1 ∧ 0 ≤ m.2.1 ∧ 0 ≤ m.2.2

/-- `d[:di]` is sequences up to `a`. -/
def Done (d src : List Byte) (di a : Int) : Prop := 0 ≤ di ∧ 0 ≤ a ∧ di ≤ d.length ∧ Seqs src (d.take di.toNat) a.toNat
/-- And `l[i:]` are matches in order from there on. -/
def Todo (d src : List Byte) (l : List (Int × Int × Int)) (di a i : Int) : Prop :=
  Done d src di a ∧ 0 ≤ i ∧ (∀ m ∈ l, Pos m) ∧ ∃ e, Matches src a.toNat ((l.drop i.toNat).map M) e

/-- The token and the length of the literals, after sequences up to `a`. -/
def Head (d src : List Byte) (n a lLen mLen : Nat) : Prop := n ≤ d.length ∧ ∃ enc, Seqs src enc a ∧
  d.take n = enc ++ b (nib lLen * 16 + nib mLen) :: ext lLen
/-- The same, with `l` still to add to the length. -/
def LitRun (d src : List Byte) (di a lLen mLen l : Int) : Prop := 0 ≤ di ∧ 0 ≤ a ∧ 0 ≤ l ∧ di ≤ d.length ∧
  ∃ enc k : _, Seqs src enc a.toNat ∧ lLen = 15 + 255 * (k : Nat) + l ∧
    d.take di.toNat = enc ++ b (nib lLen.toNat * 16 + nib mLen.toNat) :: List.replicate k (b 255)
/-- `p` is sequences, and the one for `m` but for the end of its match length. -/
def Pre (p src : List Byte) (m : Match) : Prop := ∃ enc a, Seqs src enc a ∧ a ≤ m.pos ∧ m.Ok src ∧
  p = enc ++ b (nib (m.pos - a) * 16 + nib (m.len - 4)) :: (ext (m.pos - a) ++ (piece src a (m.pos - a) ++ [b (m.off % 256), b (m.off / 256)]))
def MatchRun (d src : List Byte) (m : Int × Int × Int) (di l : Int) : Prop := 0 ≤ di ∧ 0 ≤ l ∧ di ≤ d.length ∧
  ∃ p k : _, Pre p src (M m) ∧ m.2.1 = 19 + 255 * (k : Nat) + l ∧ d.take di.toNat = p ++ List.replicate k (b 255)

variable {d src enc p : List Byte} {a n lLen mLen : Nat} {m : Match}

theorem Pre.done (h : Pre p src m) : Seqs src (p ++ ext (m.len - 4)) (m.pos + m.len) := by
  obtain ⟨enc, a, s, le, o, rfl⟩ := h
  have := Seqs.snoc s le o.len o.off1 o.off2 o.off3 o.eq o.start o.end_
  have L : (piece src a (m.pos - a)).length = m.pos - a := piece_length (by have := o.start; omega)
  simpa only [encSeq, L, List.append_assoc, List.cons_append, List.nil_append] using this

/-- The token, where the literals have no length byte. -/
theorem head_small (s : Seqs src (d.take n) a) (hn : n < d.length) (l : lLen < 15) :
    Head (d.set n (b (nib lLen * 16 + nib mLen))) src (n + 1) a lLen mLen :=
  ⟨by simp; omega, d.take n, s, by rw [take_set hn]; simp [ext, l]⟩

theorem lit_start (s : Seqs src (d.take n) a) (hn : n < d.length) (l : 15 ≤ lLen) :
    LitRun (d.set n (b (nib lLen * 16 + nib mLen))) src (n + 1 : Nat) a lLen mLen (lLen - 15 : Nat) :=
  ⟨by omega, by omega, by omega, by simp; omega, d.take n, 0, by simpa using s, by omega, by
    simp only [Int.toNat_natCast]; rw [take_set hn]; simp⟩

theorem lit_step {di a lLen mLen l : Int} (r : LitRun d src di a lLen mLen l) (hn : di < d.length) (hl : 255 ≤ l) :
    LitRun (d.set di.toNat (b 255)) src (di + 1) a lLen mLen (l - 255) := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2⟩ := r
  refine ⟨by omega, r2, by omega, by simp; omega, enc, k + 1, s, by omega, ?_⟩
  rw [show (di + 1).toNat = di.toNat + 1 by omega, take_set (by omega), h2, List.replicate_succ']; simp

theorem ext_run {v k l : Nat} (h : v = 15 + 255 * k + l) (hl : l < 255) : ext v = List.replicate k (b 255) ++ [b l] := by
  simp only [ext, show ¬ v < 15 by omega, ite_false]
  rw [show (v - 15) / 255 = k by omega, show (v - 15) % 255 = l by omega]

theorem lit_end {di a lLen mLen l : Int} (r : LitRun d src di a lLen mLen l) (hn : di < d.length) (hl : l < 255) :
    Head (d.set di.toNat (b l.toNat)) src (di.toNat + 1) a.toNat lLen.toNat mLen.toNat := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2⟩ := r
  refine ⟨by simp; omega, enc, s, ?_⟩
  rw [take_set (by omega), h2, ext_run (show lLen.toNat = 15 + 255 * k + l.toNat by omega) (by omega)]; simp

/-- The literals and the offset. -/
theorem head_pre {d' : List Byte} (h : Head d src n a (m.pos - a) (m.len - 4)) (le : a ≤ m.pos) (o : m.Ok src)
    (c : d'.take (n + (m.pos - a)) = d.take n ++ piece src a (m.pos - a)) (z : n + (m.pos - a) + 1 < d'.length) :
    Pre (((d'.set (n + (m.pos - a)) (b (m.off % 256))).set (n + (m.pos - a) + 1) (b (m.off / 256))).take (n + (m.pos - a) + 2)) src m := by
  obtain ⟨_, enc, s, e⟩ := h
  refine ⟨enc, a, s, le, o, ?_⟩
  rw [take_set (by simpa using z), take_set (by omega), c, e]; simp

theorem match_start {m : Int × Int × Int} (h : Pre (d.take n) src (M m)) (hn : n ≤ d.length) (l : 19 ≤ m.2.1) :
    MatchRun d src m n (m.2.1 - 19) :=
  ⟨by omega, by omega, by omega, d.take n, 0, h, by omega, by simp⟩

theorem match_step {m : Int × Int × Int} {di l : Int} (r : MatchRun d src m di l) (hn : di < d.length) (hl : 255 ≤ l) :
    MatchRun (d.set di.toNat (b 255)) src m (di + 1) (l - 255) := by
  obtain ⟨r1, r2, r3, p, k, h, h1, h2⟩ := r
  refine ⟨by omega, by omega, by simp; omega, p, k + 1, h, by omega, ?_⟩
  rw [show (di + 1).toNat = di.toNat + 1 by omega, take_set (by omega), h2, List.replicate_succ']; simp

theorem match_end {m : Int × Int × Int} {di l : Int} (r : MatchRun d src m di l) (hn : di < d.length) (hl : l < 255) :
    Seqs src ((d.set di.toNat (b l.toNat)).take (di.toNat + 1)) ((M m).pos + (M m).len) := by
  obtain ⟨r1, r2, r3, p, k, h, h1, h2⟩ := r
  have q := h.done
  rw [ext_run (show (M m).len - 4 = 15 + 255 * k + l.toNat by simp only [M]; omega) (by omega)] at q
  rw [take_set (by omega), h2]; simpa using q

theorem match_small (h : Pre (d.take n) src m) (l : m.len < 19) : Seqs src (d.take n) (m.pos + m.len) := by
  have q := h.done; simpa [ext, show m.len - 4 < 15 by omega] using q

/-! ### Room: if one of these has none, `d` is too short for `src` -/
theorem Done.short {di a : Int} (h : Done d src di a) (c : d.length ≤ di) : d.length < bound src.length :=
  Bridge.short_core h.2.2.2 (by rw [List.length_take]; omega)
theorem LitRun.short {di a lLen mLen l : Int} (r : LitRun d src di a lLen mLen l) (le : a + lLen ≤ src.length) (c : d.length ≤ di) : d.length < bound src.length := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2⟩ := r
  have h2 := congrArg List.length h2
  simp only [List.length_take, List.length_append, List.length_cons, List.length_replicate] at h2
  have := s.size; simp only [bound]; omega
theorem Head.short (h : Head d src n a lLen mLen) (le : a + lLen + 12 ≤ src.length) (c : d.length ≤ n + lLen + 1) : d.length < bound src.length := by
  obtain ⟨h1, enc, s, h2⟩ := h
  have h2 := congrArg List.length h2
  simp only [List.length_take, List.length_append, List.length_cons, ext_length] at h2
  have := s.size; simp only [bound]; split at h2 <;> omega
theorem MatchRun.short {m : Int × Int × Int} {di l : Int} (r : MatchRun d src m di l) (c : d.length ≤ di) : d.length < bound src.length := by
  obtain ⟨r1, r2, r3, p, k, ⟨enc, a, s, le, o, h⟩, h1, h2⟩ := r
  have h2 := congrArg List.length h2
  have := o.end_; have := o.len
  have L : (M m).len = m.2.1.toNat := rfl
  rw [h] at h2
  simp only [List.length_take, List.length_append, List.length_cons, List.length_nil, List.length_replicate, ext_length, piece_length (show a + ((M m).pos - a) ≤ src.length by omega)] at h2
  have := s.size; simp only [bound]; split at h2 <;> omega

/-! ### The list of matches -/
variable {l : List (Int × Int × Int)} {di an i a' : Int}
theorem Todo.next (h : Todo d src l di an i) (hi : i.toNat < l.length) :
    Pos l[i.toNat] ∧ an.toNat ≤ (M l[i.toNat]).pos ∧ (M l[i.toNat]).Ok src ∧
      ∃ e, Matches src ((M l[i.toNat]).pos + (M l[i.toNat]).len) ((l.drop (i.toNat + 1)).map M) e := by
  obtain ⟨_, _, p, e, m⟩ := h
  rw [List.drop_eq_getElem_cons hi, List.map_cons] at m
  cases m with | cons h1 h2 h3 => exact ⟨p _ (List.getElem_mem hi), h1, h2, e, h3⟩
theorem Todo.step {d' : List Byte} {di' an' : Int} (h : Todo d src l di an i) (hi : i.toNat < l.length)
    (s : Done d' src di' an') (e : an' = l[i.toNat].1 + l[i.toNat].2.1) : Todo d' src l di' an' (i + 1) := by
  have ⟨q, _, _, e', m⟩ := h.next hi
  refine ⟨s, by have := h.2.1; omega, h.2.2.1, e', ?_⟩
  rw [show (i + 1).toNat = i.toNat + 1 by have := h.2.1; omega, show an'.toNat = (M l[i.toNat]).pos + (M l[i.toNat]).len by
    have := q.1; have := q.2.1; simp only [M]; omega]
  exact m

/-- Where matches from `a` on end. -/
def End (l : List (Int × Int × Int)) (a : Int) : Int := match l.getLast? with | some m => m.1 + m.2.1 | none => a
theorem End.step {i : Nat} (h : i < l.length) : End (l.take (i + 1)) a' = l[i].1 + l[i].2.1 := by
  have e : (l.take (i + 1)).getLast? = some l[i] := by rw [← List.take_append_getElem h, List.getLast?_concat]
  simp only [End, e]
theorem End.of {l : List (Int × Int × Int)} : ∀ {a : Int} {e : Nat}, 0 ≤ a → (∀ m ∈ l, Pos m) → Matches src a.toNat (l.map M) e → End l a = e := by
  induction l with
  | nil => intro a e h _ m; cases m; simp [End]; omega
  | cons x l ih =>
    intro a e h p m
    cases m with | cons _ _ m =>
    have ⟨q1, q2, _⟩ := p x (List.mem_cons_self ..)
    have := ih (a := x.1 + x.2.1) (by omega) (fun m h => p m (List.mem_cons_of_mem _ h)) (by
      rw [show (x.1 + x.2.1).toNat = (M x).pos + (M x).len by simp only [M]; omega]; exact m)
    rw [← this]
    cases l with
    | nil => rfl
    | cons y l =>
      have e : (y :: l).getLast? = some ((y :: l).getLast (by simp)) := List.getLast?_eq_some_getLast _
      simp only [End, List.getLast?_cons_cons, e]

/-! ### The loop of `compressBlockHC` -/
open Go2Lean (Slice)
/-- An entry of a table, as the assembly reads it: unsigned, in at most 4 bytes. -/
def entry {T : Type} [Go2Lean.GoInteger T] (x : T) : Nat := (Go2Lean.GoInteger.toGoInt x % 4294967296).toNat
def tabs {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (hash chain : Slice T) : Tabs := ⟨fun h => entry hash.data[h]!, fun p => entry chain.data[p]!⟩
/-- Pointers to two tables. -/
def Arrays {T : Type} (hash chain : Option (Slice T)) : Prop := ∃ h c, hash = some h ∧ chain = some c ∧ h.data.size = 65536 ∧ c.data.size = 65536
/-- An `hcSeq` as the assembly writes it, in unsigned words. -/
def word (m : Int × Int × Int) : Match := ⟨(m.1 % 4294967296).toNat, (m.2.1 % 4294967296).toNat, (m.2.2 % 4294967296).toNat⟩
/-- All that a call of the assembly works on. -/
def vars {T : Type} [Go2Lean.GoInteger T] (src : Slice UInt8) (hash chain : Option (Slice T)) (l : List (Int × Int × Int)) : Lz4.Hc.Vars :=
  ⟨bytes src, (hash.getD default).data.toList.map entry, (chain.getD default).data.toList.map entry, l.map word⟩
/-- The tables have positions of `src` before `a`, each in the entry for its hash. -/
def Sound {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (src : List Byte) (hash chain : Slice T) (a : Int) : Prop :=
  hash.data.size = 65536 ∧ chain.data.size = 65536 ∧ 0 ≤ a ∧ (tabs hash chain).Hashed src ∧ ∃ S, (tabs hash chain).Ok S a.toNat
/-- Each entry of `hash` is 0, or a position from `i` on of 4 bytes of `src`, where their hash puts it. -/
def Placed {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (src : List Byte) (hash : Slice T) (i : Int) : Prop :=
  ∀ h : Nat, h < 65536 → entry hash.data[h]! = 0 ∨ hashAt src (entry hash.data[h]!) = h ∧ i ≤ entry hash.data[h]! ∧ entry hash.data[h]! + 4 ≤ src.length
theorem Sound.placed {T : Type} [Inhabited T] [Go2Lean.GoInteger T] {src : List Byte} {hash chain : Slice T} {a : Int} (h : Sound src hash chain a) (l : a = 0 ∨ a + 3 ≤ src.length) :
    Placed src hash 0 := by
  obtain ⟨_, _, a0, H, S, o⟩ := h
  intro h hh
  rcases o.hash h hh with z | s
  · exact .inl z
  refine (H h hh).imp id fun e => ⟨e, by omega, ?_⟩
  have : entry hash.data[h]! < a.toNat := o.lt _ s
  omega
/-- What `CompressBlock` keeps of its tables from one call to the next. -/
def Ready {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (hash chain : Slice T) (start : Int) (dirty : Bool) : Prop :=
  hash.data.size = 65536 ∧ chain.data.size = 65536 ∧ start = 0 ∧ (dirty = false → ∀ h : Nat, h < 65536 → entry hash.data[h]! = 0)
/-- `T` can hold each position in a source of `n` bytes. -/
def Fits (T : Type) [Go2Lean.GoInteger T] (n : Nat) : Prop := ∀ p : Nat, p < n → Go2Lean.GoInteger.toGoInt (Go2Lean.GoInteger.ofGoInt p : T) = p
/-- `l` are matches that a call may find, if it can return `room` of them. -/
def Finds (src : List Byte) (l : List (Int × Int × Int)) (room : Nat) (low longest nxt : Int) : Prop :=
  (∀ m ∈ l, Pos m ∧ longest.toNat < (M m).len ∧ (M m).pos < nxt.toNat) ∧ ∃ e, Matches src low.toNat (l.map M) e ∧ (l.length = room → nxt.toNat + 3 ≤ e)
def One (src : List Byte) (m : Int × Int × Int) (low longest nxt : Int) : Prop := Pos m ∧ (M m).One src low.toNat longest.toNat nxt.toNat
def At2 (src : List Byte) (m0 m1 : Int × Int × Int) (start a : Int) : Prop := Pos m0 ∧ Pos m1 ∧ Search2 src start.toNat a.toNat (M m0) (M m1)
def At3 (src : List Byte) (m1 m2 : Int × Int × Int) (start a : Int) : Prop := Pos m1 ∧ Pos m2 ∧ Search3 src start.toNat a.toNat (M m1) (M m2)
def After (m m1 r : Int × Int × Int) : Prop := M r = (M m).after (M m1) ∧ 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ r.2.2 = m.2.2

theorem Finds.one {l : List (Int × Int × Int)} {low longest nxt : Int} (h : Finds src l 1 low longest nxt) (z : l.length = 1) (hl : 0 < l.length) :
    One src l[0] low longest nxt := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 z
  obtain ⟨h1, e, h2, h3⟩ := h
  have ⟨p, q1, q2⟩ := h1 x (List.mem_singleton_self x)
  have h3 := h3 rfl
  cases h2 with | cons a b c =>
  cases c
  exact ⟨p, b, a, q1, q2, h3⟩
end HcGo
