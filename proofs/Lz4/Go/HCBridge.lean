import Lz4.Go.Bridge
import Lz4.Go.HC
/-! The HC code's values, as go2lean models them, in the terms of `Lz4/Contract/HC.lean`, and what the steps of `encodeHC` do. -/
namespace HcGo
open Lz4.Enc Lz4.Hc Lz4.Block Bridge
open Fmt (b nib ext encSeq)

/-- An `hcSeq`, as `pos`, `mLen` and `offset`. -/
def M (m : Int × Int × Int) : Match := ⟨m.1.toNat, m.2.1.toNat, m.2.2.toNat⟩
def Pos (m : Int × Int × Int) : Prop := 0 ≤ m.1 ∧ 0 ≤ m.2.1 ∧ 0 ≤ m.2.2

/-- `enc` is `p`, and then sequences from `f` up to `a`. -/
def From (p src : List Byte) (f : Nat) (enc : List Byte) (a : Nat) : Prop := ∃ e, enc = p ++ e ∧ Seqs src f e a
theorem From.snoc {p src enc : List Byte} {f a s m off : Nat} (h : From p src f enc a) (h1 : a ≤ s) (h2 : 4 ≤ m) (h3 : 1 ≤ off) (h4 : off ≤ 65535) (h5 : off ≤ s)
    (h6 : ∀ i, i < m → src.getD (s + i) 0 = src.getD (s + i - off) 0) (h7 : s + 12 ≤ src.length) (h8 : s + m + 5 ≤ src.length) :
    From p src f (enc ++ encSeq (piece src a (s - a)) off m) (s + m) := by
  obtain ⟨e, rfl, h⟩ := h; exact ⟨_, List.append_assoc .., h.snoc h1 h2 h3 h4 h5 h6 h7 h8⟩
theorem From.size {p src enc : List Byte} {f a : Nat} (h : From p src f enc a) : 255 * enc.length ≤ 255 * p.length + 256 * (a - f) ∧ f ≤ a := by
  obtain ⟨e, rfl, h⟩ := h; have := h.size; have := h.ge; rw [List.length_append]; omega
/-- `d` has so little room after `n` bytes that what precedes them, and a block for the rest of `src` from `f` on, need not fit in it. -/
def Tight (d src : List Byte) (n f : Nat) : Prop := 255 * d.length ≤ 255 * n + 256 * (src.length - f) + 3571

/-- `d[:di]` is `p`, and then sequences from `f` up to `a`. -/
def Done (d p src : List Byte) (f : Nat) (di a : Int) : Prop := 0 ≤ di ∧ 0 ≤ a ∧ di ≤ d.length ∧ From p src f (d.take di.toNat) a.toNat
/-- And `l[i:]` are matches in order from there on. -/
def Todo (d p src : List Byte) (f : Nat) (l : List (Int × Int × Int)) (di a i : Int) : Prop :=
  Done d p src f di a ∧ 0 ≤ i ∧ (∀ m ∈ l, Pos m) ∧ ∃ e, Matches src a.toNat ((l.drop i.toNat).map M) e

/-- The token and the length of the literals, after sequences up to `a`. -/
def Head (d p src : List Byte) (f n a lLen mLen : Nat) : Prop := n ≤ d.length ∧ ∃ enc, From p src f enc a ∧
  d.take n = enc ++ b (nib lLen * 16 + nib mLen) :: ext lLen
/-- The same, with `l` still to add to the length. -/
def LitRun (d p src : List Byte) (f : Nat) (di a lLen mLen l : Int) : Prop := 0 ≤ di ∧ 0 ≤ a ∧ 0 ≤ l ∧ di ≤ d.length ∧
  ∃ enc k : _, From p src f enc a.toNat ∧ lLen = 15 + 255 * (k : Nat) + l ∧
    d.take di.toNat = enc ++ b (nib lLen.toNat * 16 + nib mLen.toNat) :: List.replicate k (b 255)
/-- `q` is `p`, sequences, and the one for `m` but for the end of its match length. -/
def Pre (q p src : List Byte) (f : Nat) (m : Match) : Prop := ∃ enc a, From p src f enc a ∧ a ≤ m.pos ∧ m.Ok src ∧
  q = enc ++ b (nib (m.pos - a) * 16 + nib (m.len - 4)) :: (ext (m.pos - a) ++ (piece src a (m.pos - a) ++ [b (m.off % 256), b (m.off / 256)]))
def MatchRun (d p src : List Byte) (f : Nat) (m : Int × Int × Int) (di l : Int) : Prop := 0 ≤ di ∧ 0 ≤ l ∧ di ≤ d.length ∧
  ∃ q k : _, Pre q p src f (M m) ∧ m.2.1 = 19 + 255 * (k : Nat) + l ∧ d.take di.toNat = q ++ List.replicate k (b 255)

variable {d src enc p q : List Byte} {f a n lLen mLen : Nat} {m : Match}

theorem Pre.done (h : Pre q p src f m) : From p src f (q ++ ext (m.len - 4)) (m.pos + m.len) := by
  obtain ⟨enc, a, s, le, o, rfl⟩ := h
  have := From.snoc s le o.len o.off1 o.off2 o.off3 o.eq o.start o.end_
  have L : (piece src a (m.pos - a)).length = m.pos - a := piece_length (by have := o.start; omega)
  simpa only [encSeq, L, List.append_assoc, List.cons_append, List.nil_append] using this

/-- The token, where the literals have no length byte. -/
theorem head_small (s : From p src f (d.take n) a) (hn : n < d.length) (l : lLen < 15) :
    Head (d.set n (b (nib lLen * 16 + nib mLen))) p src f (n + 1) a lLen mLen :=
  ⟨by simp; omega, d.take n, s, by rw [take_set hn]; simp [ext, l]⟩

theorem lit_start (s : From p src f (d.take n) a) (hn : n < d.length) (l : 15 ≤ lLen) :
    LitRun (d.set n (b (nib lLen * 16 + nib mLen))) p src f (n + 1 : Nat) a lLen mLen (lLen - 15 : Nat) :=
  ⟨by omega, by omega, by omega, by simp; omega, d.take n, 0, by simpa using s, by omega, by
    simp only [Int.toNat_natCast]; rw [take_set hn]; simp⟩

theorem lit_step {di a lLen mLen l : Int} (r : LitRun d p src f di a lLen mLen l) (hn : di < d.length) (hl : 255 ≤ l) :
    LitRun (d.set di.toNat (b 255)) p src f (di + 1) a lLen mLen (l - 255) := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2⟩ := r
  refine ⟨by omega, r2, by omega, by simp; omega, enc, k + 1, s, by omega, ?_⟩
  rw [show (di + 1).toNat = di.toNat + 1 by omega, take_set (by omega), h2, List.replicate_succ']; simp

theorem ext_run {v k l : Nat} (h : v = 15 + 255 * k + l) (hl : l < 255) : ext v = List.replicate k (b 255) ++ [b l] := by
  simp only [ext, show ¬ v < 15 by omega, ite_false]
  rw [show (v - 15) / 255 = k by omega, show (v - 15) % 255 = l by omega]

theorem lit_end {di a lLen mLen l : Int} (r : LitRun d p src f di a lLen mLen l) (hn : di < d.length) (hl : l < 255) :
    Head (d.set di.toNat (b l.toNat)) p src f (di.toNat + 1) a.toNat lLen.toNat mLen.toNat := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2⟩ := r
  refine ⟨by simp; omega, enc, s, ?_⟩
  rw [take_set (by omega), h2, ext_run (show lLen.toNat = 15 + 255 * k + l.toNat by omega) (by omega)]; simp

/-- The literals and the offset. -/
theorem head_pre {d' : List Byte} (h : Head d p src f n a (m.pos - a) (m.len - 4)) (le : a ≤ m.pos) (o : m.Ok src)
    (c : d'.take (n + (m.pos - a)) = d.take n ++ piece src a (m.pos - a)) (z : n + (m.pos - a) + 1 < d'.length) :
    Pre (((d'.set (n + (m.pos - a)) (b (m.off % 256))).set (n + (m.pos - a) + 1) (b (m.off / 256))).take (n + (m.pos - a) + 2)) p src f m := by
  obtain ⟨_, enc, s, e⟩ := h
  refine ⟨enc, a, s, le, o, ?_⟩
  rw [take_set (by simpa using z), take_set (by omega), c, e]; simp

theorem match_start {m : Int × Int × Int} (h : Pre (d.take n) p src f (M m)) (hn : n ≤ d.length) (l : 19 ≤ m.2.1) :
    MatchRun d p src f m n (m.2.1 - 19) :=
  ⟨by omega, by omega, by omega, d.take n, 0, h, by omega, by simp⟩

theorem match_step {m : Int × Int × Int} {di l : Int} (r : MatchRun d p src f m di l) (hn : di < d.length) (hl : 255 ≤ l) :
    MatchRun (d.set di.toNat (b 255)) p src f m (di + 1) (l - 255) := by
  obtain ⟨r1, r2, r3, q, k, h, h1, h2⟩ := r
  refine ⟨by omega, by omega, by simp; omega, q, k + 1, h, by omega, ?_⟩
  rw [show (di + 1).toNat = di.toNat + 1 by omega, take_set (by omega), h2, List.replicate_succ']; simp

theorem match_end {m : Int × Int × Int} {di l : Int} (r : MatchRun d p src f m di l) (hn : di < d.length) (hl : l < 255) :
    From p src f ((d.set di.toNat (b l.toNat)).take (di.toNat + 1)) ((M m).pos + (M m).len) := by
  obtain ⟨r1, r2, r3, q, k, h, h1, h2⟩ := r
  have w := h.done
  rw [ext_run (show (M m).len - 4 = 15 + 255 * k + l.toNat by simp only [M]; omega) (by omega)] at w
  rw [take_set (by omega), h2]; simpa using w

theorem match_small (h : Pre (d.take n) p src f m) (l : m.len < 19) : From p src f (d.take n) (m.pos + m.len) := by
  have w := h.done; simpa [ext, show m.len - 4 < 15 by omega] using w

/-! ### Room: if one of these has none, `d` is too short -/
theorem Done.short {di a : Int} (h : Done d p src f di a) (ha : a ≤ src.length) (c : d.length ≤ di) : Tight d src p.length f := by
  obtain ⟨h1, h2, h3, s⟩ := h
  have := s.size; rw [List.length_take] at this; simp only [Tight]; omega
theorem LitRun.short {di a lLen mLen l : Int} (r : LitRun d p src f di a lLen mLen l) (le : a + lLen ≤ src.length) (c : d.length ≤ di) : Tight d src p.length f := by
  obtain ⟨r1, r2, r3, r4, enc, k, s, h1, h2⟩ := r
  have h2 := congrArg List.length h2
  simp only [List.length_take, List.length_append, List.length_cons, List.length_replicate] at h2
  have := s.size; simp only [Tight]; omega
theorem Head.short (h : Head d p src f n a lLen mLen) (le : a + lLen + 12 ≤ src.length) (c : d.length ≤ n + lLen + 1) : Tight d src p.length f := by
  obtain ⟨h1, enc, s, h2⟩ := h
  have h2 := congrArg List.length h2
  simp only [List.length_take, List.length_append, List.length_cons, ext_length] at h2
  have := s.size; simp only [Tight]; split at h2 <;> omega
theorem MatchRun.short {m : Int × Int × Int} {di l : Int} (r : MatchRun d p src f m di l) (c : d.length ≤ di) : Tight d src p.length f := by
  obtain ⟨r1, r2, r3, q, k, ⟨enc, a, s, le, o, h⟩, h1, h2⟩ := r
  have h2 := congrArg List.length h2
  have := o.end_; have := o.len
  have L : (M m).len = m.2.1.toNat := rfl
  rw [h] at h2
  simp only [List.length_take, List.length_append, List.length_cons, List.length_nil, List.length_replicate, ext_length, piece_length (show a + ((M m).pos - a) ≤ src.length by omega)] at h2
  have := s.size; simp only [Tight]; split at h2 <;> omega

/-! ### The list of matches -/
variable {l : List (Int × Int × Int)} {di an i a' : Int}
theorem Todo.next (h : Todo d p src f l di an i) (hi : i.toNat < l.length) :
    Pos l[i.toNat] ∧ an.toNat ≤ (M l[i.toNat]).pos ∧ (M l[i.toNat]).Ok src ∧
      ∃ e, Matches src ((M l[i.toNat]).pos + (M l[i.toNat]).len) ((l.drop (i.toNat + 1)).map M) e := by
  obtain ⟨_, _, ps, e, m⟩ := h
  rw [List.drop_eq_getElem_cons hi, List.map_cons] at m
  cases m with | cons h1 h2 h3 => exact ⟨ps _ (List.getElem_mem hi), h1, h2, e, h3⟩
theorem Todo.step {d' : List Byte} {di' an' : Int} (h : Todo d p src f l di an i) (hi : i.toNat < l.length)
    (s : Done d' p src f di' an') (e : an' = l[i.toNat].1 + l[i.toNat].2.1) : Todo d' p src f l di' an' (i + 1) := by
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
def tabs {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (hash chain : Slice T) : Tabs := ⟨fun h => entry hash.data[h]!, fun p => entry chain.data[p]!⟩
/-- Pointers to two tables. -/
def Arrays {T : Type} (hash chain : Option (Slice T)) : Prop := ∃ h c, hash = some h ∧ chain = some c ∧ h.data.size = 65536 ∧ c.data.size = 65536
/-- The tables have positions of `src` before `a`, each in the entry for its hash if there is no dictionary, `src[:dl]`. If there is one,
its bytes may have changed since the tables were made. -/
def Sound {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (src : List Byte) (hash chain : Slice T) (dl a : Int) : Prop :=
  hash.data.size = 65536 ∧ chain.data.size = 65536 ∧ 0 ≤ a ∧ (dl = 0 → (tabs hash chain).Hashed src) ∧ ∃ S, (tabs hash chain).Ok S a.toNat
/-- Each entry of `hash` is 0, or a position from `i` on of 4 bytes of `src`, where their hash puts it. -/
def Placed {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (src : List Byte) (hash : Slice T) (i : Int) : Prop :=
  ∀ h : Nat, h < 65536 → entry hash.data[h]! = 0 ∨ hashAt src (entry hash.data[h]!) = h ∧ i ≤ entry hash.data[h]! ∧ entry hash.data[h]! + 4 ≤ src.length
theorem Sound.placed {T : Type} [Inhabited T] [Go2Lean.GoInteger T] {src : List Byte} {hash chain : Slice T} {a : Int} (h : Sound src hash chain 0 a) (l : a = 0 ∨ a + 3 ≤ src.length) :
    Placed src hash 0 := by
  obtain ⟨_, _, a0, H, S, o⟩ := h
  intro h hh
  rcases o.hash h hh with z | s
  · exact .inl z
  refine (H rfl h hh).imp id fun e => ⟨e, by omega, ?_⟩
  have : entry hash.data[h]! < a.toNat := o.lt _ s
  omega
/-- `T` can hold each position in a source of `n` bytes, and nothing that takes more than 32 bits. -/
def Fits (T : Type) [Go2Lean.GoInteger T] (n : Nat) : Prop := (∀ p : Nat, p < n → Go2Lean.GoInteger.toGoInt (Go2Lean.GoInteger.ofGoInt p : T) = p) ∧
  ∀ x : T, -2147483648 ≤ Go2Lean.GoInteger.toGoInt x ∧ Go2Lean.GoInteger.toGoInt x < 2147483648
/-- `l` are matches that a call may find, if it can return `room` of them. -/
def Finds (src : List Byte) (l : List (Int × Int × Int)) (room : Nat) (low longest nxt : Int) : Prop :=
  (∀ m ∈ l, Pos m ∧ longest.toNat < (M m).len ∧ (M m).pos < nxt.toNat) ∧ ∃ e, Matches src low.toNat (l.map M) e ∧ (l.length = room → nxt.toNat + 3 ≤ e)
/-- `l` are matches in order, from `low` or later up to `last`, longer than `longest`, that start before `si`. -/
def UpTo (src : List Byte) (l : List (Int × Int × Int)) (low longest si last : Int) : Prop :=
  (∀ m ∈ l, Pos m ∧ longest.toNat < (M m).len ∧ (M m).pos < si.toNat) ∧ Matches src low.toNat (l.map M) last.toNat
/-- The tables have positions up to `si`, and `next` is one of those before it, or 0. -/
def Walks {T : Type} [Inhabited T] [Go2Lean.GoInteger T] (hash chain : Slice T) (si next : Int) : Prop :=
  0 ≤ next ∧ next ≤ si ∧ ∃ S, (tabs hash chain).Ok S (si.toNat + 1) ∧ (next = 0 ∨ S next.toNat ∧ next < si)
/-- The `best` bytes from `back` bytes before `si` on are those `off` bytes before them, and may be a match that a call finds. -/
structure Chosen (a : Array UInt8) (si low sn longest best back off : Int) : Prop where
  o1 : 1 ≤ off
  o2 : off ≤ 65535
  o3 : off ≤ si - back
  b0 : 0 ≤ back
  b1 : back ≤ si - low
  long : longest < best
  l4 : back + 4 ≤ best
  end_ : si - back + best ≤ sn + 7
  eq : ∀ k : Nat, k < best.toNat → a[(si - back - off).toNat + k]! = a[(si - back).toNat + k]!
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
