import Lz4.Go.Bridge
import Lz4.Decode.DecMatch
/-! What the steps of the pure-Go decoder do, on lists. The spec from the middle of a sequence is `afterLit` and what follows it, of
`Lz4/Decode/DecMatch.lean`. -/
namespace DecGo
open Lz4 Lz4.Decode.Dec
open Lz4.Block (lengthExt sequence sequences decode sequence_lt)
open Fmt (nib ext encSeq encLast)

/-! ### The rest of a block -/
/-- What `s` decodes to, after `out`. -/
def Rest (D : List Byte) (cap : Nat) (s out : List Byte) : Option (List Byte) := sequences D cap s.length s out
/-- The same, from what the spec of a part of a sequence says. -/
def Next (D : List Byte) (cap : Nat) (o : Option (List Byte × List Byte)) : Option (List Byte) := o.bind fun (s, out) => Rest D cap s out

variable {D S d d' r out fin s : List Byte} {cap si di low lit off m n : Nat}

theorem fuel : ∀ (f g : Nat) (s out : List Byte), s.length ≤ f → s.length ≤ g → sequences D cap f s out = sequences D cap g s out := by
  intro f
  induction f with
  | zero =>
    intro g s out h _
    have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases g <;> rfl
  | succ f ih =>
    intro g s out h h'
    cases s with
    | nil => cases g <;> rfl
    | cons t s =>
      simp only [List.length_cons] at h h'
      obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      simp only [sequences]
      cases q : sequence D cap (t :: s) out with
      | none => rfl
      | some p =>
        obtain ⟨s', o'⟩ := p
        have := sequence_lt q
        simp only [List.length_cons] at this
        exact ih _ _ _ (by dsimp only; omega) (by dsimp only; omega)
theorem rest_nil : Rest D cap [] out = some out := rfl
theorem rest_cons (t : Byte) : Rest D cap (t :: s) out = Next D cap (sequence D cap (t :: s) out) := by
  simp only [Rest, Next, List.length_cons, sequences]
  cases q : sequence D cap (t :: s) out with
  | none => rfl
  | some p =>
    have := sequence_lt (s' := p.1) (o' := p.2) q
    simp only [List.length_cons] at this
    exact fuel _ _ _ _ (by omega) (Nat.le_refl _)

/-- A block of `n` bytes, or what is left of one, decodes to `n - 1` bytes or more, if that is at most 15. -/
theorem rest_long : ∀ (f : Nat) (s out : List Byte), sequences D cap f s out = some fin → s ≠ [] → out.length + min (s.length - 1) 15 ≤ fin.length := by
  intro f
  induction f with
  | zero => intro s out h hs; cases s with | nil => exact absurd rfl hs | cons => simp [sequences] at h
  | succ f ih =>
    intro s out h hs
    cases s with
    | nil => exact absurd rfl hs
    | cons t s =>
      simp only [sequences, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s', o'⟩, hq, h⟩ := h
      dsimp only at h
      have nil : s' = [] → o' = fin := by rintro rfl; cases f <;> simpa [sequences] using h
      obtain ⟨_, ⟨lits, low, _, e, e', rfl⟩ | ⟨lits, off, m, h4, _, _, _, _, e, rfl⟩⟩ := Fmt.sequence_inv hq
      · have e := congrArg List.length e
        rw [← nil e']
        simp only [encLast, List.length_cons, List.length_append, Enc.ext_length] at e ⊢
        split at e <;> omega
      · have e := congrArg List.length e
        simp only [encSeq, List.length_cons, List.length_append, Enc.ext_length] at e
        by_cases z : s' = []
        · rw [← nil z]; subst z
          simp only [List.length_append, List.length_cons, List.length_nil] at e ⊢
          split at e <;> split at e <;> omega
        · have := ih _ _ h z
          simp only [List.length_append, List.length_cons] at this ⊢
          have : 0 < s'.length := List.length_pos_iff.2 z
          split at e <;> split at e <;> omega

theorem rest_cap (h : Rest D cap s out = some fin) (hc : out.length ≤ cap) : fin.length ≤ cap := (Fmt.sequences_inv _ _ _ _ h hc).1

/-- With 17 bytes of `src` left from the literals on, 1 to 16 of which are literals, the block decodes to 16 more bytes or to nothing. So
the shortcut for the literals does not reject a block that fits. -/
theorem lit_room (h1 : 1 ≤ lit) (h2 : lit ≤ 16) (hs : 17 ≤ s.length) (hl : low ≤ 15) (hc : cap < out.length + 16) :
    Next D cap (afterLit D cap low lit s out) = none := by
  apply Option.eq_none_iff_forall_ne_some.2
  intro fin h
  simp only [Next, afterLit, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s', o'⟩, h, hr⟩ := h
  split at h
  · cases h
  have sl : (s.drop lit).length = s.length - lit := List.length_drop
  have ol : (out ++ s.take lit).length = out.length + lit := by simp; omega
  generalize s.drop lit = q at h sl
  match q, h, sl with
  | [], h, sl => simp only [List.length_nil] at sl; omega
  | [_], h, _ => cases h
  | a :: b :: q, h, sl =>
    simp only [afterMatch, afterOff, afterLen, Option.bind_eq_some_iff] at h
    obtain ⟨⟨n, r⟩, hn, h'⟩ := h
    dsimp only at h'; split at h'
    · cases h'
    cases h'
    obtain ⟨_, e⟩ := Fmt.length_inv hl hn
    have e := congrArg List.length e
    simp only [List.length_append, Enc.ext_length, List.length_cons] at e sl
    have c1 := rest_cap hr (by rw [cm_length]; omega)
    dsimp only at hr
    by_cases z : s' = []
    · subst z
      have : _ = fin := Option.some.inj (rest_nil.symm.trans hr)
      rw [← this, cm_length] at c1
      simp only [List.length_nil] at e
      split at e <;> omega
    · have := rest_long _ _ _ hr z
      rw [cm_length] at this
      have : 0 < s'.length := List.length_pos_iff.2 z
      split at e <;> omega

/-! ### Where the decoder is. `d` is `dst`, `S` is `src` and `D` is the dictionary. -/
/-- Before a sequence. -/
def At (D S d : List Byte) (si di : Nat) : Prop := si ≤ S.length ∧ di ≤ d.length ∧ decode D d.length S = Rest D d.length (S.drop si) (d.take di)
/-- In the length of the literals, with `lit` so far. -/
def InLit (D S d : List Byte) (si di low lit : Nat) : Prop := si ≤ S.length ∧ di ≤ d.length ∧ low ≤ 15 ∧ 1 ≤ lit ∧ lit ≤ 15 + 255 * si ∧
  decode D d.length S = Next D d.length ((lengthExt (S.drop si)).bind fun (n, r) => afterLit D d.length low (lit + n) r (d.take di))
/-- Before the literals. -/
def Lit (D S d : List Byte) (si di low lit : Nat) : Prop := si ≤ S.length ∧ di ≤ d.length ∧ low ≤ 15 ∧ lit ≤ 15 + 255 * si ∧
  decode D d.length S = Next D d.length (afterLit D d.length low lit (S.drop si) (d.take di))
/-- After the literals. -/
def Mid (D S d : List Byte) (si di low : Nat) : Prop := si ≤ S.length ∧ di ≤ d.length ∧ low ≤ 15 ∧
  decode D d.length S = Next D d.length (afterMatch D d.length low (S.drop si) (d.take di))
/-- In the length of the match, with `m` so far. -/
def InLen (D S d : List Byte) (si di off m : Nat) : Prop := si ≤ S.length ∧ di ≤ d.length ∧ 1 ≤ off ∧ off ≤ 65535 ∧ 4 ≤ m ∧ m ≤ 19 + 255 * si ∧
  decode D d.length S = Next D d.length ((lengthExt (S.drop si)).bind fun (n, r) => afterLen D d.length (m - 4 + n) off r (d.take di))
/-- Before a match of `m` bytes. -/
def Len (D S d : List Byte) (si di off m : Nat) : Prop := si ≤ S.length ∧ di ≤ d.length ∧ 1 ≤ off ∧ off ≤ 65535 ∧ 4 ≤ m ∧ m ≤ 19 + 255 * si ∧
  decode D d.length S = Next D d.length (afterLen D d.length (m - 4) off (S.drop si) (d.take di))
/-- In a match with `m` bytes to go, that starts in `dst`. -/
def Rep (D S d : List Byte) (si di off m : Nat) : Prop := si ≤ S.length ∧ 1 ≤ off ∧ off ≤ 65535 ∧ off ≤ di ∧ m ≤ 19 + 255 * si ∧
  (d.length < di + m → decode D d.length S = none) ∧
  (di + m ≤ d.length → decode D d.length S = Rest D d.length (S.drop si) (Block.copyMatch D off m (d.take di)))

/-! ### From one to the next -/
theorem start (h : S ≠ []) : At D S d 0 0 := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
  rw [decode, ite_eq_right h]; rfl

theorem At.done (h : At D S d si di) (e : S.length ≤ si) : decode D d.length S = some (d.take di) := by
  rw [h.2.2, List.drop_eq_nil_of_le e]; rfl

theorem drop_cons (h : si < S.length) : S.drop si = S.getD si 0 :: S.drop (si + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [List.getD_eq_getElem?_getD, h]

theorem At.token (h : At D S d si di) (l : si < S.length) :
    (15 ≤ (S.getD si 0).toNat / 16 → InLit D S d (si + 1) di ((S.getD si 0).toNat % 16) 15) ∧
    (¬ 15 ≤ (S.getD si 0).toNat / 16 → Lit D S d (si + 1) di ((S.getD si 0).toNat % 16) ((S.getD si 0).toNat / 16)) := by
  obtain ⟨_, h2, h3⟩ := h
  have := (S.getD si 0).isLt
  rw [drop_cons l, rest_cons, sequence_eq] at h3
  refine ⟨fun c => ⟨l, h2, by omega, by omega, by omega, ?_⟩, fun c => ⟨l, h2, by omega, by omega, ?_⟩⟩
  · rw [h3, Block.length, ite_eq_left (by omega), Option.bind_map]; rfl
  · rw [h3, Block.length, ite_eq_right (by omega)]; rfl

theorem InLit.short (h : InLit D S d si di low lit) (l : S.length ≤ si) : decode D d.length S = none := by
  rw [h.2.2.2.2.2, List.drop_eq_nil_of_le l]; rfl
theorem InLit.more (h : InLit D S d si di low lit) (l : si < S.length) (e : (S.getD si 0).toNat = 255) : InLit D S d (si + 1) di low (lit + 255) := by
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := h
  refine ⟨l, h2, h3, by omega, by omega, ?_⟩
  rw [h6, drop_cons l, lengthExt_255 e, Option.bind_map]
  congr 2; funext ⟨n, r⟩; simp only [Function.comp, Nat.add_assoc]
theorem InLit.last (h : InLit D S d si di low lit) (l : si < S.length) (e : (S.getD si 0).toNat ≠ 255) : Lit D S d (si + 1) di low (lit + (S.getD si 0).toNat) := by
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := h
  have := (S.getD si 0).isLt
  refine ⟨l, h2, h3, by omega, ?_⟩
  rw [h6, drop_cons l, lengthExt_end e]; rfl

theorem Lit.room (h : Lit D S d si di low lit) (h1 : 1 ≤ lit) (h2 : lit ≤ 16) (l : si + 16 < S.length) (c : d.length < di + 16) : decode D d.length S = none := by
  rw [h.2.2.2.2]
  exact lit_room h1 h2 (by rw [List.length_drop]; omega) h.2.2.1 (by have := h.2.1; rw [List.length_take]; omega)
theorem Lit.short (h : Lit D S d si di low lit) (c : d.length < di + lit ∨ S.length < si + lit) : decode D d.length S = none := by
  have := h.1; have := h.2.1
  rw [h.2.2.2.2, afterLit, ite_eq_left (by rw [List.length_drop, List.length_take]; omega)]; rfl
theorem Lit.zero (h : Lit D S d si di low 0) : Mid D S d si di low := by
  obtain ⟨h1, h2, h3, _, h5⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rw [h5, afterLit, ite_eq_right (by rw [List.length_take]; omega)]; simp

theorem ext_getD {a b : List Byte} (l : a.length = b.length) (h : ∀ i, i < a.length → a.getD i 0 = b.getD i 0) : a = b := by
  apply List.ext_getElem l
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this
theorem getD_take {a : List Byte} {n i : Nat} (h : i < n) : (a.take n).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]
theorem getD_drop {a : List Byte} {n i : Nat} : (a.drop n).getD i 0 = a.getD (n + i) 0 := by
  simp [List.getD_eq_getElem?_getD]
theorem take_same (z : d'.length = d.length) (l : di ≤ d.length) (h : ∀ i, i < di → d'.getD i 0 = d.getD i 0) : d'.take di = d.take di := by
  apply ext_getD (by simp [z])
  intro i hi
  rw [List.length_take] at hi
  rw [getD_take (by omega), getD_take (by omega), h i (by omega)]

/-- The literals are in `dst`. What follows them may have changed. -/
theorem Lit.copied (h : Lit D S d si di low lit) (c1 : di + lit ≤ d.length) (c2 : si + lit ≤ S.length) (z : d'.length = d.length)
    (h1 : ∀ i, i < di → d'.getD i 0 = d.getD i 0) (h2 : ∀ i, i < lit → d'.getD (di + i) 0 = S.getD (si + i) 0) : Mid D S d' (si + lit) (di + lit) low := by
  obtain ⟨_, _, h3, _, h5⟩ := h
  refine ⟨c2, by omega, h3, ?_⟩
  rw [z, h5, afterLit, ite_eq_right (by rw [List.length_drop, List.length_take]; omega), List.drop_drop]
  have e : d.take di ++ (S.drop si).take lit = d'.take (di + lit) := by
    apply ext_getD (by simp; omega)
    intro i hi
    simp only [List.length_append, List.length_take, List.length_drop] at hi
    rw [getD_app, List.length_take, Nat.min_eq_left (by omega), getD_take (n := di + lit) (by omega)]
    split
    · next q => rw [getD_take q, h1 i q]
    · next q => rw [getD_take (by omega), getD_drop, ← h2 (i - di) (by omega)]; congr 1; omega
  rw [e]

theorem Mid.done (h : Mid D S d si di low) (e : S.length ≤ si) : At D S d si di := by
  obtain ⟨h1, h2, _, h4⟩ := h
  refine ⟨h1, h2, ?_⟩
  rw [h4, List.drop_eq_nil_of_le e]; rfl
theorem Mid.short (h : Mid D S d si di low) (l : si < S.length) (e : S.length < si + 2) : decode D d.length S = none := by
  rw [h.2.2.2, drop_cons l, List.drop_eq_nil_of_le (by omega)]; rfl
theorem Mid.offset (h : Mid D S d si di low) (l : si + 2 ≤ S.length) (e : off = (S.getD si 0).toNat + 256 * (S.getD (si + 1) 0).toNat) :
    (off = 0 → decode D d.length S = none) ∧ (off ≠ 0 → low < 15 → Len D S d (si + 2) di off (low + 4)) ∧
    (off ≠ 0 → low = 15 → InLen D S d (si + 2) di off 19) := by
  obtain ⟨_, h2, h3, h4⟩ := h
  have := (S.getD si 0).isLt; have := (S.getD (si + 1) 0).isLt
  rw [drop_cons (by omega), drop_cons (by omega), afterMatch, ← e, afterOff] at h4
  refine ⟨fun z => ?_, fun z c => ⟨l, h2, by omega, by omega, by omega, by omega, ?_⟩, fun z c => ⟨l, h2, by omega, by omega, by omega, by omega, ?_⟩⟩
  · rw [h4, z]; cases Block.length low (S.drop (si + 1 + 1)) <;> simp [afterLen, Next]
  · rw [h4, Block.length, ite_eq_right (by omega)]; rfl
  · rw [h4, Block.length, ite_eq_left c, Option.bind_map]; rfl

theorem InLen.short (h : InLen D S d si di off m) (l : S.length ≤ si) : decode D d.length S = none := by
  rw [h.2.2.2.2.2.2, List.drop_eq_nil_of_le l]; rfl
theorem InLen.more (h : InLen D S d si di off m) (l : si < S.length) (e : (S.getD si 0).toNat = 255) : InLen D S d (si + 1) di off (m + 255) := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨l, h2, h3, h4, by omega, by omega, ?_⟩
  rw [h7, drop_cons l, lengthExt_255 e, Option.bind_map]
  congr 2; funext ⟨n, r⟩; simp only [Function.comp, show m - 4 + (255 + n) = m + 255 - 4 + n by omega]
theorem InLen.last (h : InLen D S d si di off m) (l : si < S.length) (e : (S.getD si 0).toNat ≠ 255) : Len D S d (si + 1) di off (m + (S.getD si 0).toNat) := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
  have := (S.getD si 0).isLt
  refine ⟨l, h2, h3, h4, by omega, by omega, ?_⟩
  rw [h7, drop_cons l, lengthExt_end e, show m + (S.getD si 0).toNat - 4 = m - 4 + (S.getD si 0).toNat by omega]; rfl

/-! ### The match -/
theorem Len.short (h : Len D S d si di off m) (c : d.length < di + m ∨ D.length + di < off) : decode D d.length S = none := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
  rw [h7, afterLen, ite_eq_left (by rw [List.length_take]; omega)]; rfl
theorem Len.fits (h : Len D S d si di off m) (c : di + m ≤ d.length) (c' : off ≤ D.length + di) :
    decode D d.length S = Rest D d.length (S.drop si) (Block.copyMatch D off m (d.take di)) := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
  rw [h7, afterLen, ite_eq_right (by rw [List.length_take]; omega), show m - 4 + 4 = m by omega]; rfl
theorem Len.rep (h : Len D S d si di off m) (c : off ≤ di) : Rep D S d si di off m :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, c, h.2.2.2.2.2.1, fun q => h.short (.inl q), fun q => h.fits q (by omega)⟩

/-- `d'` has `m` more bytes than `d`, each the one `off` before it. -/
theorem copyMatch_eq (h0 : 1 ≤ off) (h1 : off ≤ D.length + di) (z : d'.length = d.length) (c : di + m ≤ d.length) (h2 : ∀ i, i < di → d'.getD i 0 = d.getD i 0)
    (h3 : ∀ i, di ≤ i → i < di + m → d'.getD i 0 = if D.length + i - off < D.length then D.getD (D.length + i - off) 0 else d'.getD (i - off) 0) :
    d'.take (di + m) = Block.copyMatch D off m (d.take di) := by
  have tl : (d.take di).length = di := by rw [List.length_take]; omega
  apply ext_getD (by rw [cm_length, List.length_take, tl]; omega)
  intro i hi
  rw [List.length_take] at hi
  rw [getD_take (by omega)]
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases q : i < di
    · rw [cm_lt _ _ (by omega), getD_take q, h2 i q]
    · rw [cm_ge _ _ h0 (by omega) (by omega) (by omega), h3 i (by omega) (by omega)]
      split
      · rfl
      · exact ih _ (by omega) (by omega)

/-- All of a match that starts in `dst`, and does not repeat what it writes. -/
theorem Len.near (h : Len D S d si di off m) (o : off ≤ di) (l : m ≤ off) (c : di + m ≤ d.length) (z : d'.length = d.length)
    (h1 : ∀ i, i < di → d'.getD i 0 = d.getD i 0) (h2 : ∀ i, i < m → d'.getD (di + i) 0 = d.getD (di - off + i) 0) : At D S d' si (di + m) := by
  refine ⟨h.1, by omega, ?_⟩
  rw [z, h.fits c (by omega), copyMatch_eq h.2.2.1 (by omega) z c h1 fun i a b => ?_]
  rw [ite_eq_right (by omega), h1 (i - off) (by omega)]; have := h2 (i - di) (by omega)
  rw [show di + (i - di) = i by omega, show di - off + (i - di) = i - off by omega] at this; exact this

/-- The part of a match that is in the dictionary. -/
theorem Len.dict (h : Len D S d si di off m) (o : di < off) (o' : off ≤ D.length + di) (c : di + m ≤ d.length) (e : n = min m (off - di)) (z : d'.length = d.length)
    (h1 : ∀ i, i < di → d'.getD i 0 = d.getD i 0) (h2 : ∀ i, i < n → d'.getD (di + i) 0 = D.getD (D.length + di - off + i) 0) :
    (n = m → At D S d' si (di + n)) ∧ (n ≠ m → Rep D S d' si (di + n) off (m - n)) := by
  have f := h.fits c o'
  obtain ⟨g1, g2, g3, g4, g5, g6, _⟩ := h
  have q : d'.take (di + n) = Block.copyMatch D off n (d.take di) := by
    refine copyMatch_eq g3 o' z (by omega) h1 fun i a b => ?_
    rw [ite_eq_left (by omega), show i = di + (i - di) by omega, h2 _ (by omega)]; congr 1; omega
  refine ⟨fun x => ⟨g1, by omega, by rw [z, f, q, x]⟩, fun x => ⟨g1, g3, g4, by omega, by omega, fun y => by omega, fun _ => ?_⟩⟩
  rw [z, f, q, ← cm_add, show n + (m - n) = m by omega]

/-- `dst` from `di - off` on repeats its first `off` bytes, up to `n`. -/
def Reps (d : List Byte) (e off n : Nat) : Prop := ∀ i, i < n → e + i < d.length → d.getD (e + i) 0 = d.getD (e + i % off) 0
theorem Reps.start : Reps d si off off := fun i h _ => by rw [Nat.mod_eq_of_lt h]
/-- And `n` more, where `n` is a multiple of `off`. -/
theorem Reps.double {e : Nat} (h : Reps d e off n) (o : 1 ≤ off) (dv : off ∣ n) (n0 : 1 ≤ n) (z : d'.length = d.length) (c : e + n ≤ d.length)
    (h1 : ∀ i, i < e + n → d'.getD i 0 = d.getD i 0) (h2 : ∀ i, i < n → e + n + i < d.length → d'.getD (e + n + i) 0 = d.getD (e + i) 0) : Reps d' e off (n * 2) := by
  have le := Nat.le_of_dvd n0 dv
  intro i a b
  have := Nat.mod_lt i o
  rw [h1 (e + i % off) (by omega)]
  by_cases q : i < n
  · rw [h1 _ (by omega)]; exact h i q (by omega)
  · rw [show e + i = e + n + (i - n) by omega, h2 _ (by omega) (by omega), h _ (by omega) (by omega)]
    obtain ⟨k, rfl⟩ := dv
    rw [show i % off = (i - off * k) % off by rw [Nat.sub_mul_mod (by omega)]]
theorem Rep.same (h : Rep D S d si di off m) (z : d'.length = d.length) (h1 : ∀ i, i < di → i < d.length → d'.getD i 0 = d.getD i 0) (l : di ≤ d.length) : Rep D S d' si di off m := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  refine ⟨g1, g2, g3, g4, g5, by rw [z]; exact g6, ?_⟩
  rw [z, take_same z l fun i hi => h1 i hi (by omega)]; exact g7

/-- All repeats but the last, which may be short. -/
theorem Rep.reps (h : Rep D S d si di off m) (r : Reps d (di - off) off n) (l : off * (m / off) + off ≤ n) :
    Rep D S d si (di + off * (m / off)) off (m - off * (m / off)) ∧ (di + m ≤ d.length → ∀ i, i < off → d.getD (di + off * (m / off) - off + i) 0 = d.getD (di - off + i) 0) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have ml := Nat.mul_div_le m off
  generalize e : off * (m / off) = w at *
  have dv : ∀ i, (w + i) % off = i % off := fun i => by rw [← e, Nat.mul_add_mod]
  refine ⟨⟨g1, g2, g3, by omega, by omega, fun y => g6 (by omega), fun y => ?_⟩, fun y i hi => ?_⟩
  · rw [g7 (by omega), copyMatch_eq (d := d) g2 (by omega) rfl (by omega) (fun _ _ => rfl) fun i a b => ?_, ← cm_add, show w + (m - w) = m by omega]
    rw [ite_eq_right (by omega)]
    have p := r (i - (di - off)) (by omega) (by omega)
    have q := r (i - off - (di - off)) (by omega) (by omega)
    rw [show di - off + (i - (di - off)) = i by omega] at p
    rw [show di - off + (i - off - (di - off)) = i - off by omega] at q
    rw [p, q, show i - (di - off) = off + (i - off - (di - off)) by omega, Nat.add_mod_left]
  · have p := r (w + i) (by omega) (by omega)
    rw [show di + w - off + i = di - off + (w + i) by omega, p, dv, Nat.mod_eq_of_lt hi]
/-- The last repeat. -/
theorem Rep.last (h : Rep D S d si di off m) (l : m ≤ off) (c : di + m ≤ d.length) (z : d'.length = d.length)
    (h1 : ∀ i, i < di → d'.getD i 0 = d.getD i 0) (h2 : ∀ i, i < m → d'.getD (di + i) 0 = d.getD (di - off + i) 0) : At D S d' si (di + m) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  refine ⟨g1, by omega, ?_⟩
  rw [z, g7 c, copyMatch_eq g2 (by omega) z c h1 fun i a b => ?_]
  rw [ite_eq_right (by omega), h1 (i - off) (by omega)]; have := h2 (i - di) (by omega)
  rw [show di + (i - di) = i by omega, show di - off + (i - di) = i - off by omega] at this; exact this
end DecGo
