import Lz4.TCB.Upstream
import Lz4.Format
import Lz4.Go.Fast
/-! That lz4's own Lean specification of the block format agrees with the one here. -/
namespace Lz4.Upstream
open Lz4.Block (Byte lengthExt length copyMatch)
open Fmt (nib ext encSeq encLast b IsMatch)

theorem list_len (a : Array UInt8) : (list a).length = a.size := by simp [list]
theorem list_push (a : Array UInt8) (x : UInt8) : list (a.push x) = list a ++ [x.toBitVec] := by simp [list]
theorem list_get {a : Array UInt8} {i : Nat} (h : i < a.size) : (list a)[i]? = some (a[i]).toBitVec := by simp [list, h]
theorem list_inj {a c : Array UInt8} (h : list a = list c) : a = c := by
  apply Array.toList_inj.1
  exact (List.map_inj_right fun x y e => UInt8.toBitVec_inj.1 e).1 h

/-- What is left of the block at `ip`. -/
def rest (s : ByteArray) (ip : Nat) : List Byte := (list s.data).drop ip
theorem rest_len (s : ByteArray) (ip : Nat) : (rest s ip).length = s.size - ip := by simp [rest, list_len]
theorem rest_cons {s : ByteArray} {ip : Nat} (h : ip < s.size) : rest s ip = (s[ip]).toBitVec :: rest s (ip + 1) := by
  unfold rest
  rw [List.drop_eq_getElem_cons (by rw [list_len]; exact h)]
  congr 1
  simp [list]; rfl
theorem rest_drop (s : ByteArray) (ip n : Nat) : (rest s ip).drop n = rest s (ip + n) := by simp [rest]
theorem rest_nil {s : ByteArray} {ip : Nat} (h : ¬ ip < s.size) : rest s ip = [] := by
  apply List.eq_nil_of_length_eq_zero; rw [rest_len]; omega

/-- The rest of a length. -/
theorem varLen (s : ByteArray) (ip acc : Nat) :
    (lengthExt (rest s ip) = none ∧ ∃ e, readVarLen s ip acc = .error e) ∨
    ∃ n ip', lengthExt (rest s ip) = some (n, rest s ip') ∧ readVarLen s ip acc = .ok (acc + n, ip') ∧ ip < ip' ∧ ip' ≤ s.size := by
  by_cases h : ip < s.size
  · rw [rest_cons h, lengthExt]
    unfold readVarLen
    rw [dite_eq_left h]
    by_cases c : (s[ip]).toNat = 255
    · have c' : (s[ip]).toBitVec.toNat = 255 := c
      simp only [c, c', ite_true, beq_self_eq_true]
      rcases varLen s (ip + 1) (acc + 255) with ⟨a, e, r⟩ | ⟨n, ip', a, r, l1, l2⟩
      · exact .inl ⟨by rw [a]; rfl, e, r⟩
      · exact .inr ⟨255 + n, ip', by rw [a]; rfl, by rw [r, Nat.add_assoc], by omega, l2⟩
    · have c' : ¬ (s[ip]).toBitVec.toNat = 255 := c
      have d : ((s[ip]).toNat == 255) = false := by simpa using c
      simp only [c', d, ite_false]
      exact .inr ⟨_, ip + 1, rfl, rfl, by omega, by omega⟩
  · refine .inl ⟨by rw [rest_nil h]; rfl, .truncatedInput, ?_⟩
    unfold readVarLen; rw [dite_eq_right h]
termination_by s.size - ip

theorem fieldLen (s : ByteArray) (ip k base : Nat) (l : ip ≤ s.size) :
    (length k (rest s ip) = none ∧ ∃ e, decodeFieldLen s ip k base = .error e) ∨
    ∃ n ip', length k (rest s ip) = some (n, rest s ip') ∧ decodeFieldLen s ip k base = .ok (n + base, ip') ∧ ip ≤ ip' ∧ ip' ≤ s.size := by
  unfold length decodeFieldLen
  by_cases c : k = 15
  · subst c
    simp only [ite_true, beq_self_eq_true]
    rcases varLen s ip (15 + base) with ⟨a, e, r⟩ | ⟨n, ip', a, r, l1, l2⟩
    · exact .inl ⟨by rw [a]; rfl, e, r⟩
    · exact .inr ⟨15 + n, ip', by rw [a]; rfl, by rw [r]; congr 2; omega, by omega, l2⟩
  · have d : (k == 15) = false := by simpa using c
    simp only [c, d, ite_false]
    exact .inr ⟨k, ip, rfl, rfl, Nat.le_refl _, l⟩

theorem literals_go (s : ByteArray) (ip ll : Nat) (h : ip + ll ≤ s.size) (i : Nat) (a : Array UInt8) :
    list (copyLiterals.go s ip ll h i a) = list a ++ (rest s (ip + i)).take (ll - i) := by
  unfold copyLiterals.go
  by_cases c : i < ll
  · rw [dite_eq_left c]
    dsimp only
    rw [literals_go s ip ll h (i + 1), list_push, rest_cons (s := s) (ip := ip + i) (by omega), show ll - i = (ll - (i + 1)) + 1 by omega, List.take_succ_cons]
    simp [Nat.add_assoc]
  · rw [dite_eq_right c, show ll - i = 0 by omega]; simp
termination_by ll - i
theorem literals (s : ByteArray) (ip ll : Nat) (a : Array UInt8) (h : ip + ll ≤ s.size) :
    list (copyLiterals s ip ll a h) = list a ++ (rest s ip).take ll := literals_go s ip ll h 0 a

theorem match_go (d : ByteArray) (off ml : Nat) (h0 : 0 < off) (i : Nat) (a : Array UInt8) (hB : off ≤ d.size + a.size) :
    list (copyMatchBytesGo d off ml h0 i a hB) = copyMatch (list d.data) off (ml - i) (list a) := by
  unfold copyMatchBytesGo
  by_cases c : i < ml
  · rw [dite_eq_left c, show ml - i = (ml - (i + 1)) + 1 by omega, copyMatch]
    dsimp only
    rw [match_go d off ml h0 (i + 1), list_push]
    congr 3
    have e : (list d.data ++ list a).length - off = d.size + a.size - off := by rw [List.length_append, list_len, list_len]; rfl
    rw [e, List.getD_eq_getElem?_getD]
    split
    · next hd =>
      rw [List.getElem?_append_left (by rw [list_len]; exact hd), list_get hd]; rfl
    · next hd =>
      have z : (list d.data).length = d.size := list_len _
      rw [List.getElem?_append_right (by omega), z, list_get (by omega)]; rfl
  · rw [dite_eq_right c, show ml - i = 0 by omega]; rfl
termination_by ml - i
theorem matched (d : ByteArray) (off ml : Nat) (a : Array UInt8) (h0 : 0 < off) (hB : off ≤ d.size + a.size) :
    list (copyMatchBytes d off ml a h0 hB) = copyMatch (list d.data) off ml (list a) := match_go d off ml h0 0 a hB

theorem hi4 (x : Nat) : x >>> mlBits = x / 16 := Nat.shiftRight_eq_div_pow x 4
theorem lo4 (x : Nat) : x &&& mlMask = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem field_enc {s : ByteArray} {ip n : Nat} {r : List Byte} (base : Nat) (h : rest s ip = ext n ++ r) (l : ip ≤ s.size) :
    ∃ ip', decodeFieldLen s ip (nib n) base = .ok (n + base, ip') ∧ rest s ip' = r ∧ ip ≤ ip' ∧ ip' ≤ s.size := by
  rcases fieldLen s ip (nib n) base l with ⟨a, _⟩ | ⟨m, ip', a, d, l1, l2⟩
  · rw [h, Fmt.length_enc] at a; cases a
  · rw [h, Fmt.length_enc] at a; cases a; exact ⟨ip', d, rfl, l1, l2⟩
theorem field_inv {s : ByteArray} {ip k base n ip' : Nat} (h : decodeFieldLen s ip k base = .ok (n, ip')) (l : ip ≤ s.size) (hk : k ≤ 15) :
    ∃ m, n = m + base ∧ k = nib m ∧ rest s ip = ext m ++ rest s ip' ∧ ip ≤ ip' ∧ ip' ≤ s.size := by
  rcases fieldLen s ip k base l with ⟨_, e, d⟩ | ⟨m, ip2, a, d, l1, l2⟩
  · rw [h] at d; cases d
  · rw [h] at d; cases d
    obtain ⟨x, y⟩ := Fmt.length_inv hk a
    exact ⟨m, rfl, x, y, l1, l2⟩
theorem le16 {s : ByteArray} {ip : Nat} (h : ip + 2 ≤ s.size) : rest s ip = (s[ip]).toBitVec :: (s[ip + 1]).toBitVec :: rest s (ip + 2) := by
  rw [rest_cons (by omega), rest_cons (s := s) (ip := ip + 1) (by omega)]

variable {cfg : DecoderConfig} {d s : ByteArray} {mo : Option Nat} {ip ms : Nat} {a fin : Array UInt8} {hm : Bool}
/-- What it reads if it accepts: a last sequence, or one with a match and then more. -/
theorem seq_inv (z : cfg.allowZeroOffset = false) (h : decodeSequences cfg d mo s ip a hm ms = .ok fin) :
    (withinLimit fin.size mo = true ∧ ∃ lits low, low < 16 ∧ rest s ip = encLast lits low ∧ list fin = list a ++ lits) ∨
    ∃ lits off m ip' a', 4 ≤ m.length ∧ 1 ≤ off ∧ off ≤ 65535 ∧ off ≤ (list d.data).length + (list a ++ lits).length ∧
      IsMatch (list d.data) (list a ++ lits) m off ∧ rest s ip = encSeq lits off m.length ++ rest s ip' ∧ list a' = list a ++ lits ++ m ∧
      ip < ip' ∧ ip' ≤ s.size ∧ decodeSequences cfg d mo s ip' a' true (a.size + lits.length) = .ok fin := by
  unfold decodeSequences at h
  split at h
  case isFalse => cases h
  next T =>
  have tl := (s[ip]).toNat_lt
  dsimp only at h
  split at h
  · cases h
  next ll ip2 hLL =>
  obtain ⟨L, e1, k1, r1, l1, l2⟩ := field_inv hLL (by omega) (by rw [hi4]; omega)
  rw [Nat.add_zero] at e1; subst e1
  rw [hi4] at k1
  split at h
  case isFalse => cases h
  next hI =>
  split at h
  case isFalse => cases h
  next hW =>
  have tk : ((rest s ip2).take ll).length = ll := by rw [List.length_take, rest_len]; omega
  have sz : (copyLiterals s ip2 ll a hI).size = a.size + ll := by
    rw [← list_len, literals, List.length_append, tk, list_len]
  have spl : rest s ip2 = (rest s ip2).take ll ++ rest s (ip2 + ll) := by rw [← rest_drop, List.take_append_drop]
  split at h
  · next hE =>
    have hE : ip2 + ll = s.size := by simpa using hE
    split at h
    · cases h
    · cases h
      refine .inl ⟨by rw [sz]; exact hW, (rest s ip2).take ll, (s[ip]).toNat % 16, by omega, ?_, literals ..⟩
      rw [rest_cons T, r1]
      rw [rest_nil (s := s) (ip := ip2 + ll) (by omega), List.append_nil] at spl
      unfold encLast
      rw [tk, ← k1, show (s[ip]).toNat / 16 * 16 + (s[ip]).toNat % 16 = (s[ip]).toBitVec.toNat from by show _ = (s[ip]).toNat; omega, Fmt.b_of, ← spl]
  · split at h
    case isFalse => cases h
    next hO =>
    split at h
    · cases h
    next ml ip5 hML =>
    obtain ⟨M, e2, k2, r2, l3, l4⟩ := field_inv hML (by omega) (by rw [lo4]; omega)
    rw [lo4] at k2
    have e2 : ml = M + 4 := e2
    split at h
    · cases h
    next a2 hX =>
    unfold execMatch at hX
    split at hX
    case isFalse => cases hX
    next hW2 =>
    have lt1 := (s[ip2 + ll]).toNat_lt; have lt2 := (s[ip2 + ll + 1]).toNat_lt
    have off : readLE16 s (ip2 + ll) hO = (s[ip2 + ll]).toNat + (s[ip2 + ll + 1]).toNat * 256 := rfl
    split at hX
    · rw [z] at hX; cases hX
    next h0 =>
    split at hX
    case isFalse => cases hX
    next hB =>
    cases hX
    have hB0 := hB
    rw [sz] at hB
    have h2 : readLE16 s (ip2 + ll) hO ≤ (list d.data).length + (list a ++ (rest s ip2).take ll).length := by
      rw [List.length_append, tk, list_len, list_len]; exact hB
    obtain ⟨m, m1, m2, m3⟩ := Fmt.copyMatch_inv (dict := list d.data) (off := readLE16 s (ip2 + ll) hO) (by omega) ml _ h2
    refine .inr ⟨(rest s ip2).take ll, _, m, ip5, copyMatchBytes d (readLE16 s (ip2 + ll) hO) ml (copyLiterals s ip2 ll a hI) (by omega) hB0, by omega, by omega, by omega, h2, m3, ?_, ?_, by omega, l4, ?_⟩
    · have L : rest s ip = (s[ip]).toBitVec :: (ext ll ++ ((rest s ip2).take ll ++ (s[ip2 + ll]).toBitVec :: (s[ip2 + ll + 1]).toBitVec :: (ext M ++ rest s ip5))) := by
        rw [← r2, ← le16 hO, ← spl, ← r1, ← rest_cons T]
      rw [L]
      unfold encSeq
      rw [tk, m1, e2, Nat.add_sub_cancel, ← k1, ← k2, show (s[ip]).toNat / 16 * 16 + (s[ip]).toNat % 16 = (s[ip]).toBitVec.toNat from by show _ = (s[ip]).toNat; omega, Fmt.b_of,
        show readLE16 s (ip2 + ll) hO % 256 = (s[ip2 + ll]).toBitVec.toNat from by show _ = (s[ip2 + ll]).toNat; omega,
        show readLE16 s (ip2 + ll) hO / 256 = (s[ip2 + ll + 1]).toBitVec.toNat from by show _ = (s[ip2 + ll + 1]).toNat; omega, Fmt.b_of, Fmt.b_of]
      simp only [List.cons_append, List.append_assoc]
    · rw [matched, literals, m2]
    · rw [tk, ← sz]; exact h

/-- So it is a block, whatever its rules for the end. -/
theorem seqs_inv {ip ms : Nat} {a : Array UInt8} {hm : Bool} (z : cfg.allowZeroOffset = false) (h : decodeSequences cfg d mo s ip a hm ms = .ok fin) :
    withinLimit fin.size mo = true ∧ ∃ enc pre lits low, low < 16 ∧ Fmt.Seqs (list d.data) (list a) enc pre ∧ rest s ip = enc ++ encLast lits low ∧ list fin = pre ++ lits := by
  rcases seq_inv z h with ⟨w, lits, low, l, r, f⟩ | ⟨lits, off, m, ip', a', h4, h1, h6, h2, hm, r, f, l, l', h⟩
  · exact ⟨w, [], _, lits, low, l, .nil _, r, f⟩
  · obtain ⟨w, enc, pre, l2, low, hl, q, r', f'⟩ := seqs_inv z h
    rw [f] at q
    exact ⟨w, _, pre, l2, low, hl, .cons h4 h1 h6 h2 hm q, by rw [r, r', List.append_assoc], f'⟩
termination_by s.size - ip

/-! ### The other way: what it does with sequences -/
theorem within_le {x y : Nat} (h : withinLimit y mo = true) (l : x ≤ y) : withinLimit x mo = true := by
  cases mo with
  | none => rfl
  | some c => have : y ≤ c := of_decide_eq_true h; exact decide_eq_true (Nat.le_trans l this)
theorem token {n low : Nat} {t : List Byte} (hl : low < 16) (h : rest s ip = b (nib n * 16 + low) :: t) :
    ∃ T : ip < s.size, (s[ip]).toNat / 16 = nib n ∧ (s[ip]).toNat % 16 = low ∧ rest s (ip + 1) = t := by
  have T : ip < s.size := by have := congrArg List.length h; rw [rest_len, List.length_cons] at this; omega
  rw [rest_cons T] at h
  obtain ⟨e, r⟩ := List.cons.inj h
  have e : (s[ip]).toNat = (b (nib n * 16 + low)).toNat := congrArg BitVec.toNat e
  exact ⟨T, by rw [e]; exact Fmt.tok_hi hl, by rw [e]; exact Fmt.tok_lo hl, r⟩
theorem seq_last {lits : List Byte} {low : Nat} (hl : low < 16) (h : rest s ip = encLast lits low) (w : withinLimit (a.size + lits.length) mo = true)
    (e : checkEndOfBlock cfg hm ms lits.length (a.size + lits.length) = .ok ()) :
    ∃ fin, list fin = list a ++ lits ∧ decodeSequences cfg d mo s ip a hm ms = .ok fin := by
  obtain ⟨T, k1, _, r1⟩ := token hl h
  obtain ⟨ip2, hL, r2, l1, l2⟩ := field_enc 0 r1 (by omega)
  simp only [Nat.add_zero] at hL
  have hI : ip2 + lits.length = s.size := by have := congrArg List.length r2; rw [rest_len] at this; omega
  have hI' : ip2 + lits.length ≤ s.size := Nat.le_of_eq hI
  have la : list (copyLiterals s ip2 lits.length a hI') = list a ++ lits := by rw [literals, r2, List.take_length]
  have sz : (copyLiterals s ip2 lits.length a hI').size = a.size + lits.length := by rw [← list_len, la, List.length_append, list_len]
  refine ⟨_, la, ?_⟩
  unfold decodeSequences
  rw [dite_eq_left T]
  dsimp only
  split
  · next he => rw [hi4, k1, hL] at he; cases he
  next he =>
  rw [hi4, k1, hL] at he; cases he
  rw [dite_eq_left hI', ite_eq_left w, ite_eq_left (by simpa using hI), sz, e]
theorem seq_next {lits m q : List Byte} {off : Nat} (h4 : 4 ≤ m.length) (h1 : 1 ≤ off) (h6 : off ≤ 65535)
    (h2 : off ≤ (list d.data).length + (list a ++ lits).length) (hM : IsMatch (list d.data) (list a ++ lits) m off)
    (h : rest s ip = encSeq lits off m.length ++ q) (w : withinLimit (a.size + lits.length + m.length) mo = true) :
    ∃ ip' a', rest s ip' = q ∧ list a' = list a ++ lits ++ m ∧
      ∀ R, decodeSequences cfg d mo s ip' a' true (a.size + lits.length) = R → decodeSequences cfg d mo s ip a hm ms = R := by
  have nl := Fmt.nib_le (m.length - 4)
  obtain ⟨T, k1, k2, r1⟩ := token (n := lits.length) (low := nib (m.length - 4))
    (t := ext lits.length ++ (lits ++ (b (off % 256) :: b (off / 256) :: (ext (m.length - 4) ++ q)))) (by omega) (by rw [h]; simp [encSeq])
  obtain ⟨ip2, hL, r2, l1, l2⟩ := field_enc 0 r1 (by omega)
  simp only [Nat.add_zero] at hL
  have z2 := congrArg List.length r2
  simp only [rest_len, List.length_append, List.length_cons] at z2
  have hI : ip2 + lits.length ≤ s.size := by omega
  have hO : ip2 + lits.length + 2 ≤ s.size := by omega
  have r3 := rest_drop s ip2 lits.length
  rw [r2, List.drop_left, le16 hO] at r3
  simp only [List.cons.injEq] at r3
  obtain ⟨b1, b2, r3⟩ := r3
  obtain ⟨ip5, hL2, r4, l3, l4⟩ := field_enc 4 r3.symm hO
  rw [show m.length - 4 + 4 = m.length by omega] at hL2
  have o : readLE16 s (ip2 + lits.length) hO = off := by
    have b1 : (b (off % 256)).toNat = (s[ip2 + lits.length]).toNat := congrArg BitVec.toNat b1
    have b2 : (b (off / 256)).toNat = (s[ip2 + lits.length + 1]).toNat := congrArg BitVec.toNat b2
    rw [Fmt.b_toNat (by omega)] at b1 b2
    show (s[ip2 + lits.length]).toNat + (s[ip2 + lits.length + 1]).toNat * 256 = off
    omega
  have la : list (copyLiterals s ip2 lits.length a hI) = list a ++ lits := by rw [literals, r2, List.take_left]
  have sz : (copyLiterals s ip2 lits.length a hI).size = a.size + lits.length := by rw [← list_len, la, List.length_append, list_len]
  have hB : off ≤ d.size + (copyLiterals s ip2 lits.length a hI).size := by
    rw [sz]; rw [List.length_append, list_len, list_len] at h2; exact h2
  refine ⟨ip5, copyMatchBytes d off m.length (copyLiterals s ip2 lits.length a hI) h1 hB, r4, ?_, ?_⟩
  · rw [matched, la, Fmt.copyMatch_enc h1 m _ h2 hM]
  intro R hR
  have X : execMatch cfg d mo off m.length (copyLiterals s ip2 lits.length a hI) = .ok (copyMatchBytes d off m.length (copyLiterals s ip2 lits.length a hI) h1 hB) := by
    unfold execMatch
    rw [ite_eq_left (by rw [sz]; exact w), dite_eq_right (by omega), dite_eq_left hB]
  unfold decodeSequences
  rw [dite_eq_left T]
  dsimp only
  split
  · next he => rw [hi4, k1, hL] at he; cases he
  next he =>
  rw [hi4, k1, hL] at he; cases he
  rw [dite_eq_left hI, ite_eq_left (within_le w (by omega)), ite_eq_right (by simp; omega), dite_eq_left hO]
  split
  · next he => rw [lo4, k2] at he; rw [show minMatch = 4 from rfl, hL2] at he; cases he
  next he =>
  rw [lo4, k2, show minMatch = 4 from rfl, hL2] at he; cases he
  rw [o, X, sz]
  exact hR

/-- With no rules for the end, it reads every run of sequences. -/
theorem seqs_run (z : cfg.requireEndConditions = false) {out enc pre : List Byte} (q : Fmt.Seqs (list d.data) out enc pre) :
    ∀ {ip ms : Nat} {a : Array UInt8} {hm : Bool} {lits : List Byte} {low : Nat}, list a = out → low < 16 → rest s ip = enc ++ encLast lits low →
      withinLimit (pre ++ lits).length mo = true → ∃ fin, list fin = pre ++ lits ∧ decodeSequences cfg d mo s ip a hm ms = .ok fin := by
  induction q with
  | nil out =>
    intro ip ms a hm lits low e l r w
    subst e
    exact seq_last l r (by rw [List.length_append, list_len] at w; exact w) (by unfold checkEndOfBlock; rw [z]; rfl)
  | @cons out lits m rest' fin off h4 h1 h6 h2 hM q ih =>
    intro ip ms a hm l2 low e l r w
    subst e
    have g := q.mono
    simp only [List.length_append, list_len] at g w
    obtain ⟨ip', a', r', e', k⟩ := seq_next (mo := mo) (cfg := cfg) (hm := hm) (ms := ms) h4 h1 h6 h2 hM (by rw [r, List.append_assoc]) (within_le w (by omega))
    obtain ⟨f, ef, hf⟩ := ih (hm := true) (ms := a.size + lits.length) e' l r' (by rw [List.length_append]; exact w)
    exact ⟨f, ef, k _ hf⟩

/-- Its decoder without the rules for the end accepts what `Fmt.Block` does, and gives the same output. -/
theorem anyEnd_iff (dict block : ByteArray) (cap : Nat) (out : Array UInt8) :
    decodeBlock anyEnd dict (some cap) block = .ok out ↔ out.size ≤ cap ∧ Fmt.Block (list dict.data) (list block.data) (list out) := by
  constructor
  · intro h
    unfold decodeBlock at h
    split at h
    · cases h
    · obtain ⟨w, enc, pre, lits, low, hl, q, r, f⟩ := seqs_inv rfl h
      exact ⟨of_decide_eq_true w, enc, pre, lits, low, hl, q, r, f⟩
  · rintro ⟨w, enc, pre, lits, low, hl, q, r, f⟩
    unfold decodeBlock
    have n : ¬ (block.size == 0) = true := by
      intro c
      have c : block.size = 0 := by simpa using c
      have := congrArg List.length r
      have e : (list block.data).length = block.size := list_len _
      rw [e, c, List.length_append] at this; simp [encLast] at this
    rw [ite_eq_right n]
    obtain ⟨fin, ef, h⟩ := seqs_run (s := block) (ip := 0) (ms := 0) (a := #[]) (hm := false) (mo := some cap) (cfg := anyEnd) rfl q rfl hl r
      (by rw [← f, list_len]; exact decide_eq_true w)
    rw [h, list_inj (ef.trans f.symm)]

/-- `UncompressBlock`'s decoder accepts all that the strict one does. -/
theorem strict_decode (dict block : ByteArray) (cap : Nat) (out : Array UInt8) (h : decodeBlock strictestConfig dict (some cap) block = .ok out) :
    Block.decode (list dict.data) cap (list block.data) = some (list out) := by
  unfold decodeBlock at h
  split at h
  · cases h
  · obtain ⟨w, enc, pre, lits, low, hl, q, r, f⟩ := seqs_inv rfl h
    exact Fmt.valid_accepted ⟨enc, pre, lits, low, hl, q, r, f⟩ (by rw [list_len]; exact of_decide_eq_true w)

open Enc (piece piece_length piece_all)
/-- Sequences that a compressor may write, and where it is after them. -/
theorem enc_run {w enc q : List Byte} {k p : Nat} (h : Enc.Seqs w k enc p) (hk : k ≤ w.length) (hd : list d.data = w.take k)
    (lim : withinLimit (w.length - k) mo = true) (hs : rest s 0 = enc ++ q) :
    ∃ ip a hm ms, rest s ip = q ∧ list a = (w.take p).drop k ∧ (hm = true → ms + 12 ≤ w.length - k ∧ p + 5 ≤ w.length) ∧
      ∀ R, decodeSequences cfg d mo s ip a hm ms = R → decodeSequences cfg d mo s 0 #[] false 0 = R := by
  induction h generalizing q with
  | nil => exact ⟨0, #[], false, 0, hs, by simp [list], nofun, fun _ h => h⟩
  | @snoc enc a s' m off h0 h1 h2 h3 h4 h5 h6 h7 h8 ih =>
    obtain ⟨ip, o, hm, ms, r, eo, _, c⟩ := ih (q := encSeq (piece w a (s' - a)) off m ++ q) (by rw [hs, List.append_assoc])
    have g := h0.ge
    have l0 : (w.take k).length = k := by rw [List.length_take]; omega
    have grow {x n : Nat} (hx : k ≤ x) (hn : x + n ≤ w.length) : (w.take x).drop k ++ piece w x n = (w.take (x + n)).drop k := by
      rw [← piece_all, List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    have l1 : (w.take a).drop k ++ piece w a (s' - a) = (w.take s').drop k := by rw [grow g (by omega)]; congr 2; omega
    have l2 : (piece w s' m).length = m := piece_length (by omega)
    have l3 : ((w.take s').drop k).length = s' - k := by rw [List.length_drop, List.length_take]; omega
    have l4 : (piece w a (s' - a)).length = s' - a := piece_length (by omega)
    have l5 : o.size = a - k := by rw [← list_len, eo, List.length_drop, List.length_take]; omega
    have all {x : Nat} (hx : k ≤ x) : w.take k ++ (w.take x).drop k = w.take x := by
      rw [show w.take k = (w.take x).take k by rw [List.take_take, Nat.min_eq_left hx], List.take_append_drop]
    obtain ⟨ip', o', r', e', c'⟩ := seq_next (cfg := cfg) (d := d) (mo := mo) (hm := hm) (ms := ms) (lits := piece w a (s' - a)) (m := piece w s' m) (off := off) (by omega) h3 h4
      (by rw [eo, l1, hd, l0, l3]; omega) (by
        intro i hi
        rw [l2] at hi
        rw [eo, l1, hd, List.append_assoc, grow (by omega) (by omega), all (by omega), l0, l3, show k + (s' - k) + i = s' + i by omega]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
        have := h6 i hi
        simp only [List.getD_eq_getElem?_getD] at this
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this ⊢
        simpa using this) (by rw [l2]; exact r) (within_le lim (by omega))
    rw [eo, l1, grow (by omega) (by omega)] at e'
    rw [l4, l5] at c'
    exact ⟨ip', o', true, _, r', e', fun _ => ⟨by omega, by omega⟩, fun R h => c R (c' R h)⟩

/-- **The strict decoder reads what a compressor writes**, and gives back the input. -/
theorem valid_strict (dict src block : ByteArray) (cap : Nat) (l : src.size ≤ cap) (h : Enc.Valid (list dict.data) (list src.data) (list block.data)) :
    decodeBlock strictestConfig dict (some cap) block = .ok src.data := by
  obtain ⟨enc, p, h, e⟩ := h
  have ls : (list src.data).length = src.size := list_len _
  have hk : (list dict.data).length ≤ (list dict.data ++ list src.data).length := by simp
  have lp := h.le hk
  have gp := h.ge
  unfold decodeBlock
  have n : ¬ (block.size == 0) = true := by
    intro c
    have c : block.size = 0 := by simpa using c
    have := congrArg List.length e
    have e : (list block.data).length = block.size := list_len _
    rw [e, c, List.length_append] at this; simp [encLast] at this
  rw [ite_eq_right n]
  obtain ⟨ip, o, hm, ms, r, eo, en, c⟩ := enc_run (cfg := strictestConfig) (d := dict) (s := block) (mo := some cap) h hk (by simp)
    (by rw [List.length_append, Nat.add_sub_cancel_left, ls]; exact decide_eq_true l) e
  have lo : o.size = p - (list dict.data).length := by rw [← list_len, eo, List.length_drop, List.length_take]; omega
  have ld : ((list dict.data ++ list src.data).drop p).length = (list dict.data ++ list src.data).length - p := List.length_drop ..
  rw [List.length_append] at en ld lp
  obtain ⟨fin, ef, hf⟩ := seq_last (cfg := strictestConfig) (d := dict) (mo := some cap) (hm := hm) (ms := ms) (a := o) (by omega) r
    (by rw [ld, lo]; exact decide_eq_true (by omega)) (by
      unfold checkEndOfBlock
      cases hm with
      | false => rfl
      | true =>
        obtain ⟨e1, e2⟩ := en rfl
        have n1 : ¬ (list dict.data).length + (list src.data).length - p < lastLiterals := by show ¬ _ < 5; omega
        have n2 : ¬ p - (list dict.data).length + ((list dict.data).length + (list src.data).length - p) - ms < mfLimit := by show ¬ _ < 12; omega
        rw [ld, lo, ite_eq_left (by rfl), ite_eq_right n1, ite_eq_right n2])
  rw [c _ hf]
  congr 1
  apply list_inj
  rw [ef, eo, ← List.drop_append_of_le_length (by rw [List.length_take, List.length_append]; omega), List.take_append_drop, List.drop_left]
end Lz4.Upstream
