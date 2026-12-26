import Lz4.TCB.Cpu
import Lz4.Fast.Facts
/-! The one small machine that lz4's assembly is proved on, for both architectures. A means of proof only: the `Link.lean` of each
architecture proves that its instructions do these steps on Verified Garbage's model.

Each number has a name, by amd64's registers and then by what it holds. An architecture says where it keeps each one, in a register or
in its frame. Memory is bytes by address. The tables and the list of matches are apart from it: only the steps that name them reach
them. Flags that nothing reads, or that the architectures leave different, are undefined. -/
namespace Lz4
section
variable {S I C L : Type} {M : Cpu S I C} {code : L → List (Line I C L)}

theorem Runs.mono {P P' : S → Prop} (hp : ∀ t, P t → P' t) {c s} (h : Runs M code P c s) : Runs M code P' c s := by
  induction h with
  | ret h => exact .ret (hp _ h)
  | i o _ ih => exact .i o ih
  | jmp _ ih => exact .jmp ih
  | taken o _ ih => exact .taken o ih
  | not o _ ih => exact .not o ih
  | call o _ ih => exact .call o ih

/-- The instructions `js` in a row. -/
def Cpu.execs (M : Cpu S I C) : List I → S → Option S | [], s => some s | j :: js, s => (M.exec j s).bind (M.execs js)
theorem Cpu.execs_with (M : Cpu S I C) {ok : S → Prop} {called : S → S → Prop} : ∀ js s, Cpu.execs { M with callOk := ok, called := called } js s = M.execs js s
  | [], _ => rfl
  | _ :: js, _ => by simp only [Cpu.execs]; congr 1; funext s; exact M.execs_with js s
theorem Runs.is {Q : S → Prop} {c} : ∀ {js : List I} {s s'}, M.execs js s = some s' → Runs M code Q c s' → Runs M code Q (js.map .i ++ c) s
  | [], _, _, h, r => by cases h; exact r
  | _ :: _, _, _, h, r => by
    simp only [Cpu.execs, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, h2⟩ := h
    exact .i h1 (Runs.is h2 r)
end

open Lz4.Fast (low xor64 bit upd slt)

inductive N
  | ax | bx | cx | dx | si | di | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r4 | one
  | ptr | end_ | sn | anc | off | mb | ll | stop | pos | mx | best | back
  /-- The arguments of `memmove`, what is kept in the frame while it runs, and what the copy of a match has left for its end. -/
  | mto | mfrom | mlen | k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7 | tail
  deriving DecidableEq
inductive V | x0 | x1 | x2 | x3
  deriving DecidableEq
/-- A number or an immediate. -/
inductive Opd | r (r : N) | i (n : Nat)
/-- `disp(base)(idx*1)` -/
structure Ea where
  b : N
  x : Option N
  d : Int
inductive CC | e | ne | b | ae | a | be | l | ge | g | le
inductive Out | o0 | o1 | o2
  deriving DecidableEq
/-- A table: `t` or `u`. -/
inductive Tb | t | u
  deriving DecidableEq

/-- The steps. `A` names the function's arguments. The `w` steps are of 32 bits, and clear the upper half. -/
inductive Op (A : Type)
  | mov (d : N) (s : Opd) | lea (d : N) (a : Ea)
  /-- `d` becomes 0, or one less, which sets only ZF. -/
  | zero (d : N) | dec (d : N) | inc (d : N)
  /-- `subs` and `ands` set the flags; the others leave them undefined. -/
  | add (d a : N) (s : Opd) | sub (d a : N) (s : Opd) | subs (d a : N) (s : Opd)
  | and (d a : N) (n : Nat) | ands (d a : N) (n : Nat) | or (d a : N) (s : Opd)
  | mul (d a b : N) | shl (d a : N) (n : Nat) | shr (d a : N) (n : Nat)
  | mulw (d a b : N) | shrw (d a : N) (n : Nat) | rolw (d a : N) (n : Nat) | uxtw (d a : N) | uxth (d a : N)
  /-- The lowest bit set, and how many are clear above the highest. -/
  | ctz (d : N) | clz (d : N)
  | cmp (a : N) (s : Opd) | cmpw (a b : N) | cmpm (a : N) (m : Ea) | test (a : N) | tst (a : N) (s : Opd)
  /-- ZF is set if the CPU does not have `f`. -/
  | feat (f : Feat)
  /-- `d` becomes `a` if the condition holds, else `b`. -/
  | csel (c : CC) (d a b : N)
  /-- `w` bytes, little-endian, zero-extended. -/
  | ld (w : Nat) (d : N) (a : Ea) | st (w : Nat) (a : Ea) (s : Opd) | xorm (d : N) (a : Ea)
  | ldx (d : V) (a : Ea) | stx (a : Ea) (s : V)
  /-- Two of them, the second 16 bytes on. -/
  | ldx2 (d e : V) (a : Ea) | stx2 (a : Ea) (s t : V)
  /-- 8 bytes, twice in each vector. -/
  | splat (s : N)
  /-- 64 bytes from `s` to `d`, by way of two registers of 32, whose lower halves are `x0` and `x1`. -/
  | copy64 (d s : N) | vzeroupper | prefetchw
  /-- Entry `h` of a table whose address is in `b`. -/
  | tget (k : Tb) (d b h : N) | tput (k : Tb) (b h s : N)
  /-- `w` is a word of a bitmap: `d` becomes `z` unless bit `h % 32` is set. `mark` sets that bit. `t` is a scratch register. -/
  | seen (d z w h : N) (t : Option N) | mark (w h : N) (t : Option N)
  /-- A 32-bit store in the list of matches, at `n(b)`. -/
  | qput (b : N) (n : Nat) (s : N)
  | arg (d : N) (a : A) | res (r : Out) (s : N)

/-- What does not change: where loads and stores may be, the arguments, and of each table the address, the number of entries and
their size. The list of matches is `nq` bytes at `q`. -/
structure Env (A : Type) where
  rd : Nat → Nat → Prop
  wr : Nat → Nat → Prop
  arg : A → Nat
  base : Tb → Nat
  len : Tb → Nat
  size : Tb → Nat
  q : Nat
  nq : Nat
  feat : Feat → Bool := fun _ => false
  /-- Whether the function calls `runtime·memmove`. -/
  moves : Bool := false

structure St where
  (ax bx cx dx si di r8 r9 r10 r11 r12 r13 r14 r4 one : Nat)
  (ptr end_ sn anc off mb ll stop pos mx best back : Nat)
  (mto mfrom mlen k0 k1 k2 k3 k4 k5 k6 k7 tail : Nat)
  (x0 x1 x2 x3 : Nat → Byte)
  (o0 o1 o2 : Nat)
  /-- ZF, CF (on arm64 the opposite of C), and whether SF and OF (N and V) differ. A branch on `none` has no step. -/
  (zf cf lt : Option Bool)
  m : Nat → Byte
  (t u q : Nat → Nat)

/-! 32-bit arithmetic, and `a < b` as signed 64-bit numbers. Each is opaque, so that Lean does not try to compute it, and comes with
what it equals. -/
opaque mulw' : { f : Nat → Nat → Nat // ∀ a b, f a b = a % 4294967296 * (b % 4294967296) % 4294967296 } := ⟨_, fun _ _ => rfl⟩
opaque shrw' : { f : Nat → Nat → Nat // ∀ x n, f x n = x % 4294967296 / 2 ^ n } := ⟨_, fun _ _ => rfl⟩
opaque rolw' : { f : Nat → Nat → Nat // ∀ x n, f x n = (x % 4294967296 * 2 ^ n + x % 4294967296 / 2 ^ (32 - n)) % 4294967296 } := ⟨_, fun _ _ => rfl⟩
opaque lo32' : { f : Nat → Nat // ∀ x, f x = x % 4294967296 } := ⟨_, fun _ => rfl⟩
opaque less' : { f : Nat → Nat → Bool // ∀ a b, f a b = slt a b } := ⟨_, fun _ _ => rfl⟩
def mul32 (a b : Nat) : Nat := mulw'.1 a b
def shr32 (x n : Nat) : Nat := shrw'.1 x n
def rol32 (x n : Nat) : Nat := rolw'.1 x n
def lo32 (x : Nat) : Nat := lo32'.1 x
def less (a b : Nat) : Bool := less'.1 a b
/-- How many of 64 bits are clear above the highest one set. -/
@[irreducible] def high (x : Nat) : Nat := (BitVec.ofNat 64 x).clz.toNat
/-- `x`, or `z` if bit `h % 32` of `w` is clear. -/
@[irreducible] def ent (w h x z : Nat) : Nat := if w.testBit (h % 32) = true then x else z
@[reducible] def subv (a b : Nat) : Nat := (((a : Int) - b) % W64).toNat

theorem less_lt {a b : Nat} (ha : a < 9223372036854775808) (hb : b < 9223372036854775808) : less a b = decide (a < b) := by
  unfold less; rw [less'.2]; unfold slt; rw [decide_eq_decide]; omega
/-- `b - k` may be negative. -/
theorem less_sub {a b k : Nat} (ha : a < 9223372036854775808) (hb : b < 9223372036854775808) (hk : k < 9223372036854775808) :
    less a (((b : Int) - (k : Int)) % W64).toNat = decide (a + k < b) := by
  unfold less; rw [less'.2]; unfold slt; rw [decide_eq_decide]; omega

theorem lo32_eq (x : Nat) : lo32 x = x % 4294967296 := lo32'.2 x
theorem rol_eq {w : BitVec 32} {n : Nat} (h1 : 2 ≤ n) (h2 : n ≤ 31) : (w.rotateLeft n).toNat = rol32 w.toNat n := by
  have hx : w.toNat < 2 ^ 32 := w.isLt
  rw [show rol32 w.toNat n = _ from rolw'.2 _ _, Nat.mod_eq_of_lt (show w.toNat < 4294967296 from hx), BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt (show n < 32 by omega),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  generalize w.toNat = x at *
  have hq : x / 2 ^ (32 - n) < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, show n + (32 - n) = 32 by omega]; exact hx
  -- The high part is a multiple of 2^n below 2^32, and the low part is below 2^n.
  have hm : x * 2 ^ n % 2 ^ 32 = 2 ^ n * (x % 2 ^ (32 - n)) := by
    rw [Nat.mul_comm, show 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) by rw [← Nat.pow_add, show n + (32 - n) = 32 by omega], Nat.mul_mod_mul_left]
  have hl : 2 ^ n * (x % 2 ^ (32 - n)) + x / 2 ^ (32 - n) < 2 ^ 32 := by
    have a : x % 2 ^ (32 - n) + 1 ≤ 2 ^ (32 - n) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have b := Nat.mul_le_mul_left (2 ^ n) a
    rw [← Nat.pow_add, show n + (32 - n) = 32 by omega, Nat.mul_add] at b; omega
  rw [hm, ← Nat.two_pow_add_eq_or_of_lt hq, show 4294967296 = 2 ^ 32 from rfl, Nat.add_mod, hm,
    Nat.mod_eq_of_lt (show x / 2 ^ (32 - n) < 2 ^ 32 from Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx), Nat.mod_eq_of_lt hl]

/-- The number of zeros below the lowest bit set is where that bit is. -/
theorem ctz_low {x : BitVec 64} (h : x.toNat ≠ 0) : x.ctz.toNat = low x.toNat := by
  have hz : x ≠ 0#64 := fun q => h (by rw [q]; rfl)
  have ⟨_, (e : x.getLsbD (low x.toNat) = true), b⟩ := Lz4.Fast.low_spec h x.isLt
  have f : x.toNat.testBit x.ctz.toNat = true := BitVec.getLsbD_true_ctz_of_ne_zero hz
  rcases Nat.lt_trichotomy x.ctz.toNat (low x.toNat) with l | l | l
  · have := b _ l; simp [f] at this
  · exact l
  · have := BitVec.getLsbD_false_of_lt_ctz l; simp [e] at this

theorem clz_high (x : BitVec 64) : x.clz.toNat = high x.toNat := by unfold high; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

namespace St
@[reducible] def get (s : St) : N → Nat
  | .ax => s.ax | .bx => s.bx | .cx => s.cx | .dx => s.dx | .si => s.si | .di => s.di | .r8 => s.r8 | .r9 => s.r9 | .r10 => s.r10
  | .r11 => s.r11 | .r12 => s.r12 | .r13 => s.r13 | .r14 => s.r14 | .r4 => s.r4 | .one => s.one | .ptr => s.ptr | .end_ => s.end_
  | .sn => s.sn | .anc => s.anc | .off => s.off | .mb => s.mb | .ll => s.ll | .stop => s.stop | .pos => s.pos
  | .mx => s.mx | .best => s.best | .back => s.back
  | .mto => s.mto | .mfrom => s.mfrom | .mlen => s.mlen | .k0 => s.k0 | .k1 => s.k1 | .k2 => s.k2 | .k3 => s.k3 | .k4 => s.k4 | .k5 => s.k5 | .k6 => s.k6 | .k7 => s.k7 | .tail => s.tail
@[reducible] def set (s : St) (r : N) (v : Nat) : St := match r with
  | .ax => { s with ax := v } | .bx => { s with bx := v } | .cx => { s with cx := v } | .dx => { s with dx := v }
  | .si => { s with si := v } | .di => { s with di := v } | .r8 => { s with r8 := v } | .r9 => { s with r9 := v }
  | .r10 => { s with r10 := v } | .r11 => { s with r11 := v } | .r12 => { s with r12 := v } | .r13 => { s with r13 := v }
  | .r14 => { s with r14 := v } | .r4 => { s with r4 := v } | .one => { s with one := v } | .ptr => { s with ptr := v }
  | .end_ => { s with end_ := v } | .sn => { s with sn := v } | .anc => { s with anc := v } | .off => { s with off := v }
  | .mb => { s with mb := v } | .ll => { s with ll := v } | .stop => { s with stop := v }
  | .pos => { s with pos := v } | .mx => { s with mx := v } | .best => { s with best := v } | .back => { s with back := v }
  | .mto => { s with mto := v } | .mfrom => { s with mfrom := v } | .mlen => { s with mlen := v } | .k0 => { s with k0 := v }
  | .k1 => { s with k1 := v } | .k2 => { s with k2 := v } | .k3 => { s with k3 := v } | .k4 => { s with k4 := v }
  | .k5 => { s with k5 := v } | .k6 => { s with k6 := v } | .k7 => { s with k7 := v } | .tail => { s with tail := v }
@[reducible] def set? (s : St) (r : Option N) (v : Nat) : St := match r with | some r => s.set r v | none => s
@[reducible] def getx (s : St) : V → Nat → Byte | .x0 => s.x0 | .x1 => s.x1 | .x2 => s.x2 | .x3 => s.x3
@[reducible] def setx (s : St) (x : V) (v : Nat → Byte) : St := match x with
  | .x0 => { s with x0 := v } | .x1 => { s with x1 := v } | .x2 => { s with x2 := v } | .x3 => { s with x3 := v }
@[reducible] def tab (s : St) : Tb → Nat → Nat | .t => s.t | .u => s.u
@[reducible] def setTab (s : St) (k : Tb) (f : Nat → Nat) : St := match k with | .t => { s with t := f } | .u => { s with u := f }
@[reducible] def out (s : St) : Out → Nat | .o0 => s.o0 | .o1 => s.o1 | .o2 => s.o2
@[reducible] def setOut (s : St) (r : Out) (v : Nat) : St := match r with
  | .o0 => { s with o0 := v } | .o1 => { s with o1 := v } | .o2 => { s with o2 := v }
@[reducible] def fl (s : St) (z c l : Option Bool) : St := { s with zf := z, cf := c, lt := l }
@[reducible] def src (s : St) : Opd → Nat | .r r => s.get r | .i n => n
@[reducible] def idx (s : St) : Option N → Nat | some r => s.get r | none => 0
@[reducible] def ea (s : St) (a : Ea) : Nat := (((s.get a.b : Int) + s.idx a.x + a.d) % W64).toNat
theorem get_set (s : St) (d r : N) (n : Nat) : (s.set d n).get r = if r = d then n else s.get r := by cases d <;> cases r <;> rfl
theorem getx_setx (s : St) (d r : V) (f) : (s.setx d f).getx r = if r = d then f else s.getx r := by cases d <;> cases r <;> rfl
end St

@[reducible] def holds (s : St) : CC → Option Bool
  | .e => s.zf | .ne => s.zf.map (!·) | .b => s.cf | .ae => s.cf.map (!·)
  | .be => s.cf.bind fun c => s.zf.map (c || ·) | .a => s.cf.bind fun c => s.zf.map fun z => !(c || z)
  | .l => s.lt | .ge => s.lt.map (!·)
  | .le => s.lt.bind fun c => s.zf.map (c || ·) | .g => s.lt.bind fun c => s.zf.map fun z => !(c || z)
@[reducible] def cmpfl (s : St) (a b : Nat) : St := s.fl (some (decide (a = b))) (some (decide (a < b))) (some (less a b))
@[reducible] def zfl (s : St) (b : Prop) [Decidable b] : St := s.fl (some (decide b)) none none

variable {A : Type}
/-- What a step does where it is allowed. -/
@[reducible] def next (E : Env A) (s : St) : Op A → St
  | .mov d x => s.set d (s.src x)
  | .lea d a => (s.set d (s.ea a)).fl none none none
  | .zero d => (s.set d 0).fl none none none
  | .dec d => zfl (s.set d (subv (s.get d) 1)) (s.get d = 1)
  | .inc d => (s.set d ((s.get d + 1) % W64)).fl none none none
  | .add d a x => (s.set d ((s.get a + s.src x) % W64)).fl none none none
  | .sub d a x => (s.set d (subv (s.get a) (s.src x))).fl none none none
  | .subs d a x => cmpfl (s.set d (subv (s.get a) (s.src x))) (s.get a) (s.src x)
  | .and d a n => (s.set d (s.get a &&& n)).fl none none none
  | .ands d a n => zfl (s.set d (s.get a &&& n)) (s.get a &&& n = 0)
  | .or d a x => (s.set d (s.get a ||| s.src x)).fl none none none
  | .mul d a b => (s.set d (mul64 (s.get a) (s.get b))).fl none none none
  | .shl d a n => (s.set d (shl64 (s.get a) n)).fl none none none
  | .shr d a n => (s.set d (s.get a / 2 ^ n)).fl none none none
  | .mulw d a b => (s.set d (mul32 (s.get a) (s.get b))).fl none none none
  | .shrw d a n => (s.set d (shr32 (s.get a) n)).fl none none none
  | .rolw d a n => (s.set d (rol32 (s.get a) n)).fl none none none
  | .uxtw d a => s.set d (lo32 (s.get a))
  | .uxth d a => s.set d (s.get a % 65536)
  | .ctz d => (s.set d (low (s.get d))).fl none none none
  | .clz d => (s.set d (high (s.get d))).fl none none none
  | .cmp a x => cmpfl s (s.get a) (s.src x)
  | .cmpw a b => zfl s (s.get a % 4294967296 = s.get b % 4294967296)
  | .cmpm a x => zfl s (s.get a % 4294967296 = le s.m (s.ea x) 4)
  | .test a => zfl s (s.get a = 0)
  | .tst a x => zfl s (s.src x &&& s.get a = 0)
  | .feat f => s.fl (some !E.feat f) none none
  | .csel c d a b => match holds s c with | some x => s.set d (if x then s.get a else s.get b) | none => s
  | .ld w d a => s.set d (le s.m (s.ea a) w)
  | .st w a x => { s with m := put s.m (s.ea a) w (byteOf (s.src x)) }
  | .xorm d a => zfl (s.set d (xor64 (s.get d) (le s.m (s.ea a) 8))) (s.get d = le s.m (s.ea a) 8)
  | .ldx x a => s.setx x fun j => s.m (s.ea a + j)
  | .stx a x => { s with m := put s.m (s.ea a) 16 (s.getx x) }
  | .ldx2 x y a => (s.setx x fun j => s.m (s.ea a + j)).setx y fun j => s.m (s.ea a + 16 + j)
  | .stx2 a x y => { s with m := put (put s.m (s.ea a) 16 (s.getx x)) (s.ea a + 16) 16 (s.getx y) }
  | .splat r => let f := fun j => byteOf (s.get r) (j % 8); { s with x0 := f, x1 := f, x2 := f, x3 := f }
  | .copy64 d r => { s with x0 := fun j => s.m (s.get r + j), x1 := fun j => s.m (s.get r + 32 + j),
                            m := put (put s.m (s.get d) 32 fun j => s.m (s.get r + j)) (s.get d + 32) 32 fun j => s.m (s.get r + 32 + j) }
  | .vzeroupper | .prefetchw => s
  | .tget k d _ h => s.set d (s.tab k (s.get h))
  | .tput k _ h r => s.setTab k (upd (s.tab k) (s.get h) (s.get r % 256 ^ E.size k))
  | .seen d z w h t => (((s.set? t (bit (s.get h))).set d (ent (s.get w) (s.get h) (s.get d) (s.get z))).set w ((s.get w ||| bit (s.get h)) % 4294967296)).fl none none none
  | .mark w h t => ((s.set? t (bit (s.get h))).set w ((s.get w ||| bit (s.get h)) % 4294967296)).fl none none none
  | .qput b n r => { s with q := upd s.q ((s.get b + n - E.q) / 4) (s.get r % 4294967296) }
  | .arg d a => s.set d (E.arg a)
  | .res r x => s.setOut r (s.get x)

/-- What a step needs. -/
@[reducible] def ok (E : Env A) (s : St) : Op A → Prop
  | .ld w _ a => E.rd (s.ea a) w
  | .xorm _ a => E.rd (s.ea a) 8
  | .cmpm _ a => E.rd (s.ea a) 4
  | .ldx _ a => E.rd (s.ea a) 16
  | .st w a _ => E.wr (s.ea a) w
  | .stx a _ => E.wr (s.ea a) 16
  | .ldx2 _ _ a => E.rd (s.ea a) 16 ∧ E.rd (s.ea a + 16) 16
  | .stx2 a _ _ => E.wr (s.ea a) 16 ∧ E.wr (s.ea a + 16) 16
  | .copy64 d r => (E.rd (s.get r) 32 ∧ E.rd (s.get r + 32) 32) ∧ E.wr (s.get d) 32 ∧ E.wr (s.get d + 32) 32
  | .csel c _ _ _ => (holds s c).isSome = true
  | .ctz d | .clz d => s.get d ≠ 0
  | .tget k _ b h | .tput k b h _ => s.get b = E.base k ∧ s.get h < E.len k
  -- arm64 makes the bit from a register that holds 1.
  | .seen _ _ _ _ t | .mark _ _ t => t.isSome = true → s.one = 1
  | .qput b n _ => E.q ≤ s.get b ∧ s.get b + n + 4 ≤ E.q + E.nq ∧ (s.get b + n - E.q) % 4 = 0
  | _ => True

/-- What a call of `runtime·memmove` leaves: the bytes copied, and what is kept in the frame. All else but memory may have changed. -/
structure Moved (s t : St) : Prop where
  m : t.m = fun i => if s.mto ≤ i ∧ i < s.mto + s.mlen then s.m (s.mfrom + (i - s.mto)) else s.m i
  k0 : t.k0 = s.k0
  k1 : t.k1 = s.k1
  k2 : t.k2 = s.k2
  k3 : t.k3 = s.k3
  k4 : t.k4 = s.k4
  k5 : t.k5 = s.k5
  k6 : t.k6 = s.k6
  k7 : t.k7 = s.k7

open Classical in
/-- The machine. -/
noncomputable def machine (E : Env A) : Cpu St (Op A) CC where
  exec i s := if ok E s i then some (next E s i) else none
  cond c s := holds s c
  callOk s := E.moves = true ∧ E.wr s.mto s.mlen ∧ E.rd s.mfrom s.mlen
  called := Moved

section
variable {L : Type} {E : Env A} {code : L → List (Line (Op A) CC L)} {Q : St → Prop} {s : St} {c : List (Line (Op A) CC L)}
theorem step {i : Op A} (o : ok E s i) (r : Runs (machine E) code Q c (next E s i)) : Runs (machine E) code Q (.i i :: c) s :=
  .i (by simp only [machine, o, ite_true]) r
theorem br {k l} (b : Bool) (h : holds s k = some b) (t : b = true → Runs (machine E) code Q (code l) s) (f : b = false → Runs (machine E) code Q c s) :
    Runs (machine E) code Q (.jcc k l :: c) s := by
  cases b
  · exact .not h (f rfl)
  · exact .taken h (t rfl)
end

/-! ### Tactics that run a block -/
/-- Run a step. Each proof has its own rule for this. Its `refine` leaves what the step needs as a goal, and has no `(by …)` for it: Lean
would run that before it sees that a line is not a step, which is how each `zs` ends. That can take a second each time. -/
syntax "z1" : tactic
/-- Run on, to a jump, or to a step that needs something said of a number first. -/
macro "zs" : tactic => `(tactic| repeat z1)
/-- Go both ways at a branch. -/
syntax "zj" ppSpace ident : tactic
macro_rules | `(tactic| zj $h:ident) => `(tactic|
  (refine br _ rfl ?_ ?_ <;> intro $h:ident <;>
   try simp only [Option.map_some, Option.bind_some, Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_false_iff,
     decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false] at $h:ident <;>
   try dsimp only))
end Lz4
