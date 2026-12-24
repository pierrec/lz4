import Lz4.Go.Call
import Lz4.AMD64.Fast.Theorem
import Lz4.ARM64.Fast.Theorem
import Lz4.AMD64.HC.Theorem
import Lz4.ARM64.HC.Theorem
import Lz4.AMD64.Decode.Theorem
import Lz4.ARM64.Decode.Theorem
/-! **The assembly keeps the promises of `Spec/Go.lean`**, on Verified Garbage's machines: called with Go's values that are `Ok`, where
`Enc.Vars.At`, `Hc.Vars.At` or `FPre` says, it returns with values that `Chunk`, `Next` or `Decoded` allows. -/
namespace Lz4
open VG (Addr)

namespace AMD64
open VG.X86_64
theorem Decode.decodeBlock_go (S : Nat) (v : State) (dst src dict : Addr) (dlen slen klen : Nat) (avx2 pfw : Bool) (p : FPre S (call v) dst src dict dlen slen klen) :
    Runs (cpu S) (vcode avx2 pfw) (fun t => Block.Decoded (bytes v.mem dst dlen) (bytes v.mem src slen) (bytes v.mem dict klen)
      (bytes t.mem dst dlen) (bytes t.mem src slen) (bytes t.mem dict klen) ((call t).word 72).toInt) (vcode avx2 pfw .L_entry) v :=
  (decodeBlock_vg S v dst src dict dlen slen klen avx2 pfw p).mono fun _ d => decoded p (by simp [Call.Frame]) d
theorem Fast.compress_go (v : State) (dst src c use : Addr) (dlen slen : Nat) (e : Enc.Vars.At (call v) dst src c use dlen slen)
    (ok : (Enc.vars v.mem dst src c use dlen slen).Ok ((call v).word 64).toInt ((call v).word 80).toInt ((call v).word 88).toInt)
    (lt : ((call v).word 64).toInt < ((call v).word 72).toInt) (stop : ((call v).word 72).toInt + 14 ≤ slen) :
    Runs cpu vcode (fun t => (Enc.vars v.mem dst src c use dlen slen).Chunk (Enc.vars t.mem dst src c use dlen slen)
      ((call v).word 72).toInt ((call t).word 96).toInt ((call t).word 104).toInt ((call t).word 112).toInt) (vcode .L_entry) v :=
  have p := ok.pre e.eat lt stop
  (compress_vg v _ _ _ _ _ _ _ _ _ _ p).mono fun _ d => by
    rw [toInt_nat (x := (call v).word 72) (by have := ok.si0; omega)]; exact Enc.vars_chunk p (by simp [Call.Frame]) d
theorem HC.hcNext16_go (v : State) (src h seqs : Addr) (slen room : Nat) (e : Hc.Vars.At 2 (call v) src h seqs slen room)
    (ok : (Hc.vars 2 v.mem src h (h + BitVec.ofNat 64 (2 * 65536)) seqs slen room).Ok 2 ((call v).word 32).toInt ((call v).word 40).toInt ((call v).word 48).toInt
      ((call v).word 56).toInt ((call v).word 64).toInt ((call v).word 72).toInt ((call v).word 80).toInt) :
    Runs cpu vcode16 (fun t => (Hc.vars 2 v.mem src h (h + BitVec.ofNat 64 (2 * 65536)) seqs slen room).Next (Hc.vars 2 t.mem src h (h + BitVec.ofNat 64 (2 * 65536)) seqs slen room)
      ((call v).word 40).toInt ((call v).word 48).toInt ((call v).word 56).toInt ((call v).word 64).toInt
      ((call t).word 88).toInt ((call t).word 96).toInt) (vcode16 .L_entry) v :=
  have p := ok.pre e.hat
  (hcNext16_vg v _ _ _ _ _ _ _ _ _ _ _ _ p).mono fun _ d => by
    obtain ⟨_, _, _, _, st, l0, lo, si, l3, _⟩ := ok
    rw [toInt_nat (x := (call v).word 40) (by omega), toInt_nat l0, toInt_nat (x := (call v).word 56) (by omega), toInt_nat (x := (call v).word 64) (by omega)]
    exact Hc.vars_next p (by simp [Call.Frame]) d
theorem HC.hcNext32_go (v : State) (src h seqs : Addr) (slen room : Nat) (e : Hc.Vars.At 4 (call v) src h seqs slen room)
    (ok : (Hc.vars 4 v.mem src h (h + BitVec.ofNat 64 (4 * 65536)) seqs slen room).Ok 4 ((call v).word 32).toInt ((call v).word 40).toInt ((call v).word 48).toInt
      ((call v).word 56).toInt ((call v).word 64).toInt ((call v).word 72).toInt ((call v).word 80).toInt) :
    Runs cpu vcode32 (fun t => (Hc.vars 4 v.mem src h (h + BitVec.ofNat 64 (4 * 65536)) seqs slen room).Next (Hc.vars 4 t.mem src h (h + BitVec.ofNat 64 (4 * 65536)) seqs slen room)
      ((call v).word 40).toInt ((call v).word 48).toInt ((call v).word 56).toInt ((call v).word 64).toInt
      ((call t).word 88).toInt ((call t).word 96).toInt) (vcode32 .L_entry) v :=
  have p := ok.pre e.hat
  (hcNext32_vg v _ _ _ _ _ _ _ _ _ _ _ _ p).mono fun _ d => by
    obtain ⟨_, _, _, _, st, l0, lo, si, l3, _⟩ := ok
    rw [toInt_nat (x := (call v).word 40) (by omega), toInt_nat l0, toInt_nat (x := (call v).word 56) (by omega), toInt_nat (x := (call v).word 64) (by omega)]
    exact Hc.vars_next p (by simp [Call.Frame]) d
#print axioms Decode.decodeBlock_go
#print axioms Fast.compress_go
#print axioms HC.hcNext16_go
#print axioms HC.hcNext32_go
end AMD64

namespace ARM64
open VG.AArch64
theorem Decode.decodeBlock_go (S : Nat) (v : State) (dst src dict : Addr) (dlen slen klen : Nat) (p : FPre S (call v) dst src dict dlen slen klen) :
    Runs (cpu S) vcode (fun t => Block.Decoded (bytes v.mem dst dlen) (bytes v.mem src slen) (bytes v.mem dict klen)
      (bytes t.mem dst dlen) (bytes t.mem src slen) (bytes t.mem dict klen) ((call t).word 72).toInt) (vcode .L_entry) v :=
  (decodeBlock_vg S v dst src dict dlen slen klen p).mono fun _ d => decoded p (by have := p.sphi; simp only [Call.Frame, List.mem_singleton, forall_eq]; dsimp only at this ⊢; bv_omega) d
theorem Fast.compress_go (v : State) (dst src c use : Addr) (dlen slen : Nat) (e : Enc.Vars.At (call v) dst src c use dlen slen)
    (ok : (Enc.vars v.mem dst src c use dlen slen).Ok ((call v).word 64).toInt ((call v).word 80).toInt ((call v).word 88).toInt)
    (lt : ((call v).word 64).toInt < ((call v).word 72).toInt) (stop : ((call v).word 72).toInt + 14 ≤ slen) :
    Runs cpu vcode (fun t => (Enc.vars v.mem dst src c use dlen slen).Chunk (Enc.vars t.mem dst src c use dlen slen)
      ((call v).word 72).toInt ((call t).word 96).toInt ((call t).word 104).toInt ((call t).word 112).toInt) (vcode .L_entry) v :=
  have p := ok.pre e.eat lt stop
  (compress_vg v _ _ _ _ _ _ _ _ _ _ p).mono fun _ d => by
    rw [toInt_nat (x := (call v).word 72) (by have := ok.si0; omega)]; exact Enc.vars_chunk p (by simp [Call.Frame]) d
theorem HC.hcNext16_go (v : State) (src h seqs : Addr) (slen room : Nat) (e : Hc.Vars.At 2 (call v) src h seqs slen room)
    (ok : (Hc.vars 2 v.mem src h (h + BitVec.ofNat 64 (2 * 65536)) seqs slen room).Ok 2 ((call v).word 32).toInt ((call v).word 40).toInt ((call v).word 48).toInt
      ((call v).word 56).toInt ((call v).word 64).toInt ((call v).word 72).toInt ((call v).word 80).toInt) :
    Runs cpu vcode16 (fun t => (Hc.vars 2 v.mem src h (h + BitVec.ofNat 64 (2 * 65536)) seqs slen room).Next (Hc.vars 2 t.mem src h (h + BitVec.ofNat 64 (2 * 65536)) seqs slen room)
      ((call v).word 40).toInt ((call v).word 48).toInt ((call v).word 56).toInt ((call v).word 64).toInt
      ((call t).word 88).toInt ((call t).word 96).toInt) (vcode16 .L_entry) v :=
  have p := ok.pre e.hat
  (hcNext16_vg v _ _ _ _ _ _ _ _ _ _ _ _ p).mono fun _ d => by
    obtain ⟨_, _, _, _, st, l0, lo, si, l3, _⟩ := ok
    rw [toInt_nat (x := (call v).word 40) (by omega), toInt_nat l0, toInt_nat (x := (call v).word 56) (by omega), toInt_nat (x := (call v).word 64) (by omega)]
    exact Hc.vars_next p (by simp [Call.Frame]) d
theorem HC.hcNext32_go (v : State) (src h seqs : Addr) (slen room : Nat) (e : Hc.Vars.At 4 (call v) src h seqs slen room)
    (ok : (Hc.vars 4 v.mem src h (h + BitVec.ofNat 64 (4 * 65536)) seqs slen room).Ok 4 ((call v).word 32).toInt ((call v).word 40).toInt ((call v).word 48).toInt
      ((call v).word 56).toInt ((call v).word 64).toInt ((call v).word 72).toInt ((call v).word 80).toInt) :
    Runs cpu vcode32 (fun t => (Hc.vars 4 v.mem src h (h + BitVec.ofNat 64 (4 * 65536)) seqs slen room).Next (Hc.vars 4 t.mem src h (h + BitVec.ofNat 64 (4 * 65536)) seqs slen room)
      ((call v).word 40).toInt ((call v).word 48).toInt ((call v).word 56).toInt ((call v).word 64).toInt
      ((call t).word 88).toInt ((call t).word 96).toInt) (vcode32 .L_entry) v :=
  have p := ok.pre e.hat
  (hcNext32_vg v _ _ _ _ _ _ _ _ _ _ _ _ p).mono fun _ d => by
    obtain ⟨_, _, _, _, st, l0, lo, si, l3, _⟩ := ok
    rw [toInt_nat (x := (call v).word 40) (by omega), toInt_nat l0, toInt_nat (x := (call v).word 56) (by omega), toInt_nat (x := (call v).word 64) (by omega)]
    exact Hc.vars_next p (by simp [Call.Frame]) d
#print axioms Decode.decodeBlock_go
#print axioms Fast.compress_go
#print axioms HC.hcNext16_go
#print axioms HC.hcNext32_go
end ARM64
end Lz4
