# Proofs of the block codec's assembly

These are machine-checked proofs, in [Lean](https://lean-lang.org), that the amd64 and arm64 assembly in `internal/lz4block`
does what LZ4 needs of it, for every input and not only those that a test or a fuzzer tries. The directory has its own `go.mod`
so that `go get` does not download it.

| Assembly | What is proved | Statement |
|---|---|---|
| `decodeBlock` | It writes what the block decodes to, or returns an error if the block is invalid or `dst` is too short. | `decodeBlock_vg` |
| `compressBlockChunk` (`Fast`) | What it has written so far decodes to the input so far, with or without `inUse`. | `compress_vg` |
| `hcNext16`, `hcNext32` (HC) | Every match it lists is a true copy within the format's limits, in order, and its tables stay sound. | `hcNext16_vg`, `hcNext32_vg` |

Each is proved for both architectures. Each also says that the function returns, and reads and writes nothing but the memory it is
given: not one byte past `src` or `dst`.

`Lz4/Spec/Go.lean` says the same in Go's terms, with lists in place of memory and integers in place of registers. `Lz4/Go/Asm.lean`
proves that the assembly keeps those contracts too (`decodeBlock_go`, `compress_go`, `hcNext16_go`, `hcNext32_go`), whenever its
arguments and buffers are where `FPre` in `Lz4/Contract.lean` and `Enc.Vars.At` and `Hc.Vars.At` in `Lz4/Go/Call.lean` say. Those two
ask only that whole Go objects are apart. That the two tables in a `Compressor` or an `hcTables` are apart from each other follows from
where the struct has them.

`compressBlock_ok` and `compressBlockHC_ok` prove that a copy in Lean of the Go code around the two encoders then writes a block
that decodes to its input, without a dictionary.

## What to trust

A proof is worth no more than the statement it proves. Lean checks everything else, so these are the parts to read:

- What a block means: `Lz4/Spec/Block.lean`.
- What the encoders must do: `Lz4/Spec/Encode.lean` and `Lz4/Spec/HC.lean`.
- What each function is given and promises, the same for both architectures: `Lz4/Contract.lean`. `call`, in each `Vg.lean`, says
  where an architecture's stack frame and arguments are. The contracts assume that no
  memory the function writes overlaps anything else that it is given, so `dst` overlaps neither `src` nor the dictionary, and
  that addresses are ones that an operating system gives a program: `dst` is not in the first 32 bytes, and `src`, `dst` and
  the dictionary end below 2^48.
- For the `_go` theorems, also the contracts in Go's terms, `Lz4/Spec/Go.lean`, and where a call finds Go's objects, `Vars.At` in
  `Lz4/Go/Call.lean`.
- What the instructions do: the models of x86-64 and arm64 in
  [pyca/verified-garbage](https://github.com/pyca/verified-garbage), which `check.py` fetches at the commit that it names.
  Three that they lack on x86-64 are ours, in `Lz4/AMD64/Vg.lean`: `PREFETCHW`, and Go's test of each of two feature flags. So
  are the rules for jumps, in `Lz4/Cpu.lean`.
- That the proved listings are the assembly: `check/`, which compares them with the machine code that Go links for Linux. Other
  systems build the same files, and `check.py` refuses conditions and macros in them.
- The copies in Lean of the Go code, `Lz4/Go/Fast.lean` and `Lz4/Go/HC.lean`. Nothing checks them when the Go code changes.

No proof covers the Go code that calls the assembly. Tests and fuzzers with the `lz4contract` build tag check, in
`internal/lz4block/contract_check.go`, that it gives each call what `Lz4/Contract.lean` assumes, but only on the inputs that they
try. That nothing overlaps what the assembly writes is also up to the callers of the package.

Also not covered: dictionaries in the compressors, frames, xxHash, the 32-bit arm decoder, the
time that anything takes, Go's assembler for other versions of Go than the one that `check.py` ran with, and faults in Lean or in
the processor.

## Checking

    proofs/check/check.py

needs [elan](https://github.com/leanprover/elan) (or the Lean of `lean-toolchain`), Go, and GNU binutils for x86-64 and
aarch64. It fetches Verified Garbage's models (about 5 MB, the first time only), generates the listings from the assembly, has
Lean check the proofs twice, allowing only its three standard axioms, and compares the listings with the linked functions. The
second time is `leanchecker`, which catches a proof that a compiler option let through. Run `check.py` once before opening the
proofs in an editor, and again after changing the assembly: the models and the listings are not in git.

## Changing the assembly

`check.py` fails if the module has an assembly function that is neither proved nor named in its list `OTHERS`: add a proof, or a
line to that list, which says in review that the function has none.

`check.py` generates the listings anew on each run, so it is about the assembly as it is now, and fails when a change breaks a
proof. Repair the proofs until Lean accepts them. The statements above must stay as they are, so a change that only makes the
code faster needs no review of its correctness beyond a passing `check.py`. A change to one of the files above does.

If only one architecture's listing breaks a proof that the two share, split that proof with `cases arch`. A step that `gen.py` does
not know needs a case there, in `Machine.lean`, and in the `Vg.lean` and `Link.lean` of the architecture.

The proofs are of steps on one small machine, `Lz4/Machine.lean`, which all four functions share on both architectures: a step is what
an instruction does, or a few that belong together, and a number has a name in place of a register. `gen.py` prints the assembly in
those steps. `Vg.lean` says which instructions each step is on an architecture, and `Link.lean` proves that they do it on Verified
Garbage's machine. So nothing about the small machine has to be trusted.

| Part of `Lz4/` | About |
|---|---|
| `Spec`, `Go` | What LZ4 needs, the contracts in Go's terms, and the copies in Lean of the Go code |
| `Machine`, `Memory`, `Link` | The small machine, how memory holds its state, and how a proof on it becomes one on another machine |
| `Decode`, `Fast`, `HC` | The proofs about `decodeBlock`, `compressBlockChunk`, and `hcNext16` and `hcNext32`, each for both architectures |
| `AMD64`, `ARM64` | `Vg.lean` and `Link.lean`, and for each function the listing `Code.lean`, which is not in git, and `Theorem.lean`, which has the theorems of the table at the top |
