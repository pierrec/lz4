# Proofs of the block codec

These are machine-checked proofs, in [Lean](https://lean-lang.org), that the amd64 and arm64 assembly in `internal/lz4block`, and
the Go code around it, do what LZ4 needs of them, for every input and not only those that a test or a fuzzer tries. The directory has
its own `go.mod` so that `go get` does not download it.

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

The Go functions that call the assembly are proved from those contracts, as they are in the Go files:

| Go | What is proved, in `Lz4/Go/Block.lean` and `Lz4/Go/HCBlock.lean` |
|---|---|
| `UncompressBlock` | It writes what the block decodes to and returns its length, or returns an error if the block is invalid or `dst` is too short. For an empty `src` it returns 0 and no error. |
| `(*Compressor).CompressBlock` | A block that it returns decodes to `src`. It returns none only if `dst` is smaller than `CompressBlockBound`. |
| `(*CompressorHC).CompressBlock` | The same, for every level, except that it also returns none for a `src` of 2 GiB or more. |

Each also says that no panic leaves the function, that it returns, that it gives each call of the assembly what its contract asks for,
that the length it returns is not negative, and is 0 with an error, and that `src`, the dictionary and the compressor's fields for one
are as they were. What is not proved is that `src` is as it was after HC fails on a short `dst`, only that its length is: that can end in a
panic, which HC recovers from, and go2lean's model forgets what a slice holds after one.

[go2lean](https://github.com/kitproj/go2lean) makes a model in Lean of the Go code, and `check.py` has it make a new one on each run, so
the proofs are about the code as it is now. The contracts are the comments that start with `//lean:`. The Go compiler takes them
for comments, and the functions that they name are in `contract_lean.go`, which no build has.

## What to trust

A proof is worth no more than the statement it proves. `check/Statements.lean` has the statements in full. Lean checks everything but
what they mean, so these are the parts to read:

- What the Go functions promise: the `//lean:requires` and `//lean:ensures` lines of the three in the last table, and what those
  name in `internal/lz4block/contract_lean.go` (`stands`, `invalid`, `block`, `short`, `ready`, `readyHC`, `same`, `keepsDict` and
  `keepsDictHC`), with `bytes` in `Lz4/Go/Bridge.lean` and `Ready` in `Lz4/Go/HCBridge.lean`. They assume sizes that fit in a program's
  memory: for the decoder and `Fast`, `src`, `dst` and the dictionary together under 2^48-32 bytes, and for HC, `src` and `dst` each
  under 2^48.
- What a block means: `Lz4/Spec/Block.lean`. A compressor's block is `Valid`, in `Lz4/Spec/Encode.lean`. `Enc.Valid.decode` proves that
  it decodes to `src`, so that file needs reading only for the format's rules about the end of a block.
- That a Go call of an assembly function is a run of its machine code, with Go's values where the code looks for them:
  `decodeBlock.IsAsm`, `compressBlockChunk.IsAsm`, `hcNext16.IsAsm` and `hcNext32.IsAsm`, in `Lz4/Go/Trusted.lean`. They say what Go's
  values are in memory with `bytes` and `vars` in `Lz4/Go/Bridge.lean`, `vars` in `Lz4/Go/HCBridge.lean`, and `Enc.vars` and `Hc.vars` in
  `Lz4/Go/Call.lean`. The last two get pointers to the first elements of slices, as their `//lean:slice` lines say. From these,
  `Trusted.lean` proves the contracts of the Go functions marked `//lean:trusted`, which go2lean takes for axioms. So nobody has to
  compare those contracts with what is proved of the assembly, or read the contracts between the two, in `Lz4/Spec/Go.lean`,
  `Lz4/Spec/HC.lean` and the rest of `Lz4/Contract.lean`.
- Where a call finds Go's values: `FPre` in `Lz4/Contract.lean`, `Vars.At` in `Lz4/Go/Call.lean`, and `call` in each `Vg.lean`, which has an
  architecture's stack frame and arguments. They assume that no memory the function writes overlaps anything else that it is given, so
  `dst` overlaps neither `src` nor the dictionary, that one load may read from both if `dst` comes right after the dictionary, and
  that addresses are ones that an operating system gives a program: `dst` is not in the first 32 bytes, and `src`, `dst` and the
  dictionary end below 2^48. The last of these is false of memory from C that has tagged addresses, as on arm64 Android. That a call
  leaves all other memory, and the registers that Go must have back, as they were is `Keeps`, in `Lz4/Contract.lean`.
- What the instructions do: the models of x86-64 and arm64 in
  [pyca/verified-garbage](https://github.com/pyca/verified-garbage), which `check.py` fetches at the commit that it names.
  Three that they lack on x86-64 are ours, in `Lz4/AMD64/Cpu.lean`: `PREFETCHW`, and Go's test of each of two feature flags. So
  are the rules for jumps, in `Lz4/Cpu.lean`, and what the decoder's calls of Go's `memmove` do, `Moved` in `Lz4/Contract.lean`.
- That the CPU has AVX2 or `PREFETCHW` when `cpuHasAVX2` or `cpuHasPrefetchW`, in `internal/lz4block/cpu_amd64.s`, says so.
- That nothing else, such as another goroutine, changes the buffers or the compressor during a call.
- That the proved listings are the assembly: `check/`, which compares them byte for byte with the machine code that Go links for Linux,
  in Verified Garbage's encoding of each instruction. Go's assembler spells two x86-64 instructions in another way, which
  `spellings` in `check/match.py` has. `check.py` refuses conditions and macros in the assembly, and checks that all other amd64 and
  arm64 systems build the same files, Go files included. It does not compare what a plugin or a Go shared library links, which has
  other bytes on amd64.
- That the Go code does what go2lean's model of it says. `check.py` fetches go2lean at the commit that it names, from a fork that has
  changes on their way to go2lean.

go2lean's model has no addresses, so where Go's objects are, and that nothing overlaps what the assembly writes, is not proved of the
Go code. It is also up to the callers of the package. Tests and fuzzers with the `lz4contract` build tag check it, in
`internal/lz4block/contract_check.go`, but only on the inputs that they try.

Also not covered: dictionaries in the compressors, the pure-Go codec that other systems and build tags use, `CompressorCCompat`,
the package's functions around these, frames, xxHash, the 32-bit arm decoder, the time that anything takes, Go's assembler for
other versions of Go than the one that `check.py` ran with, and faults in Lean or in the processor.

## Checking

    proofs/check/check.py

needs [elan](https://github.com/leanprover/elan) (or the Lean of `lean-toolchain`) and Go 1.24 or later. It fetches Verified Garbage's
models and go2lean (the first time only), generates the listings from the assembly and the model from the Go code, has Lean check the
proofs twice, allowing only its three standard axioms and the trusted contracts above, and compares the listings with the linked
functions. The second time is `leanchecker`, which catches a proof that a compiler option let through. Run `check.py` once before
opening the proofs in an editor, and again after changing the assembly or the Go code: the models and the listings are not in git.

## Changing the Go code

A change to the functions in the table, or to those that they call, that breaks a contract fails `check.py`. One that keeps it can too,
if the proof in `Lz4/Go` has to follow it: repair the proof, and leave the `requires` and `ensures` lines as they are. An error that
starts with `go2lean:` is about Go that it cannot translate.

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
| `Spec`, `Go` | What LZ4 needs, the contracts in Go's terms, and the proofs about the Go code |
| `Machine`, `Memory`, `Link` | The small machine, how memory holds its state, and how a proof on it becomes one on another machine |
| `Decode`, `Fast`, `HC` | The proofs about `decodeBlock`, `compressBlockChunk`, and `hcNext16` and `hcNext32`, each for both architectures |
| `AMD64`, `ARM64` | `Vg.lean` and `Link.lean`, and for each function the listing `Code.lean`, which is not in git, and `Theorem.lean`, which has the theorems of the table at the top |
