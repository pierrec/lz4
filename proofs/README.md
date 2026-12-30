# Proofs of the block codec, the checksum and the frame format

These are machine-checked proofs, in [Lean](https://lean-lang.org), that the amd64 and arm64 assembly in `internal/lz4block` and
`internal/xxh32`, and the Go code around it, do what LZ4 needs of them, for every input and not only those that a test or a fuzzer
tries. The directory has its own `go.mod` so that `go get` does not download it.

| Assembly | What is proved | Statement |
|---|---|---|
| `decodeBlock` | It writes what the block decodes to, or returns an error if the block is invalid or `dst` is too short. | `decodeBlock_vg` |
| `compressBlockChunk` (`Fast`) | What it has written so far decodes to the input so far, with or without `inUse`. | `compress_vg` |
| `hcNext16`, `hcNext32` (HC) | Every match it lists is a true copy within the format's limits, in order, and its tables stay sound. | `hcNext16_vg`, `hcNext32_vg` |
| `ChecksumZero` (xxHash-32) | It returns the xxHash-32 of its input. | `ChecksumZero_vg` |
| `update` (xxHash-32) | It takes the four numbers that a hash keeps past the 16 bytes of `buf`, if there is one, and then all whole stripes of 16 bytes in `input`. | `update_vg` |

Each is proved for both architectures. Each also says that the function returns, and reads and writes nothing but the memory it is
given: not one byte past `src`, `dst` or `input`.

For the block codec, `Lz4/Contract/Go.lean` says the same in Go's terms, with lists in place of memory and integers in place of registers.
`Lz4/Go/Contracts.lean` proves that the assembly keeps those contracts too (`decodeBlock.contract` and so on), whenever its arguments and
buffers are where `FPre`, `Enc.Vars.At` and `Hc.Vars.At` in `Lz4/TCB/Call.lean` say. The last two ask only that whole Go objects are apart.
That the two tables in a `Compressor` or an `hcTables` are apart from each other follows from where the struct has them.

The Go functions that call the assembly are proved from those contracts, as they are in the Go files:

| Go | What is proved, in `Lz4/Go/Block.lean`, `HCBlock.lean`, `DictFast.lean`, `HCDict.lean` and `DictBoth.lean` |
|---|---|
| `UncompressBlock` | It writes what the block decodes to and returns its length, or returns an error if the block is invalid or `dst` is too short. For an empty `src` it returns 0 and no error. |
| `(*Compressor).CompressBlock` | A block that it returns decodes to `src`. It returns none only if `dst` is smaller than `CompressBlockBound`. |
| `(*CompressorHC).CompressBlock` | The same, for every level, except that it also returns none for a `src` of 2 GiB or more. |
| `(*Compressor).CompressBlockWithDict` | As `CompressBlock`, but the block decodes to `src` given the dictionary. |
| `(*CompressorHC).CompressBlockWithDict` | The same, for every level, except that it also returns none for a `src` of 2 GiB less 64 KiB or more. |
| `(*DictCompressor).CompressBlock` | The same, for `Fast` and for every other level. |

Each also says that no panic leaves the function, that it returns, that it gives each call of the assembly what its contract asks for,
that the length it returns is not negative, and is 0 with an error, and that `src` and the dictionary are as they were, also when it
recovers from a panic. The `CompressBlock`s also leave the compressor's fields for a dictionary as they were.

Where there is no assembly for the decoder, `Fast` or HC, these call Go functions, which are proved to keep the same contracts and to
return, and no panic leaves them:

| Go | In place of | Proved in |
|---|---|---|
| `decodeBlockGo` | `decodeBlock`, the decoder in assembly | `Lz4/Go/DecodeGo.lean` |
| `compressBlockCoreGo` | `compressBlockCore`, which calls the assembly for `Fast` | `Lz4/Go/FastGoLoop.lean` |
| `next` in `hc_other.go`, which calls `nextGo` | `next` in `hc_asm.go`, which calls the assembly for HC | `Lz4/Go/HCGoLoop.lean` |

`decodeBlockGo` may stop at a block that is not valid with a panic of its own, which it recovers from, and it then returns an error.

The proofs about the functions that call these use only those contracts, but Lean checks them with the assembly in place and not for these
builds. `check.py` checks that the two contracts of each are the same word for word, that `decode_other.go` and `encode_other.go` only call
the function, and that these are what every system without the assembly builds:

- for the decoder, all but amd64, arm64 and 32-bit arm, and those three with the tags `noasm` and `purego`,
- for `Fast` and HC, all but amd64 and arm64, and those two with the tags `nounsafe` and `purego`.

go2lean reads the files that have the assembly, so the `next` that it reads for this is a copy, `nextOther` in `proof_lean.go`, and `check.py`
compares that with the original. With `noasm` alone, `Fast` and HC on amd64 and arm64 load from `src` with `unsafe`, in `load_unsafe.go`. The
proofs are about `load_other.go`, so they do not cover that. Nor do they cover systems where `int` has 32 bits, as go2lean's has 64.

The hash of data that comes in parts is Go code around `update`:

| Go, in `internal/xxh32` | What is proved, in `Lz4/Go/Hash.lean` |
|---|---|
| `(*XXHZero).Write` | It adds all of `input` to what the hash has taken in, and returns `len(input)` and no error. |
| `(*XXHZero).Sum32` | It returns the xxHash-32 of all that the hash has taken in, in whatever parts that came. |
| `XXHZero.Sum` | It appends the four bytes of that to `b`. |
| `(*XXHZero).Reset` | The hash has then taken in nothing. The zero value has not either. |

These do not panic, and they return.

Where there is no assembly, `ChecksumZero` and `update` call Go functions, which are proved to keep the same contracts:

| Go, in `internal/xxh32` | What is proved, in `Lz4/Go/HashGo.lean` |
|---|---|
| `checksumZeroGo` | It returns the xxHash-32 of its input. |
| `updateGo` | It does what the table at the top says of `update`. |

So what is proved of `Write` holds there too. `check.py` checks that all systems build these two where they have no assembly, or with the
tags `noasm` and `purego`, and that `xxh32zero_other.go` only calls them.
go2lean's `int` has 64 bits, so none of this is about systems where it has 32.

What an `.lz4` file has around its blocks is read by the `parser` in `internal/lz4stream/format.go`, which does no I/O:

| What | What is proved, in `Lz4/Go/Reader.lean` |
|---|---|
| `Reads.clear` | If `Reader` reads all of a file without an error, that is an `.lz4` file by `Fmt.File`, which allows a little more than the format, and what `Reader` returned is what it can be read as. |
| `Reads.of_clear` | `Reader` reads all of every such file, but for the two exceptions below, and returns that. |

`Lz4/TCB/Reader.lean` says what the code that does the I/O does with a `parser`, and that has to be trusted.

The header that a `Writer` starts a frame with comes from the same file:

| What | What is proved, in `Lz4/Go/Header.lean` |
|---|---|
| `FrameDescriptor.header.correct` | If the fields of a `FrameDescriptor` are those of a descriptor by `Fmt.Desc`, `header` writes the magic number, that descriptor and its checksum, and returns their length. |
| `FrameDescriptor.header.legacy` | For a legacy frame it writes the magic number, and returns 4. |

The methods that five of the options call:

| What | What is proved, in `Lz4/Go/Writer.lean` |
|---|---|
| `FrameDescriptor.SetSize.sets` | `SetSize` stores the content size, and sets its flag if it is not 0. |
| `FrameDescriptor.SetDictID.sets` | `SetDictID` does the same for the dictionary ID. |
| `FrameDescriptor.SetBlockChecksum.sets` | `SetBlockChecksum` sets or clears the flag for checksums of the blocks. |
| `FrameDescriptor.SetContentChecksum.sets` | `SetContentChecksum` does the same for the checksum of the content. |
| `FrameDescriptor.SetBlockSize.sets` | `SetBlockSize` sets the code of a block size of the format, and for a frame that can be legacy also that of 8 MB. |
| `FrameDescriptor.SetBlockSize.rejects` | For any other size it returns an error, and changes nothing. |

They leave the other fields and flags as they were.

With the proofs about the compressors, that gives the round trip, for `Writer` and `CompressingReader`:

| What | What is proved, in `Lz4/Go/Writer.lean` |
|---|---|
| `Writes.clear` | What `Writer` writes up to a `Close` with no error, with any options given to `Apply` but the levels `CCompatFast` and `CCompatLevel2` to `CCompatLevel12`, is an `.lz4` file by `Fmt.File`, and what it can be read as is `Writer`'s input. |
| `Writes.reads` | `Reader`, with the same dictionary, reads all of it and returns that input. |
| `Writes.total` | There is such a file for every input. So the other two are not true only because no file is one that `Writer` writes. |

They are about one frame, and an input of less than 2^64 bytes. If the frame has a dictionary ID, `Reader` must not be given another one:
`Reads` leaves that check out, so it is not proved. `Lz4/TCB/Writer.lean` says what the options do, and what the code that does the I/O does
with `header` and the compressors, and that has to be trusted.

[go2lean](https://github.com/kitproj/go2lean) makes a model in Lean of the Go code, and `check.py` has it make a new one on each run, so
the proofs are about the code as it is now. The contracts are the comments that start with `//lean:`. The Go compiler takes them
for comments, and the functions that they name are in `contract_lean.go` and `proof_lean.go`, which no build has.

## Where the proofs stop

**A block has one reading.** `Lz4/TCB` states the block format twice: as a function that decodes a block, `Block.decode`, and as a relation
between a block and what it can be read as, `Fmt.Block`. `Lz4/Format.lean` proves that no block can be read in two ways with the same
dictionary, `Fmt.Block.unique`, and that `Block.decode` gives the one reading if there is room for it, `Fmt.valid_accepted`. So
`UncompressBlock` returns that reading, and `src` is the only reading of what the two `CompressBlock`s return.

**lz4's own specification agrees.** lz4 has a definition of the block format in Lean too, in
[`contrib/verified/spec`](https://github.com/lz4/lz4/tree/dev/contrib/verified/spec), as a decoder. `check.py` fetches it at a fixed
commit, and `Lz4/Upstream.lean` proves how it relates to the one here:

- Its strict decoder, which has all of the format's rules, reads every block that the compressors may write, `Enc.Valid`, and returns
  `src`: `Upstream.valid_strict`.
- `UncompressBlock` reads every block that the strict decoder does, and returns the same: `Upstream.strict_decode`.
- Without the rules for the end of a block, which it lets a decoder leave out, it reads exactly the blocks of `Fmt.Block`:
  `Upstream.anyEnd_iff`. `UncompressBlock` also reads a block that stops right after a match, which lz4's specification rejects.

No other proof uses it, so it need not be trusted. It is a check, by other authors, that the definitions here are right. It has nothing about
frames or checksums.

**A file has one reading.** `Lz4/TCB/Frame.lean` says what an `.lz4` file is, `Fmt.File`: frames with their header, linked or independent
blocks, uncompressed blocks, end mark, content size and checksums, and skippable and legacy frames, one after another. `Lz4/Frame.lean`
proves that no file can be read in two ways with the same dictionary, `Fmt.File.unique`. A frame can have an ID for its dictionary, but the
format does not say which one that is, so two decoders with other dictionaries may read other data. The checksums are xxHash-32, also
defined there.

**`Fmt.File` allows more than the format does,** because `Reader` reads it. The format has rules for the end of a block that has a match:
the last 5 bytes are literals, and the last match starts at least 12 bytes before the end. `UncompressBlock` does not check them, so they
are left out, and a block may even stop right after a match. A content size of 0 may mean one that is not known, as in lz4's own library. In
legacy frames, `Fmt.File` also allows blocks that decode to less than 8 MB before the last, uncompressed blocks, which old releases of this
package wrote, blocks with no data, and at the end of the file the size of the last legacy frame's output, which Linux kernel images have.
For that size, legacy frames with nothing between them count as one.

**`Reader` rejects two kinds of valid file.** One has a frame with a dictionary ID, if `Reader` has no dictionary or one with another
ID. The other has a legacy frame whose output has a size that is, modulo 2^32, the magic number of the frame that comes next, so 407,708,164
bytes at least. `Reader` takes that number for the size at the end of a kernel image. `Fmt.Clear` leaves these files out.

**The code around the parser is trusted, and not proved.** That is `Frame`, `FrameDataBlock` and `Reader`, which read the file, give each
block its dictionary, decode it, and add up and return the output, with goroutines or without. `Reads` says what they should do. A bug there,
such as a wrong dictionary for a linked block, could still make `Reader` return wrong data. Tests, the race detector and `FuzzReader` look for
those. The block checksums, the content checksum and the content size, where a file has them, would show most such mistakes.

**The code around the compressors is trusted too, and not proved.** That is `Writer`, `CompressingReader`, `Frame` and `FrameDataBlock`,
which cut the input into blocks, compress each with a compressor that is new or has been used before, store data that does not compress, and
write the size of each block, the checksums and the end mark, with goroutines or without. `Writes` says what they should do. The setter of
the size of a block, `initW`, and the methods of the frame's descriptor that the options call are not trusted: `Writes` has the Go code of
each, and the proofs are about that, with any arguments. It does not matter which option calls which method. The fields of a descriptor are
not exported, so an option that changes them in another way has to call something else in `internal/lz4stream`, such as `ParseHeaders`,
which stores the flags that it reads, or put a whole new descriptor in place of the old one. That the options, `Writer` and
`CompressingReader` do neither, and that `internal/lz4stream` changes a `Writer`'s descriptor only as `Configured` says, is trusted.
`check.py` compares the names of the exported methods of `FrameDescriptor` and `Frame` with those that it knows, and searches `block.go` for
a change. That the options reject a dictionary for a legacy frame is only trusted. A bug there or in the rest, such as blocks in the wrong
order, could still make `Writer` write a file that decodes to other data or not at all. Tests, the race detector and the fuzzers look for
those.

**The checksum is proved, but not always that it is of the right data.** The checksums of a block and of a frame's header are each one call of
`ChecksumZero`. That of a frame's content comes from `Write` and `Sum32`. That `Reader` compares the header's is proved, and so is that it
compares the content's with the one that it is given. The rest is up to the code around the parser. The proofs of `Write` are about less than
2^63 bytes in all, and less than 2^48 in one call, and that of `Sum` is about a `b` of less than 2^48 bytes.

**Compressing with a dictionary is proved for the methods, and not for what calls them.** The block that `CompressBlockWithDict` writes
decodes to `src`, given all of the dictionary, although it uses only the last 64 KiB: `Enc.Valid.longer`. A compressor keeps an index of the
last dictionary for the next call. What the methods ask for, and leave, is only that this index has positions in the dictionary, and not
that the bytes there are as they were. So a caller may change those between two calls and get a larger block at worst, but not a wrong one.
`DictCompressor`, which `internal/lz4stream` uses, has one compressor for `Fast` and one for the other levels, and is proved to leave both
so.

**The package's functions that take a compressor from a pool are not proved.** They are `CompressBlock`, `CompressBlockHC` and
`CompressBlockWithDict`. Each calls a method of that compressor, and the method is proved. `Writer` calls the first two for data with no
dictionary. That a compressor from a pool is a new one, or as an earlier call left it, is only trusted.

Also not covered: systems where `int` has 32 bits, the pure-Go `Fast` and HC with the tag `noasm` on amd64 and arm64, `CompressorCCompat`
and `CompressorCCompatHC`, the package's functions around all of these, the 32-bit arm assembly, the time and memory that anything takes,
Go's assembler for other versions of Go than the one that `check.py` ran with, and faults in Lean or in the processor.

## What to trust

A proof is worth no more than the statement it proves. Lean checks everything but what the statements mean, and all that they mean is in these
files. A change to any other needs no review of its correctness beyond a passing `check.py`, unless it adds code that Lean runs, as `elab` and
`initialize` do. `TCB/Asm.lean`, `TCB/Seq.lean`, `TCB/Reader.lean`, `TCB/Writer.lean` and `check/Statements.lean` import proofs, so
`check.py` also fails if a proof file could change how they read by mistake: with a coercion or another instance, a `notation` or `macro`
that is not for a tactic, or an `export`.

- `check/`, which says what is proved. `check/Statements.lean` has the statements in full, and fails if one of them says something with a
  definition that is not in `Lz4/TCB/` or a `contract_lean.go`. `check.py` compares the proved listings byte for byte with the machine code
  that Go links for Linux, in Verified Garbage's encoding of each instruction. Go's assembler spells two x86-64 instructions in another way,
  which `spellings` in `check/match.py` has. `check.py` refuses conditions in the assembly, and checks that all other amd64 and arm64
  systems build the same files, Go files included. They build `load_unsafe.go` where go2lean reads `load_other.go`, so `check.py` also fails
  if a function that is proved uses either, but for `compressBlockCoreGo` and `nextOther`. Those files may use only the build tags in its
  list `TAGS`, so none can be for one version of Go or one level of a CPU, such as `amd64.v3`. It does not compare what a plugin or a Go
  shared library links, which has other bytes on amd64. It names the commits of Verified Garbage, go2lean and lz4 that it fetches. What it
  runs also depends on `lakefile.toml`, `lean-toolchain` and `.github/workflows/proofs.yml`.
- `internal/xxh32/contract_lean.go`, and the `//lean:requires` and `//lean:ensures` lines of `Write`, `Sum32`, `Sum`, `Reset`,
  `checksumZeroGo` and `updateGo` in `internal/xxh32/xxh32zero.go`: what these promise. `Holds` in `Lz4/TCB/Hash.lean` says what the fields of an `XXHZero` are.
- `internal/lz4block/contract_lean.go` and the `//lean:requires` and `//lean:ensures` lines of `UncompressBlock` and the two
  `CompressBlock`s, in `internal/lz4block/block.go`, and of the two `CompressBlockWithDict`s and `DictCompressor`'s `CompressBlock`, in
  `block_dict.go` and `hc_dict.go` there: what the Go functions promise. They assume sizes that fit in a program's memory: for the decoder,
  `src`, `dst` and the dictionary together under 2^48-32 bytes, for `Fast` and `DictCompressor`, `src` and `dst` together under that, and
  for HC, `src` and `dst` each under 2^48.
- In the same places, a line `//lean:may_panic`, `//lean:on_panic` or `//lean:may_block` would take back that a function does not panic, or
  that it returns, and leave its `requires` and `ensures` lines as they are. `check.py` refuses these lines on all exported functions.
- `Lz4/TCB/`, the trusted computing base:

| File | What it says |
|---|---|
| `Block.lean` | What a block decodes to. |
| `Frame.lean` | What an `.lz4` file can be read as, `Fmt.File`, which of these `Reader` reads, `Fmt.Clear`, and xxHash-32. |
| `Reader.lean` | What `Reader` and the code that it calls do with a `parser`, `Reads`. |
| `Writer.lean` | What `Writer`, `CompressingReader`, their options and the code that they call do with `header` and the compressors, `Writes`. |
| `Hash.lean` | What the fields of an `XXHZero` are once it has taken in some bytes, `Holds`. |
| `Encode.lean` | What a block can be read as, `Fmt.Block`, and what block a compressor may write, `Enc.Valid`. `Enc.Valid.decode` proves that the latter decodes to `src`, so `Enc.Valid` needs reading only for the format's rules about the end of a block. |
| `Upstream.lean` | How to compare lz4's own specification with this one. Only the theorems in `Lz4/Upstream.lean` use it. |
| `Asm.lean` | That a Go call of an assembly function is a run of its machine code, with Go's values where the code looks for them: `decodeBlock.IsAsm`, `compressBlockChunk.IsAsm`, `hcNext16.IsAsm`, `hcNext32.IsAsm`, `ChecksumZero.IsAsm` and `update.IsAsm`. |
| `Vars.lean`, `Go.lean`, `Seq.lean` | What Go's values are, as lists and numbers. |
| `Call.lean` | Where a call finds them in memory: `FPre`, `Enc.Vars.At` and `Hc.Vars.At`. Also that a call leaves all other memory, and the registers that Go must have back, as they were, `Call.Keeps`, and what the decoder's calls of Go's `memmove` do, `Call.Moved`. |
| `XXH32.lean` | The same for `ChecksumZero` and `update`: where a call finds its arguments, `Zero.At` and `Update.At`, and what it does, `Zero.Done` and `Update.Done`. |
| `AMD64.lean`, `ARM64.lean` | An architecture's stack frame and arguments. Also three instructions that Verified Garbage lacks on x86-64: `PREFETCHW`, and Go's test of each of two feature flags. |
| `Cpu.lean` | The rules for jumps, and that a run ends. |

From `Asm.lean`, `Lz4/Go/Contracts.lean` proves the contracts of the Go functions marked `//lean:trusted`, which go2lean takes for axioms,
and what their `//lean:reads` lines say, that a call leaves `src` as it was. So nobody has to compare those comments with what is proved of
the assembly, or read the contracts between the two, in `Lz4/Contract.lean` and `Lz4/Contract/`, or the two files `proof_lean.go`.

`Call.lean` assumes that no memory the function writes overlaps anything else that it is given, so `dst` overlaps neither `src` nor the
dictionary, that one load may read from both if `dst` comes right after the dictionary, and that addresses are ones that an operating system
gives a program: `dst` is not in the first 32 bytes, and `src`, `dst` and the dictionary end below 2^48. `XXH32.lean` assumes only that
`input` ends below 2^48, and `Asm.lean` also that `input` does not overlap the hash itself, or the place of the result. The bound of 2^48 does
not hold for memory from C that has tagged addresses, as on arm64 Android.

These have to be true too, and are not ours or not in Lean:

- What the instructions do: the models of x86-64 and arm64 in [pyca/verified-garbage](https://github.com/pyca/verified-garbage).
- That the Go code does what go2lean's model of it says. `check.py` fetches go2lean from a fork that has changes on their way to go2lean.
- That the CPU has AVX2 or `PREFETCHW` when `cpuHasAVX2` or `cpuHasPrefetchW`, in `internal/lz4block/cpu_amd64.s`, says so.
- That nothing else, such as another goroutine, changes the buffers or the compressor during a call.

go2lean's model has no addresses, so where Go's objects are, and that nothing overlaps what the assembly writes, is not proved of the
Go code. It is also up to the callers of the package. Tests and fuzzers with the `lz4contract` build tag check it, in
`internal/lz4block/contract_check.go`, but only on the inputs that they try.

## Checking

    proofs/check/check.py

needs [elan](https://github.com/leanprover/elan) (or the Lean of `lean-toolchain`) and Go 1.24 or later. It fetches Verified Garbage's
models and go2lean (the first time only), generates the listings from the assembly and the models from the Go code, has Lean check the
proofs twice, allowing only its three standard axioms and the trusted contracts above, and compares the listings with the linked
functions. The second time is `leanchecker`, which catches a proof that a compiler option let through. Run `check.py` once before
opening the proofs in an editor, and again after changing the assembly or the Go code: the models and the listings are not in git.

## Changing the Go code

A change to the functions in the tables, or to those that they call, that breaks a contract fails `check.py`. One that keeps it can too,
if the proof in `Lz4/Go` has to follow it: repair the proof, and leave the `requires` and `ensures` lines as they are. An error that
starts with `go2lean:` is about Go that it cannot translate.

## Changing the assembly

`check.py` fails if the module has an assembly function that is neither proved nor named in its list `OTHERS`: add a proof, or a
line to that list, which says in review that the function has none.

`check.py` generates the listings of the block codec anew on each run, so it is about the assembly as it is now, and fails when a change
breaks a proof. Those of the checksum are written by hand, in the two `XXH32/Listing.lean`. Change them with the assembly: `check.py` fails
if they differ from the machine code. Repair the proofs until Lean accepts them. The statements above must stay as they are, so a change
that only makes the code faster needs no review of its correctness beyond a passing `check.py`. A change to one of the files above does.

If only one architecture's listing breaks a proof that the two share, split that proof with `cases arch`. A step that `gen.py` does
not know needs a case there, in `Machine.lean`, and in the `Vg.lean` and `Link.lean` of the architecture.

The proofs about the block codec are of steps on one small machine, `Lz4/Machine.lean`, which its four functions share on both
architectures: a step is what an instruction does, or a few that belong together, and a number has a name in place of a register. `gen.py`
prints the assembly in those steps. `Vg.lean` says which instructions each step is on an architecture, and `Link.lean` proves that they do
it on Verified Garbage's machine. So nothing about the small machine has to be trusted. The proofs about the checksum are shorter, and work
on Verified Garbage's machines directly.

| Part of `Lz4/` | About |
|---|---|
| `TCB` | What has to be trusted, as above |
| `Format`, `Frame` | Proofs that a block and a file have one reading, and that `TCB/Block.lean` and `TCB/Encode.lean` agree on it |
| `Upstream` | Proofs that lz4's own specification of a block agrees |
| `Contract` | What the proofs about the assembly promise those about the Go code, in memory and in Go's terms |
| `Go` | The proofs about the Go code, and those that join the two. `DecodeGo`, `FastGo` and `HCGo`, and the files named after them, are about the decoder, `Fast` and HC with no assembly, `Hash` and `HashGo` about `internal/xxh32`, and `Parser`, `Descriptor`, `Reader`, `Header` and `Writer` about `internal/lz4stream` |
| `Machine`, `Memory`, `Link` | The small machine, how memory holds its state, and how a proof on it becomes one on another machine |
| `Decode`, `Fast`, `HC` | The proofs about `decodeBlock`, `compressBlockChunk`, and `hcNext16` and `hcNext32`, each for both architectures |
| `XXH32` | Facts about xxHash-32, of data that comes in parts too, that `Go` and `AMD64/XXH32` and `ARM64/XXH32` use. Those two have its listing and theorems for each architecture |
| `AMD64`, `ARM64` | `Vg.lean` and `Link.lean`, and for each function the listing `Code.lean`, which is not in git, and `Theorem.lean`, which has the theorems of the table at the top |
