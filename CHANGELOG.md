# Changelog

Notable changes to `github.com/pierrec/lz4/v4`, newest first. Entries before
v4.1.34 were reconstructed from the git history; numbers are pull requests or
issues in this repository.

## v4.2.1

This is the first release whose block decoder, `Fast` and `Level1` to `Level9`
block compressors and xxHash checksum are formally proved correct, from their Go
code down to the amd64 and arm64 assembly. So are the pure Go versions for other
64-bit systems, and the rules by which `Reader` accepts a stream. "Verification"
below says what that leaves out.

Faster compression and decoding on amd64 and arm64, and fixes for streams that
fail or continue after an error, for garbage collection during `Fast`
compression, and for 32-bit arm. The compressed output of `Level1` to `Level9` and
of some `CCompat` levels changes; that of `Fast` does not.

### Changed

- Decoding is faster on amd64 and arm64: 13% on a Neoverse V3 and 9% on Sapphire
  Rapids for frames from this package's `Writer`, and 18 to 19% on both for
  frames with linked 64 KiB blocks, such as `lz4 -BD -B4` writes (geometric means
  on 18 real files). Long runs of a short repeated pattern decode 1 to 2% slower
  on the V3 (#356).
- `Fast` compresses faster on amd64 and arm64: 64 KiB blocks by 2.9% on a
  Neoverse V3 and 4.3% on Sapphire Rapids (#357), and with the `Writer`'s default
  4 MiB blocks by a further 7.0% and 6.1%, or 5.7% and 5.0% with 256 KiB blocks
  (#358). These are geometric means on 18 real files, for the second change also
  with random data. In blocks of 4 KiB to 256 KiB, a few files compress 1 to 2%
  slower than before the second change.
- `Level1` to `Level9` compress faster, and most data smaller, by looking for a
  longer match that overlaps the one just found instead of comparing hundreds or
  thousands of candidates. **Their compressed output changes.** With 4 MiB blocks
  they are 74 to 84% faster on a Neoverse V3 and on Sapphire Rapids, and the
  output is 0.7% (`Level1`) to 1.9% (`Level9`) smaller; with 64 KiB blocks, 29 to
  36% faster and 0.8 to 1.6% smaller (geometric means on 18 real files) (#360).
- Data with only a few distinct byte values compresses worse at `Level1` to
  `Level9`. The E. coli genome, in FASTA format and 4 MiB blocks, grows by 34% at
  `Level1` and 26% at `Level9`, and `Fast` now compresses it more than either.
  For such data, set `CompressorHC.Level` to 511, which compresses like `Level1`
  did, or use `CCompatLevel9` in a `Writer`, which is slower and does not take a
  dictionary.
- `CompressorHC` with `Level` 0 means `Level9`; it used to search without a
  maximum depth. A `Level` below `Level1` is still a maximum search depth, but
  most data compresses 2 to 10% slower with one than before.
- `CompressorHC` compresses sources of up to 768 bytes faster: 100 bytes in 74 to
  88% less time, and 768 bytes in 7 to 41% less. It clears only the part of its
  hash table that they used. The output does not depend on this (#369).
- `CompressorCCompat` and `CompressorCCompatHC` write what version 1.12.0 of the C
  library writes, rather than 1.10.0. **Their compressed output changes**, except
  at `CCompatLevel3` to `CCompatLevel8`, where no test input changed. Sizes change
  by less than 0.5% on the test inputs. `CCompatLevel12` takes about 12% less time
  in 64 KiB blocks; `CCompatFast` takes 1.4 to 3.2% more in 4 MiB blocks, and 12%
  more for the worst file (#370).
- `Reader` reads frames with linked blocks of 64 KiB, such as `lz4 -BD -B4`
  writes, in a further 12 to 15% less time, and of 256 KiB in 2 to 6% less. On
  Zen 4, decoding other blocks takes about 1% longer on average, and over 2% longer
  for some files (#366).
- `ConcurrencyOption` now also applies to reading frames with linked blocks of 64
  and 256 KiB, which takes 31 to 42% less time than before, with the previous
  change. Any number above 1 has the same effect on them. `Reader` then reads
  ahead from its source, as it does for independent blocks. **If you stop reading
  such a frame before its end, call `Reset`**, with `nil` if you have no other
  source, or its goroutines and buffers are never released. This was already so
  for independent blocks, but not for linked ones; the docs now say it (#367,
  #372).
- `Reader` and `Writer` take buffers that fit the data, rather than whole blocks,
  4 MiB by default. A new `Reader` takes 13 to 21 µs for a frame of 1 KiB instead
  of 260 to 485 µs. Reading a frame of 100 bytes with `io.ReadAll` can take a few
  percent longer (#368).
- `Reader` copies its dictionary only for frames with linked blocks, rather than
  twice for every frame, and keeps only the last 64 KiB of it, all that a match
  can refer to. Reading a 500-byte frame with a 64 KiB dictionary takes 0.46 µs
  instead of 3.76 µs on a Neoverse N1 (#347).
- `CompressingReader` returns its input buffer, 4 MiB by default, to the pool at
  the end of the stream or on `Reset`, instead of leaving it to the garbage
  collector (#347).

### Fixed

- `Reader.Read` returns the data of one block, as `io.Reader` recommends, rather
  than reading on until it has filled its buffer. It blocked when a peer called
  `Writer.Flush` and kept the connection open. **If your code relies on `Read`
  to fill the buffer, use `io.ReadFull`.** `io.EOF` now comes from the `Read`
  after the one that returns the last data, not with it (#354).
- With `LegacyOption` and concurrency, the block that `Writer` starts after a
  `Flush` holds up to 8 MiB, like the others. It held only as much as
  `BlockSizeOption` says. **The compressed output of such a `Writer` changes**,
  and decodes to the same data (#368).
- `Reader` decodes each block of a legacy frame on its own, as the format
  requires. A damaged block could copy data from the block before it, or from
  the dictionary, and decode to wrong data without an error; legacy frames have
  no checksum that would catch it. `Reader` now returns
  `ErrInvalidSourceShortBuffer`. It still reads the uncompressed legacy blocks
  that `Writer` wrote before v4.1.15 (#384).
- `Reader.Size` returns 0 if the size that a frame declares does not fit in an
  `int`. It could return a negative number (#384).
- `Reader` and `Writer` no longer take buffers for whole 8 MiB blocks for a
  short legacy frame: 128 KiB instead of 16 MiB in `Reader`. Reading legacy
  frames with a reused `Reader` can take up to 10% longer (#384).
- Compressing with `Fast` no longer delays garbage collection until the block is
  finished. Go cannot preempt assembly, so since v4.2.0 stopping the world took a
  median of 4 to 10 ms with 4 MiB blocks; the compressor now returns to Go every
  64 KiB, and it takes about 0.1 ms. On its own, this makes `Fast` about 1%
  faster than v4.2.0 on a Neoverse N1, 1% slower on a V3 and 0.4% slower on
  Granite Rapids (#349).
- `Writer` with concurrency returns an error from its destination on the next
  `Write`, `ReadFrom` or `Flush` after the failure, and on all later ones until
  `Reset`. They went on accepting data, and only `Close` returned the error
  (#355).
- `Writer.Close` waits for the blocks being compressed concurrently after an
  error, and so does `Reset` without `Close`. A goroutine could go on writing to
  the destination after `Close` returned, and was never stopped (#345).
- `Reader.WriteTo`, which `io.Copy` uses, returns no error after `Read` has
  reached the end of the stream. It returned `io.EOF` (#345).
- `Reader` keeps the concurrency from `ConcurrencyOption` after a frame with
  linked blocks. It read every later frame without concurrency, even after
  `Reset` (#345).
- The arm block decoder handles destinations that span the address
  `0x80000000`. It compared addresses as signed numbers, so it could return
  wrong data without an error, or crash (#346).

### Verification

- Machine-checked proofs in Lean cover the amd64 and arm64 assembly for blocks and
  for xxHash, for every input. The decoder writes what a block decodes to, or
  returns an error. What `Fast` writes decodes to its input, and every match that
  the search for `Level1` to `Level9` finds is a true copy. The checksum is the
  xxHash-32 of its input. None of them reads or writes outside the memory it is
  given. CI checks the proofs on every change to that code (#353, #356, #357,
  #358, #360, #362, #366, #369, #387).
- The Go code around that assembly is proved too, from the source that ships, for
  decoding, `Fast` and `Level1` to `Level9`: a block that the compressors return
  decodes to its input (#363, #364), also with a dictionary (#393, #399). They
  leave `src` and the dictionary as they were, also when they fail (#374). So is
  the Go code that computes a checksum over data that arrives in parts (#392). CI
  also checks that every amd64 and arm64 system builds this Go code (#371).
- The pure Go versions that replace the assembly on other 64-bit systems, and with
  the `purego` tag, are proved to meet the same requirements: xxHash (#401), `Fast`
  (#406), the search for `Level1` to `Level9` (#407) and the decoder (#408). With
  `noasm` alone on amd64 and arm64, this holds for xxHash and the decoder only.
- The proofs use this repository's definition of what a block decodes to. The lz4
  project has published its own in Lean, and the two are proved to agree, apart
  from the rules for the end of a block: `UncompressBlock` does not enforce them,
  and also accepts a block that stops right after a match (#405).
- The code that says what the bytes of a stream are, and the code that writes a
  frame's header, are proved as well. `Reader` accepts only valid streams, by a
  definition slightly wider than the format's, and returns what they hold (#395).
  It gives back what `Writer` was given, at every level but the `CCompat` ones
  (#399, #400). The methods with which the options set the fields of the header
  are proved too (#404, #410). **These results trust the rest of `Reader` and
  `Writer`** to do what the proofs say it does: their I/O, goroutines, buffers and
  choice of dictionary, and that the options do nothing else to the header.
- CI also checks, in tests and fuzzers on amd64 and arm64, what the proofs assume
  of the calls into the assembly but do not prove, such as that buffers do not
  overlap (#361). That covers only the inputs that they try.
- These are tested but not proved: the rest of `Reader` and `Writer`; the
  package's functions `CompressBlock`, `CompressBlockHC` and
  `CompressBlockWithDict`, which take a compressor from a pool and call its
  method, which is proved; the `CCompat` levels, which are compared with the C
  library's output; `Fast` and `Level1` to `Level9` with `noasm` alone on amd64
  and arm64; and all code on 32-bit systems.
  `proofs/README.md` lists what the proofs cover and what they assume.
- The proofs assume that `dst` does not overlap `src` or the dictionary, and the
  block functions and methods now say so. This was always a requirement, but was
  not written down (#353).

### `lz4c`

This ships in the `cmd/lz4c` release that follows this tag.

- `lz4c compress -bench` counts all of the output. It left out the last block and
  any still being compressed, and could report a 1.5 MB file as 7 bytes (#348).

## v4.2.0

The `Fast` and `Level1` to `Level9` compressors are now assembly at their core
on amd64 and arm64, and the decoders are rewritten. Each is generated for both
architectures from one [avo](https://github.com/honeycombio/avo) program.
The API and the compressed output do not change. On a Neoverse N1, compared
with v4.1.35 on 18 real files in blocks of 64 KiB and 4 MiB, `Fast` compresses
37% faster, `Level1` and `Level9` 15%, and decoding is 10% faster (geometric
means).

### Changed

- The `Fast` compressor's main loop is now assembly on amd64 and arm64. On a
  Neoverse N1 it is 29% faster in 64 KiB blocks and 46% in 4 MiB blocks; one
  file that barely compresses, `x-ray` of the Silesia corpus, is 2% slower in
  4 MiB blocks. The second of its two changes was also measured on amd64,
  where it alone is worth 6% on Granite Rapids and 9% on Zen 4. `Fast` with a
  dictionary and the C-compatible levels still use Go code (#330, #341).
- The match finder of `Level1` to `Level9` is now assembly on amd64 and arm64.
  In 64 KiB blocks they are 8% to 17% faster on Neoverse cores and 12% to 13%
  on Sapphire Rapids and Zen 4; in 4 MiB blocks, 7% to 13%, 30% and 23%. The
  portable code, used by `nounsafe`, `purego` and other architectures, is about
  2% slower (#333).
- The block decoders copy short literals and matches at a fixed size rather
  than in a loop, and store short repeating patterns from registers. Decoding
  is 10% faster on a Neoverse N1 and about 14% on V1 and V3, 7% on Sapphire
  Rapids and 2% on Zen 4, where 5 of 72 cases are 2% to 5% slower. Some long
  runs that repeat every 3, 7, 31 or 64 bytes decode more slowly (#334, #335).
- The `noasm` build tag no longer avoids `unsafe` loads on amd64 and arm64. Use
  `nounsafe` or `purego` for that (#333).
- The arm64 block encoder, decoder and HC match finder are generated with avo
  v0.7.3, which drops 36 register copies from their assembly. Behaviour and
  output are the same, and the code is not measured to be faster (#343).

### Fixed

- `Writer.ReadFrom` and `CompressingReader` return an error from the source
  rather than ending the frame. A source that failed with
  `io.ErrUnexpectedEOF`, as a truncated gzip, flate or lz4 stream does, gave a
  valid frame that silently lacked the rest of its data, including through
  `io.Copy`; an error returned with a full block was dropped (#327).
- `CompressingReader.Read` keeps returning the error that ended the stream,
  `io.EOF` after a complete read, instead of `"This reader is done"`. When the
  source fails, it also returns the compressed bytes it had already written
  into the caller's buffer, which it dropped before, so the output up to the
  failure can be decoded (#340).
- `Writer` returns `io.ErrShortWrite` when its destination accepts fewer bytes
  than a write gives it without an error, instead of writing a truncated frame
  as if it had succeeded. `Reader.WriteTo` does too, instead of reporting a
  successful copy of a truncated stream (#331).
- `Reader.Read` returns `io.EOF` after `WriteTo`, which `io.Copy` uses, has
  read all of a legacy frame. It returned 0 bytes and no error forever, so a
  caller that read until the end never finished (#329).
- `UncompressBlock` and `UncompressBlockWithDict` return
  `ErrInvalidSourceShortBuffer` for a nil destination on amd64 if the block is
  not empty, as elsewhere, instead of crashing with a segmentation fault on most
  blocks (#336, #337).
- `Reader` ends a legacy frame at the magic number of a standard or skippable
  frame, as the format requires, and goes on to read that frame. It returned
  `ErrOptionInvalidBlockSize` (#339).
- `Reader` and `ValidFrameHeader` skip only the 16 magic numbers that the format
  reserves for skippable frames, `0x184D2A50` to `0x184D2A5F`, and reject the
  rest of `0x184D2A00` to `0x184D2AFF` as invalid frames (#339).
- The block decoders ignore the match length bits of a block's last token, as
  the format requires, instead of rejecting the block when they are not zero.
  Compliant encoders leave them zero (#328, #332).

## v4.1.35

### Added

- The package documentation and README describe dictionaries and how to build
  one, with examples for `CompressBlockWithDict` and `DictionaryOption`.
  In CI, the `lz4` command and this package decode each other's frames
  compressed with a dictionary; a fuzzer in `bench` checks blocks against
  liblz4 (#310).
- Compression with a dictionary supports the HC levels: `DictionaryOption`
  works with `Fast` and `Level1` to `Level9`, and `CompressorHC` gains
  `CompressBlockWithDict`. Compressing pg1661.txt after its first 64 KiB, in
  64 KiB blocks with those 64 KiB as the dictionary, `Level9` output shrinks
  from 52.0% to 45.3% of the input (#313).
- `DictionaryIDOption` sets the ID of the dictionary: `Writer` and
  `CompressingReader` write it in the frame descriptor, as the C library does
  when its `dictID` preference is set, and a `Reader` refuses a frame with
  another ID with `ErrInvalidFrameDescriptor`, as decoding with the wrong
  dictionary produces garbage that only a content checksum would catch.
  `Writer` and `CompressingReader` return `ErrOptionNotApplicable` for an ID
  without a dictionary (#314, #319).
- `CompressorCCompatHC` and the levels `CCompatLevel2` to `CCompatLevel12`
  port the C library's `LZ4_compress_HC` and produce the same blocks at each
  of its levels: level 2 (`lz4mid`), the hash chain with lookahead of levels
  3 to 9, and the optimal parser of levels 10 to 12. Unlike `Level1` to
  `Level9`, which differ in search depth only and give almost the same
  output, they trade speed for ratio as C's levels do. Set
  `CompressorCCompatHC.Level` to one of them; it refuses `Level1` to
  `Level9`. In `CompressorHC.Level`, they would be search depths of 2 to 12
  (#219, #312, #320).
- `LICENSE-lz4` holds the BSD 2-Clause License of the C library, whose code
  `CompressorCCompat` and `CompressorCCompatHC` port; the ported files and the
  README name it. Programs distributed in binary form should reproduce it
  with this package's license (#312).

### Changed

- A dictionary no longer turns off concurrency. `Writer` compresses blocks
  with a dictionary concurrently, writing the same frame as without
  concurrency, and `Reader` decodes independent blocks with one concurrently.
  With `ConcurrencyOption` above 1, a `Writer` with a dictionary now behaves
  as one without: it calls the `OnBlockDoneOption` handler from several
  goroutines, so the handler must be safe for concurrent use, and it reports
  an error from the destination at `Close` rather than at the `Write` that
  produced the block (#311).
- `CompressionLevelOption` accepts 2 to 12, as `CCompatLevel2` to
  `CCompatLevel12`; `CompressionLevel(2)` to `CompressionLevel(12)` failed
  with `ErrOptionInvalidCompressionLevel`, and now select the C library's
  levels, which are slower at the top: level 12 is its optimal parser (#312).
- `Reader` decodes frames with linked blocks, such as `lz4 -BD` writes, without
  allocating: it keeps the last 64 KiB of output instead of copying every block
  into a new buffer. Decoding the Silesia corpus is about 30% faster from
  64 KiB blocks and 13% faster from 4 MiB blocks on a Zen 3 core (#308).
- The amd64 block decoder does less work for short sequences. Decoding the
  Silesia corpus takes 5-6% less time on an Intel Xeon 6975P-C (Granite
  Rapids) and 2-4% less on a Zen 3 core (#322, #323).

### Fixed

- `Writer` and `CompressingReader` keep the size from `SizeOption` when they
  reset, as they keep the other options. They kept the size flag but cleared
  the size, which broke three common uses: a later `Apply` call, which resets
  first; `Reset` after `Apply`, as after `NewWriter(nil)`; and a second frame.
  `Close` failed with `ErrInvalidContentSize`; before v4.1.31, such frames were
  written with a content size of 0 (#317).
- `Reader` treats a declared content size of 0 as unknown, as the C library
  does, so it reads those frames again; since v4.1.31 it rejected them with
  `ErrInvalidContentSize` (#317).
- `Reader` with `DictionaryOption` decodes frames whose descriptor holds a
  dictionary ID, as the C library writes when its `dictID` preference is set;
  it rejected them with `ErrInvalidFrameDescriptor` even with the right
  dictionary. Without a dictionary it still rejects them, and
  `ValidFrameHeader` now accepts such headers (#314).
- `Writer` fails after a failed `Flush` until `Reset`, as after a failed
  `Write`. Without concurrency, a later `Write` succeeded and `Close` wrote
  the block again, which corrupts the frame if the destination took part of
  it, and returned nil if that write succeeded. `Flush` and `Close` on a
  zero-value `Writer` return `ErrInternalUnhandledState`; `Close` panicked
  (#321).
- A `Writer` at `CCompatFast` or a `CCompatLevel` stores a block raw unless it
  compresses to less than its size, as the C library's frame encoder does. A
  block that compressed to exactly its size was written compressed, so such
  frames could differ from the `lz4` command's; at `CCompatFast` since
  v4.1.31 (#324).
- The amd64 block decoder assembles again for dynamic linking
  (`-buildmode=plugin` and `-buildmode=shared` on linux/amd64); since v4.1.32
  the build failed with `R15 is clobbered by a global variable access`. CI now
  builds the module with `-dynlink` (#305).

### `lz4c`

These ship in `cmd/lz4c` v1.1.0, which follows this tag.

- `compress -D file` compresses with a dictionary, and `uncompress -D file`
  decompresses with it, as with the C `lz4` command. `-D` works with `-l 0`
  to `-l 9`; with `-ccompat` it fails, as the C-compatible levels take no
  dictionary (#315, #324).
- `compress -ccompat -l N` compresses each block as the C `lz4` tool does at
  level N, from 1 to 12 (`CCompatFast` and `CCompatLevel2` to
  `CCompatLevel12`). Without `-ccompat`, `-l` is unchanged (#316).
- `lz4c` requires Go 1.27; the library still requires Go 1.22. CI runs its
  tests, and tests the library on Go 1.22 and with the `nounsafe` tag (#309).
- The help for `compress -sc` said that it disables the stream checksum; the
  flag has always enabled it, and the help now says so. Without `-sc`, frames
  still have no stream checksum (#302).

### Internal

- A `cmd/lz4c/BUMP` file containing `minor` makes the next `lz4c` release a
  minor version rather than a patch, and the release commit deletes it;
  `cmd/lz4c/release.sh -next` prints the version the next release will tag
  (#325).

## v4.1.34

### Retracted

- v4.1.23 through v4.1.29: `Reader.WriteTo`, which `io.Copy` uses, silently
  drops data after a partial `Read`; fixed in v4.1.30. v4.1.26 also leaves the
  frame unfinished when `io.Copy` into a `Writer` reads an empty or whole-block
  source; fixed in v4.1.27 (#295).

### Added

- `DictionaryOption` sets a preset dictionary for `Writer`, `CompressingReader`
  and `Reader`, and `CompressBlockWithDict`, as a function and a `Compressor`
  method, compresses a block with one. Compressing with a dictionary supports
  only the `Fast` level and non-legacy frames, uses the last 64 KiB of the
  dictionary, and turns off concurrency. Frames do not record a dictionary ID,
  so the reader needs the same dictionary (#286).

### Fixed

- `Writer.ReadFrom`, which `io.Copy` and `io.CopyN` use, works after `Write` or
  an earlier `ReadFrom`; it failed with `unhandled state[writeState]`. Like
  `Write`, it now keeps a partial block buffered until the next call, `Flush`
  or `Close`, so repeated `io.CopyN` calls produce the same frame as `Write`
  instead of one short block per call. Its byte count includes a partial read
  that ends in an error (#300).
- With concurrency, `Reader.Read` and `Reader.WriteTo` no longer return while
  the read-ahead is still reading the source, and `Reader.Reset` and `WriteTo`
  after a failed write wait until the read-ahead has stopped using the source,
  so the caller may reuse it (#292).
- Concurrent `Reader.WriteTo` recycles its block buffers, including after a
  decode error (#290).

### Changed

- The `purego` build tag now implies `noasm`: `purego` builds on amd64, arm64
  and arm no longer use the assembly decoders and xxHash32 kernels (#283).

### `lz4c`

These ship in `cmd/lz4c` v1.0.1, which follows this tag. `cmd/lz4c` v1.0.0,
the first tagged `lz4c` release, builds against v4.1.33.

- `-l` now sets the compression level; it was always `Fast`. Levels above 9 are
  rejected instead of silently falling back to `Fast` (#285).
- Errors go to stderr with exit status 1, instead of to stdout with status 0
  (#288).
- `compress` and `uncompress` refuse an output that is the input file, which
  they used to destroy, and truncate an existing output before writing it, so
  no stale tail of a longer earlier file remains. Replacing an existing output
  can therefore be slower; an error can still leave an empty or partial output
  (#297).
- `compress` with several files no longer fails on every file after the first
  with `cannot apply options on closed or in error object` (#299).

### Internal

- The amd64 and arm64 block decoders are generated by `internal/lz4block/_gen`
  (#282).
- `FuzzFrameRoundTrip` covers multi-block frames, `ReadFrom`, `Flush` and
  `OnBlockDone` (#284).
- CI tags the next `lz4c` release when `lz4` is tagged (#281).

## v4.1.33 (2026-10-02)

- `Writer` reports each block to `OnBlockDone` once, before `Close` returns;
  `ReadFrom` used to report twice (#274).
- Legacy frames use buffers sized to the compress bound. Incompressible 8 MB
  blocks no longer produce headers that `lz4` and the Linux kernel stop at, and
  `Reader` accepts the larger blocks `lz4 -l` writes (#276).
- `lz4c` can be installed with `go install`; its module path is now
  `github.com/pierrec/lz4/cmd/lz4c` (#275).
- The `appengine` build tag is gone; use `noasm` or `purego`. `lz4c` requires
  Go 1.22, like the library (#273).
- CI checks the `Writer`'s output with the `lz4` command, and test data records
  its origin and licence (#276, #277).

## v4.1.32 (2026-10-02)

This tag points at commits that never reached the `v4` branch, so `v4`'s history
does not pass through it. They were rebased onto `v4` for v4.1.33 after #273
landed: four cleanups carried over unchanged, and #273 superseded the tag's
`go fix` and `lz4c` `go mod tidy` commits.

- amd64: long overlapping matches are copied with AVX2 when available (#269).
- arm64: long overlapping matches are copied 64 bytes at a time through NEON
  (#268).
- CI tests on the Silesia corpus, the C-compatible compressor is fuzzed against
  C, and the repository gains `AGENTS.md` (#267, #270, #271).
- Repository cleanup, including a committed test binary (#266).

## v4.1.31 (2026-09-27)

This release requires Go 1.22, and `Reader` is stricter about invalid frames.

### Added

- `CCompatFast` and `CompressorCCompat`, a port of `LZ4_compress_fast` whose
  output matches lz4 1.10.0 (#262).
- `ErrInvalidFrameDescriptor` and `ErrInvalidContentSize`.

### Fixed

- `Reader` rejects frames it used to accept: frames truncated at a block
  boundary, before the end mark or content checksum, or right after the
  descriptor; invalid descriptor version or reserved bits; frames with a
  dictionary ID; content that differs from the declared size; and oversized
  blocks read directly into a large buffer (#260).
- A legacy block whose compressed size equals the bytes decoded so far no
  longer ends the stream early (#260).
- `Reader.WriteTo` on an empty source returns nil instead of `io.EOF` (#260).
- `Writer` fails a frame whose data differs from `SizeOption` and rejects
  `Block8Mb` outside legacy frames (#260).
- `CompressorHC.CompressBlock` no longer writes past `len(dst)` when `dst` is
  too short (#260).
- `Reader.WriteTo` no longer stops silently at a later frame with a larger
  block size or without concurrency (#258).

### Performance

- amd64 and arm64 decoders handle long copies faster, and on arm64 dictionary
  copies use 16-byte moves. xxHash32 gains amd64 assembly and pinned loop
  alignment (#265).
- `Compressor` loads without bounds checks on amd64 and arm64; output is
  unchanged (#263).
- `CompressorHC` uses smaller tables and handles single-byte runs in bulk;
  output is unchanged (#259).

### Internal

- Compression benchmarks, golden output digests and comparisons with C (#264).
- Native Go fuzzers replace the go-fuzz harness, with a CI smoke test (#260).

## v4.1.30 (2026-09-15)

- Added `ErrWriterClosed`. `Writer.Close` now closes the `Writer`: a second
  `Close` used to corrupt the stream, and a `Write` after `Close` looped
  forever (#255).
- A block checksum of zero is now written; it used to be skipped (#255).
- Legacy frames no longer leak into the descriptor, which broke later frames
  and wrote block checksums into legacy frames (#255).
- With concurrency, `Reset` after `Close` no longer blocks forever, and `Reset`
  no longer leaks goroutines and buffers from an abandoned read (#255).
- `Reader.WriteTo` writes the remainder of a partly read block (#251).
- Concurrent `Writer.Flush` no longer reuses a buffer still in use (#254).
- `Reader` no longer returns garbage for zero-size frames (#231).
- Non-concurrent `Reader` and `Writer` reuse the frame data block across `Reset`
  (#256).
- amd64 match copies are inlined with splat and tile stores for overlapping
  matches; arm64 has a shorter shortcut path and a prefill for offsets 17 to 31
  (#252).
- CI adds Go 1.27 and drops Go 1.24 (#253).

## v4.1.29 (2026-08-18)

- `XXHZero.Sum32` picks its path from the full length, so content checksums are
  correct for inputs whose length is near a multiple of 4 GiB (#250).
- arm64: match copies tuned for Neoverse cores (#248).

## v4.1.28 (2026-08-05)

- arm64: fast match copy for offsets 3 to 7 (#246).
- xxHash32 gains arm64 assembly (#247).

## v4.1.27 (2026-05-31)

- `Writer.ReadFrom` returns nil instead of `io.EOF` when the source is a whole
  number of blocks, which broke `io.Copy` (#245).
- arm64: fast paths for the decoder's shortcut, short-offset matches and long
  non-overlapping copies (#243).
- CI tests Go 1.24 to 1.26 (#244).

## v4.1.26 (2026-03-06)

- `Reader` no longer copies stale data for a zero-length block, `Writer.Reset`
  returns its buffer to the pool, and `Writer.ReadFrom` skips zero-byte reads
  (#240).

## v4.1.25 (2026-01-17)

- `Reader` returns a bare `io.EOF`, not a wrapped one (#239).

## v4.1.24 (2026-01-16)

- Returning an empty buffer to the block pool no longer panics, and the broken
  tests are fixed (#238).

## v4.1.23 (2025-05-10)

- `Reader` continues into frames concatenated after the first (#229).
- `Reader.WriteTo` works on a `Reader` that has already started (#227).
- `Reader` resets the frame at EOF to release its block buffer (#220).
- Faster `noasm` decoder (#226) and fewer allocations in the block pool (#228).
- Replaced deprecated functions (#230); added CLI benchmarks (#225).

## v4.1.22 (2024-12-12)

- Block checksums are computed on the block, not its source (#223).

## v4.1.21 (2024-01-08)

v4.1.20 is the same commit.

- Added `CompressingReader`, an `io.ReadCloser` that compresses a source (#211).
- Reverted the legacy `Writer` change from v4.1.15, which broke the tests (#216).
- `lz4c` go.mod updated (#214); README install command fixed (#213).

## v4.1.19 (2023-12-07)

- `Writer.Flush` initializes the `Writer`, so that empty input gives a valid
  frame (#212).

## v4.1.18 (2023-06-14)

- arm64: restored the decoder's `copyMatchTry4` path (#207).
- Dependencies updated.

## v4.1.17 (2022-09-27)

- Reverted hashing five bytes instead of six from v4.1.9, which did not reliably
  shrink output and slowed decompression (#197).

## v4.1.16 (2022-09-10)

- Fixed spurious "buffer too short" errors when decoding (#189, #191), restored
  from an earlier fix in a form that keeps #167 fixed (#193).

## v4.1.15 (2022-06-15)

- `Writer.ReadFrom` no longer closes the `Writer` (#184).
- `Writer.Flush` no longer changes state, so `Write` can follow it (#188, #170).
- Decoders detect a match with no room for its offset, and amd64 handles zero
  offsets in the shortcut (#172).
- The portable decoder reports an output buffer that is too short (#167), and the
  portable encoder's off-by-one bound checks are fixed.
- Legacy `Writer` fix for large input (#156).
- Faster table reset (#169), and a fix for an amd64 decoder performance
  regression (#168); arm64 decoder cleanups (#166, #172).
- `Reader.Reset` documentation fixed (#179).

## v4.1.14 (2022-02-07)

- The portable decoder accepts the inputs the assembly decoders accept, so
  `UncompressBlock` agrees across platforms (#160, #165).
- The amd64 decoder handles an empty buffer (#163, #165).

## v4.1.13 (2022-02-05)

- amd64: literals of up to 48 bytes are copied through XMM registers (#161).
- arm64: short literal copies (#162).
- Simpler portable decoder (#159); example uses `CompressBlockBound` (#158).

## v4.1.12 (2021-12-02)

- `Writer.Apply` no longer resets away the options it just set, such as
  `SizeOption` (#155).

## v4.1.11 (2021-11-11)

- Legacy frames use 8 MB blocks, as the format requires (#150).

## v4.1.10 (2021-11-03)

- Added `ValidFrameHeader` (#147).
- arm64 decoder optimizations (#146).

## v4.1.9 (2021-10-20)

- arm64 assembly decoder (#143).
- Overflow checks on literal and match lengths, and a stricter amd64 bounds check
  (#135, #138, #139, #140).
- amd64 decoder restores R14 and R15 after every `memmove` call, as Go 1.17
  requires (#136, #137).
- amd64 shortcut re-enabled and length reading shortened (#131, #133).
- arm decoder handles preset dictionaries and is shorter (#129, #132).
- The compressor hashes five bytes instead of six (#130).

## v4.1.8 (2021-06-21)

- Fixed an out-of-bounds write in `CompressBlock` (#128).

## v4.1.7 (2021-05-20)

- A malformed block no longer deadlocks a concurrent `Reader` (#126).

## v4.1.6 (2021-04-11)

- Concurrent `Writer` copies its input buffer (#123).

## v4.1.5 (2021-04-11)

- `Reader` decompresses linked blocks (#121).
- On arm, blocks with a dictionary use the portable Go code (#122).

## v4.1.4 (2021-03-20)

- Fixed an out-of-bounds read and panic in `CompressBlock` (#116, #119).
- Less stack spilling around `memmove` calls (#120).

## v4.1.3 (2021-01-04)

- Fixed a leak from the frame data block pool (#113).

## v4.1.2 (2020-12-16)

- A concurrent `Reader` reads to the end of the stream (#111).
- Fixed an out-of-bounds write in `UncompressBlock`, and added a fuzz test
  (#105).
- Faster `uint16` loads in the portable decoder (#104); simpler arm decoder
  (#103).
- CI moved to GitHub Actions, with tests fixed on Windows and documentation
  updated for v4 (#108, #109, #110).

## v4.1.1 (2020-11-04)

- `Reader` supports concurrency, including `WriteTo`.

## v4.1.0 (2020-11-01)

- Legacy format support in `Reader` and `Writer`.
- Fixed corrupted `Writer` output on binary data (#102).
- `OnBlockDoneOption` reports a missing error and a correct message.

## v4.0.3 (2020-10-02)

- arm assembly decoder and xxHash32 (#87, #88, #90, #96).
- Reworked `CompressBlock*` with smaller hash tables (#93).
- Fixed decoder corner cases (#86).
- `lz4c`'s dependencies moved to `cmd/lz4c`, leaving the library with none (#95).
- Example uses the public API (#85); documentation fixes (#94).

## v4.0.2 (2020-08-19)

- `Reader.WriteTo` returns the number of bytes written (#83).
- `ConcurrencyOption` uses all processors for n <= 0, and `Reader` returns its
  cache to the pool on `Reset`.
- amd64 decoder optimizations and unsigned indexes (#81, #84).
- Hash tables are pooled as pointers to arrays (#82); fewer accesses in xxHash32
  `Write` (#79); `readUint32` becomes a method (#80).

## v4.0.1 (2020-07-12)

- Fixed building the v4 module (#77).

## v4.0.0 (2020-05-01)

- First v4 release, under the module path `github.com/pierrec/lz4/v4`, with
  `Reader` and `Writer` configured through `Option` values passed to `Apply`.
