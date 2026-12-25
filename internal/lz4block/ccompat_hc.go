// This file is a port of lib/lz4hc.c from lz4 1.12.0,
// Copyright (C) 2011-2020, Yann Collet, under the BSD 2-Clause License in
// LICENSE-lz4 at the root of this repository.

package lz4block

import (
	"math/bits"
	"sync"
)

// Constants and names follow lz4hc.c.
const (
	mlBits         = 4                 // ML_BITS
	mlMask         = 1<<mlBits - 1     // ML_MASK
	runMask        = 1<<(8-mlBits) - 1 // RUN_MASK
	hcHashLog      = 15                // LZ4HC_HASH_LOG
	hcHashTabSize  = 1 << hcHashLog
	hcMidHashLog   = hcHashLog - 1 // LZ4MID_HASHLOG
	hcMidHashSize  = 1 << hcMidHashLog
	hcOptimalML    = mlMask - 1 + minMatch // OPTIMAL_ML
	hcOptNum       = 1 << 12               // LZ4_OPT_NUM
	hcTrailingLits = 3                     // TRAILING_LITERALS
	hcLevelDefault = 9                     // LZ4HC_CLEVEL_DEFAULT
	hcLevelMax     = 12                    // LZ4HC_CLEVEL_MAX
	hcIndexReset   = 1 << 30               // tables are cleared past 1GB of indexes
)

type hcStrategy uint8

const (
	hcMid hcStrategy = iota
	hcChain
	hcOpt
)

// hcLevels is k_clTable: the strategy, number of searches and target length
// of each level.
var hcLevels = [hcLevelMax + 1]struct {
	strat        hcStrategy
	nbSearches   int
	targetLength int
}{
	{hcMid, 2, 16},
	{hcMid, 2, 16},
	{hcMid, 2, 16},
	{hcChain, 4, 16},
	{hcChain, 8, 16},
	{hcChain, 16, 16},
	{hcChain, 32, 16},
	{hcChain, 64, 16},
	{hcChain, 128, 16},
	{hcChain, 256, 16},
	{hcOpt, 96, 64},
	{hcOpt, 512, 128},
	{hcOpt, 16384, hcOptNum},
}

// CompressorCCompatHC is a port of LZ4_compress_HC from the reference
// implementation (lz4 1.12), and produces the same output at each of its
// levels: level 2 (lz4mid) looks up one 4-byte and one 8-byte hash per
// position, levels 3 to 9 search a hash chain and look ahead at overlapping
// matches before choosing one, and levels 10 to 12 search for the cheapest
// sequence of matches (the optimal parser).
//
// Positions are indexes as in lz4hc.c. Those of a call start at least 64kiB
// past the last one of the previous call, so entries left in the tables are
// out of reach, like the zeroed tables of a fresh LZ4_streamHC_t, and the
// tables need clearing only every 1GiB of input.
type CompressorCCompatHC struct {
	// hashTable holds the latest index for each hash. lz4mid uses its two
	// halves as its 4-byte and 8-byte tables.
	hashTable [hcHashTabSize]uint32
	// chainTable holds, for each index modulo 64ki, the distance back to the
	// previous index with the same hash.
	chainTable [1 << 16]uint16
	// next is the index after the last input position of the previous call.
	next uint32
	opt  []hcOptimal // for levels 10 to 12, allocated on first use
}

type hcOptimal struct {
	price, off, mlen, litlen int32 // mlen is 1 for a literal
}

var compressorCCompatHCPool = sync.Pool{New: func() any { return new(CompressorCCompatHC) }}

// CompressBlockCCompatHC is CompressorCCompatHC.CompressBlock using a pooled
// CompressorCCompatHC.
func CompressBlockCCompatHC(src, dst []byte, level int) (int, error) {
	c := compressorCCompatHCPool.Get().(*CompressorCCompatHC)
	n, err := c.CompressBlock(src, dst, level)
	compressorCCompatHCPool.Put(c)
	return n, err
}

// CompressBlock compresses src into dst at the given level, as
// LZ4_compress_HC does: levels below 1 mean 9, and levels above 12 mean 12.
// It returns 0 if the result does not fit in dst, which cannot happen if
// len(dst) >= CompressBlockBound(len(src)).
func (c *CompressorCCompatHC) CompressBlock(src, dst []byte, level int) (int, error) {
	if level < 1 {
		level = hcLevelDefault
	} else if level > hcLevelMax {
		level = hcLevelMax
	}
	if len(src) > ccompatMaxInput {
		// Beyond what lz4hc.c accepts, and what 32-bit indexes can hold.
		return CompressBlock(src, dst)
	}
	// LZ4HC_init_internal.
	base := c.next
	if base > hcIndexReset {
		c.hashTable = [hcHashTabSize]uint32{}
		base = 0
	}
	base += 64 << 10
	c.next = base + uint32(len(src))

	if len(src) == 0 {
		if len(dst) == 0 {
			return 0, nil
		}
		dst[0] = 0
		return 1, nil
	}
	h := hcCtx{
		c:            c,
		src:          src,
		dst:          dst,
		r:            newSrcReader(src),
		base:         base,
		nextToUpdate: base,
		limited:      len(dst) < CompressBlockBound(len(src)),
	}
	p := hcLevels[level]
	switch p.strat {
	case hcMid:
		return h.compressMid(), nil
	case hcChain:
		return h.compressHashChain(p.nbSearches), nil
	}
	if c.opt == nil {
		c.opt = make([]hcOptimal, hcOptNum+hcTrailingLits)
	}
	return h.compressOptimal(p.nbSearches, p.targetLength, level), nil
}

// hcCtx is the state of one call. Positions in src are ints; indexes, as
// stored in the tables, are uint32s, base more than their positions.
type hcCtx struct {
	c            *CompressorCCompatHC
	src, dst     []byte
	r            srcReader
	base         uint32 // prefixIdx, dictLimit and lowLimit in lz4hc.c
	nextToUpdate uint32
	limited      bool // limitedOutput: check that the output fits
}

func hcHash(v uint32) uint32 { return v * 2654435761 >> (32 - hcHashLog) }

func hcMidHash4(v uint32) uint32 { return v * 2654435761 >> (32 - hcMidHashLog) }

// hcMidHash7 hashes the low 7 bytes of v.
func hcMidHash7(v uint64) uint32 { return uint32(v << 8 * 58295818150454627 >> (64 - hcMidHashLog)) }

// insert is LZ4HC_Insert: it adds the positions up to ip, excluded, to the
// hash chains.
func (h *hcCtx) insert(ip int) {
	// Locals: the stores below could otherwise alias h.
	hashTable, chainTable, src, r := &h.c.hashTable, &h.c.chainTable, h.src, h.r
	idx := h.nextToUpdate
	for p := int(idx - h.base); p < ip; p++ {
		hv := hcHash(r.load32(src, p))
		chainTable[uint16(idx)] = uint16(min(idx-hashTable[hv], distanceMax))
		hashTable[hv] = idx
		idx++
	}
	h.nextToUpdate = uint32(ip) + h.base
}

// countPattern is LZ4HC_countPattern: the number of bytes from ip, up to
// iEnd, that repeat pattern, whose period is 1, 2 or 4 bytes.
func (h *hcCtx) countPattern(ip, iEnd int, pattern uint32) int {
	start := ip
	p := uint64(pattern) | uint64(pattern)<<32
	for ip < iEnd-7 {
		if diff := h.r.load64(h.src, ip) ^ p; diff != 0 {
			return ip + bits.TrailingZeros64(diff)>>3 - start
		}
		ip += 8
	}
	for ip < iEnd && h.src[ip] == byte(p) {
		ip++
		p >>= 8
	}
	return ip - start
}

// reverseCountPattern is LZ4HC_reverseCountPattern: the number of bytes
// before ip, down to iLow, that repeat pattern.
func (h *hcCtx) reverseCountPattern(ip, iLow int, pattern uint32) int {
	start := ip
	for ip >= iLow+4 && h.r.load32(h.src, ip-4) == pattern {
		ip -= 4
	}
	for shift := 24; ip > iLow && h.src[ip-1] == byte(pattern>>shift); shift -= 8 {
		ip--
	}
	return start - ip
}

// hcPattern says when getWiderMatch measures runs of a repeated byte or pair of
// bytes, to jump over them rather than follow the chain through them.
type hcPattern int

const (
	hcPatternOff  hcPattern = iota
	hcPatternLong           // if the run at ip has at least hcPatternMin bytes
	hcPatternAll

	hcPatternMin = 24 // LZ4HC_PA_RUN_MIN
)

type hcMatch struct {
	off, len int
	back     int // <= 0
}

// getWiderMatch is LZ4HC_InsertAndGetWiderMatch without dictionaries and
// favorDecSpeed: it returns the longest match than longest found starting
// at ip, or before it down to iLowLimit, and ending by iHighLimit.
func (h *hcCtx) getWiderMatch(ip, iLowLimit, iHighLimit, longest, maxNbAttempts int, patternAnalysis hcPattern, chainSwap bool) hcMatch {
	const (
		repUntested = iota
		repNot
		repConfirmed
	)
	c, src, r := h.c, h.src, h.r
	prefixIdx := h.base
	ipIndex := uint32(ip) + prefixIdx
	lowestMatchIndex := prefixIdx
	if prefixIdx+distanceMax+1 <= ipIndex {
		lowestMatchIndex = ipIndex - distanceMax
	}
	lookBackLength := ip - iLowLimit
	nbAttempts := maxNbAttempts
	var matchChainPos uint32
	pattern := r.load32(src, ip)
	repeat := repUntested
	srcPatternLength := 0
	offset, sBack := 0, 0

	h.insert(ip)
	matchIndex := c.hashTable[hcHash(pattern)]

	// No match can be longer than maxLength, and only longer ones count.
	maxLength := iHighLimit - iLowLimit
	if longest >= maxLength {
		nbAttempts = 0
	}

	// A candidate must match the 2 bytes that end the longest match so far:
	// tail, at tailOff from the candidate.
	tail := r.load16(src, iLowLimit+longest-1)
	tailOff := longest - 1 - lookBackLength

	// Indexes are never below prefixIdx, so this omits lz4hc.c's extDict
	// cases, LZ4HC_protectDictEnd always holds, and subtracting a chain
	// distance (below 64ki) from an index (at least 64ki) cannot wrap.
	// Callers never move ip back, so every inserted index, and so every
	// candidate, precedes ip: the unchecked loads below rely on that, which
	// lz4hc.c asserts.
	//
	// LZ4_count and LZ4HC_countBack are inlined by hand: calls in this loop
	// make the compiler keep its variables on the stack.
	for matchIndex >= lowestMatchIndex && nbAttempts > 0 {
		matchLength := 0
		nbAttempts--
		matchPtr := int(matchIndex - prefixIdx)
		if r.load16(src, matchPtr+tailOff) == tail && r.load32(src, matchPtr) == pattern {
			back := 0
			if lookBackLength != 0 {
				// LZ4HC_countBack: back is minus the number of equal
				// bytes before ip and matchPtr, down to iLowLimit and 0.
				min := max(iLowLimit-ip, -matchPtr)
				for back-min > 3 {
					if v := r.load32(src, ip+back-4) ^ r.load32(src, matchPtr+back-4); v != 0 {
						back -= bits.LeadingZeros32(v) >> 3
						goto counted
					}
					back -= 4
				}
				for back > min && src[ip+back-1] == src[matchPtr+back-1] {
					back--
				}
			}
		counted:
			// LZ4_count from ip+minMatch.
			in, m := ip+minMatch, matchPtr+minMatch
			for in+8 <= iHighLimit {
				if diff := r.load64(src, m) ^ r.load64(src, in); diff != 0 {
					in += bits.TrailingZeros64(diff) >> 3
					goto found
				}
				in += 8
				m += 8
			}
			if in+4 <= iHighLimit && r.load32(src, m) == r.load32(src, in) {
				in += 4
				m += 4
			}
			if in+2 <= iHighLimit && r.load16(src, m) == r.load16(src, in) {
				in += 2
				m += 2
			}
			if in < iHighLimit && src[m] == src[in] {
				in++
			}
		found:
			matchLength = in - ip - back
			if matchLength > longest {
				longest = matchLength
				offset = int(ipIndex - matchIndex)
				sBack = back
				if longest >= maxLength {
					break
				}
				tail = r.load16(src, iLowLimit+longest-1)
				tailOff = longest - 1 - lookBackLength
			}
		}

		if chainSwap && matchLength == longest && matchIndex+uint32(longest) <= ipIndex {
			// A better match: follow the chain of whichever of its
			// positions has the farthest previous occurrence.
			const kTrigger = 4
			distanceToNextMatch := uint32(1)
			end := longest - minMatch + 1
			step := 1
			accel := 1 << kTrigger
			for pos := 0; pos < end; pos += step {
				candidateDist := uint32(c.chainTable[uint16(matchIndex+uint32(pos))])
				step = accel >> kTrigger
				accel++
				if candidateDist > distanceToNextMatch {
					distanceToNextMatch = candidateDist
					matchChainPos = uint32(pos)
					accel = 1 << kTrigger
				}
			}
			if distanceToNextMatch > 1 {
				matchIndex -= distanceToNextMatch
				continue
			}
		}

		if distNextMatch := c.chainTable[uint16(matchIndex)]; patternAnalysis != hcPatternOff && distNextMatch == 1 && matchChainPos == 0 {
			// Maybe a repeated pattern.
			matchCandidateIdx := matchIndex - 1
			if repeat == repUntested {
				if pattern&0xFFFF == pattern>>16 && pattern&0xFF == pattern>>24 {
					repeat = repConfirmed
					srcPatternLength = h.countPattern(ip+4, iHighLimit, pattern) + 4
				}
				if repeat == repUntested || patternAnalysis == hcPatternLong && srcPatternLength < hcPatternMin {
					repeat = repNot
				}
			}
			if repeat == repConfirmed && matchCandidateIdx >= lowestMatchIndex {
				matchPtr := int(matchCandidateIdx - prefixIdx)
				if r.load32(src, matchPtr) == pattern {
					forwardPatternLength := h.countPattern(matchPtr+4, iHighLimit, pattern) + 4
					backLength := h.reverseCountPattern(matchPtr, 0, pattern)
					// Go no further back than lowestMatchIndex.
					backLength = int(matchCandidateIdx - max(matchCandidateIdx-uint32(backLength), lowestMatchIndex))
					currentSegmentLength := backLength + forwardPatternLength
					if currentSegmentLength >= srcPatternLength && forwardPatternLength <= srcPatternLength {
						// The whole source pattern fits: take the position
						// where it ends with the segment.
						matchIndex = matchCandidateIdx + uint32(forwardPatternLength) - uint32(srcPatternLength)
					} else {
						// The farthest position in the segment.
						matchIndex = matchCandidateIdx - uint32(backLength)
						if lookBackLength == 0 {
							if maxML := min(currentSegmentLength, srcPatternLength); longest < maxML {
								if ipIndex-matchIndex > distanceMax {
									break
								}
								longest = maxML
								offset = int(ipIndex - matchIndex)
								if longest >= maxLength {
									break
								}
								tail = r.load16(src, iLowLimit+longest-1)
								tailOff = longest - 1 - lookBackLength
							}
							matchIndex -= uint32(c.chainTable[uint16(matchIndex)])
						}
					}
					continue
				}
			}
		}

		// Follow the current chain.
		matchIndex -= uint32(c.chainTable[uint16(matchIndex+matchChainPos)])
	}
	return hcMatch{off: offset, len: longest, back: sBack}
}

// findLongestMatch is LZ4HC_FindLongestMatch: a match from ip, or none.
func (h *hcCtx) findLongestMatch(ip, iHighLimit, nbSearches int, patternAnalysis hcPattern) hcMatch {
	m := h.getWiderMatch(ip, ip, iHighLimit, minMatch-1, nbSearches, patternAnalysis, true)
	if m.len < minMatch {
		return hcMatch{}
	}
	return m
}

// encodeSequence is LZ4HC_encodeSequence: it writes the literals from
// anchor to ip and a match, and returns the new op, or -1 if limited and
// they do not fit.
func (h *hcCtx) encodeSequence(ip, op, anchor, matchLength, offset int) int {
	dst := h.dst
	token := op
	op++
	length := ip - anchor
	if h.limited && op+length/255+length+(2+1+lastLiterals) > len(dst) {
		return -1
	}
	if length >= runMask {
		dst[token] = runMask << mlBits
		l := length - runMask
		for ; l >= 255; l -= 255 {
			dst[op] = 255
			op++
		}
		dst[op] = byte(l)
		op++
	} else {
		dst[token] = byte(length << mlBits)
	}
	op += copy(dst[op:op+length], h.src[anchor:ip])

	dst[op] = byte(offset)
	dst[op+1] = byte(offset >> 8)
	op += 2

	length = matchLength - minMatch
	if h.limited && op+length/255+(1+lastLiterals) > len(dst) {
		return -1
	}
	if length >= mlMask {
		dst[token] += mlMask
		length -= mlMask
		for ; length >= 255; length -= 255 {
			dst[op] = 255
			op++
		}
		dst[op] = byte(length)
		op++
	} else {
		dst[token] += byte(length)
	}
	return op
}

// encodeLastLiterals writes the literals from anchor to the end of src, and
// returns the size of the output, or 0 if limited and they do not fit.
func (h *hcCtx) encodeLastLiterals(op, anchor int) int {
	dst := h.dst
	lastRunSize := len(h.src) - anchor
	if h.limited && op+1+(lastRunSize+255-runMask)/255+lastRunSize > len(dst) {
		return 0
	}
	if lastRunSize >= runMask {
		dst[op] = runMask << mlBits
		op++
		acc := lastRunSize - runMask
		for ; acc >= 255; acc -= 255 {
			dst[op] = 255
			op++
		}
		dst[op] = byte(acc)
		op++
	} else {
		dst[op] = byte(lastRunSize << mlBits)
		op++
	}
	return op + copy(dst[op:], h.src[anchor:])
}

// compressMid is LZ4MID_compress, for level 2.
func (h *hcCtx) compressMid() int {
	src, r := h.src, h.r
	hash4Table := h.c.hashTable[:hcMidHashSize]
	hash8Table := h.c.hashTable[hcMidHashSize:]
	addPos8 := func(p int, idx uint32) { hash8Table[hcMidHash7(r.load64(src, p))] = idx }
	addPos4 := func(p int, idx uint32) { hash4Table[hcMidHash4(r.load32(src, p))] = idx }

	ip, anchor, op := 0, 0, 0
	mflimit := len(src) - ccompatMFLimit
	matchlimit := len(src) - lastLiterals
	prefixIdx := h.base
	ilimitIdx := uint32(len(src)-8) + prefixIdx
	var matchLength int
	var matchDistance uint32

	if len(src) < ccompatMinLength {
		return h.encodeLastLiterals(op, anchor)
	}

	// A match is only used from minMatch bytes, so its first 4 bytes are
	// compared before counting the rest: most candidates fail there. Entries
	// are never below prefixIdx: older ones are out of reach.
	for ip <= mflimit {
		ipIndex := uint32(ip) + prefixIdx
		v := r.load32(src, ip)
		h8 := hcMidHash7(r.load64(src, ip))
		pos8 := hash8Table[h8]
		hash8Table[h8] = ipIndex
		if m := int(pos8 - prefixIdx); ipIndex-pos8 <= distanceMax && r.load32(src, m) == v {
			// A long match.
			matchLength = countMatch(r, src, ip, m, matchlimit)
			matchDistance = ipIndex - pos8
		} else {
			// Search a short match.
			h4 := hcMidHash4(v)
			pos4 := hash4Table[h4]
			hash4Table[h4] = ipIndex
			m := int(pos4 - prefixIdx)
			if ipIndex-pos4 > distanceMax || r.load32(src, m) != v {
				// No match: skip faster over incompressible data.
				ip += 1 + (ip-anchor)>>9
				continue
			}
			matchLength = countMatch(r, src, ip, m, matchlimit)
			matchDistance = ipIndex - pos4
		}

		if matchLength < 8 && ip < mflimit {
			// Check ip+1 for a longer match, except at ip itself.
			h8 := hcMidHash7(r.load64(src, ip+1))
			pos8 := hash8Table[h8]
			m := int(pos8 - prefixIdx)
			if ipIndex+1-pos8 <= distanceMax && pos8 != ipIndex && r.load32(src, m) == r.load32(src, ip+1) {
				if ml := countMatch(r, src, ip+1, m, matchlimit); ml > matchLength {
					hash8Table[h8] = ipIndex + 1
					ip++
					matchLength = ml
					matchDistance = ipIndex + 1 - pos8
				}
			}
		}

		// Catch back.
		for ip > anchor && uint32(ip) > matchDistance && src[ip-1] == src[ip-int(matchDistance)-1] {
			ip--
			matchLength++
		}

		// Fill the tables with the beginning of the match.
		startIdx := uint32(ip) + prefixIdx
		addPos8(ip+1, startIdx+1)
		addPos8(ip+2, startIdx+2)
		addPos4(ip+1, startIdx+1)

		if op = h.encodeSequence(ip, op, anchor, matchLength, int(matchDistance)); op < 0 {
			return 0
		}
		ip += matchLength
		anchor = ip

		// Fill the tables with the end of the match.
		endMatchIdx := uint32(ip) + prefixIdx
		if endMatchIdx-2 < ilimitIdx {
			if ip > 5 {
				addPos8(ip-5, endMatchIdx-5)
			}
			addPos8(ip-3, endMatchIdx-3)
			addPos8(ip-2, endMatchIdx-2)
			addPos4(ip-2, endMatchIdx-2)
			addPos4(ip-1, endMatchIdx-1)
		}
	}
	return h.encodeLastLiterals(op, anchor)
}

// compressHashChain is LZ4HC_compress_hashChain, for levels 3 to 9.
func (h *hcCtx) compressHashChain(maxNbAttempts int) int {
	patternAnalysis := hcPatternOff
	if maxNbAttempts > 128 { // level 9
		patternAnalysis = hcPatternLong
	}
	ip, anchor, op := 0, 0, 0
	mflimit := len(h.src) - ccompatMFLimit
	matchlimit := len(h.src) - lastLiterals
	var (
		start0, start2, start3 int
		m0, m1, m2, m3         hcMatch
	)

	if len(h.src) < ccompatMinLength {
		return h.encodeLastLiterals(op, anchor)
	}

	// encode writes ip's sequence with m and moves past it, and reports
	// whether it fitted.
	encode := func(m hcMatch) bool {
		if op = h.encodeSequence(ip, op, anchor, m.len, m.off); op < 0 {
			return false
		}
		ip += m.len
		anchor = ip
		return true
	}

	for ip <= mflimit {
		m1 = h.getWiderMatch(ip, ip, matchlimit, minMatch-1, maxNbAttempts, patternAnalysis, false)
		if m1.len < minMatch {
			ip++
			continue
		}

		// Saved, in case we would skip too much.
		start0, m0 = ip, m1

	search2:
		if ip+m1.len <= mflimit {
			start2 = ip + m1.len - 2
			m2 = h.getWiderMatch(start2, ip, matchlimit, m1.len, maxNbAttempts, patternAnalysis, false)
			start2 += m2.back
		} else {
			m2 = hcMatch{}
		}

		if m2.len <= m1.len {
			// No better match: encode m1 immediately.
			if !encode(m1) {
				return 0
			}
			continue
		}

		if start0 < ip && start2 < ip+m0.len {
			// The first match was skipped at least once: squeeze m1
			// between m0 (the original m1) and m2.
			ip, m1 = start0, m0
		}

		if start2-ip < 3 {
			// The first match is too small: remove it.
			ip, m1 = start2, m2
			goto search2
		}

	search3:
		if start2-ip < hcOptimalML {
			newML := min(m1.len, hcOptimalML)
			if ip+newML > start2+m2.len-minMatch {
				newML = start2 - ip + m2.len - minMatch
			}
			if correction := newML - (start2 - ip); correction > 0 {
				start2 += correction
				m2.len -= correction
			}
		}

		if start2+m2.len <= mflimit {
			start3 = start2 + m2.len - 3
			m3 = h.getWiderMatch(start3, start2, matchlimit, m2.len, maxNbAttempts, patternAnalysis, false)
			start3 += m3.back
		} else {
			m3 = hcMatch{}
		}

		if m3.len <= m2.len {
			// No better match: encode m1 and m2.
			if start2 < ip+m1.len {
				m1.len = start2 - ip
			}
			if !encode(m1) {
				return 0
			}
			ip = start2
			if !encode(m2) {
				return 0
			}
			continue
		}

		if start3 < ip+m1.len+3 {
			// Not enough space for m2: remove it.
			if start3 >= ip+m1.len {
				// m1 can be written now; m3 becomes m1.
				if start2 < ip+m1.len {
					correction := ip + m1.len - start2
					start2 += correction
					m2.len -= correction
					if m2.len < minMatch {
						start2, m2 = start3, m3
					}
				}
				if !encode(m1) {
					return 0
				}
				ip, m1 = start3, m3
				start0, m0 = start2, m2
				goto search2
			}
			start2, m2 = start3, m3
			goto search3
		}

		// Three ascending matches: write m1, deciding its length.
		if start2 < ip+m1.len {
			if start2-ip < hcOptimalML {
				m1.len = min(m1.len, hcOptimalML)
				if ip+m1.len > start2+m2.len-minMatch {
					m1.len = start2 - ip + m2.len - minMatch
				}
				if correction := m1.len - (start2 - ip); correction > 0 {
					start2 += correction
					m2.len -= correction
				}
			} else {
				m1.len = start2 - ip
			}
		}
		if !encode(m1) {
			return 0
		}
		// m2 becomes m1 and m3 m2; find a new m3.
		ip, m1 = start2, m2
		start2, m2 = start3, m3
		goto search3
	}
	return h.encodeLastLiterals(op, anchor)
}

// hcLiteralsPrice is LZ4HC_literalsPrice, in bytes.
func hcLiteralsPrice(litlen int) int {
	price := litlen
	if litlen >= runMask {
		price += 1 + (litlen-runMask)/255
	}
	return price
}

// LZ4HC_sequencePrice(litlen, mlen) is hcSequenceBasePrice(litlen) +
// hcMatchLenPrice(mlen), split so that a loop over mlen computes the first
// part once. Without favorDecSpeed, prices need no fractions of a byte.

// hcSequenceBasePrice is the price of the token, offset and literals.
func hcSequenceBasePrice(litlen int) int { return 1 + 2 + hcLiteralsPrice(litlen) }

// hcMatchLenPrice is the price of the match length's extra bytes; mlen >=
// minMatch.
func hcMatchLenPrice(mlen int) int {
	if mlen >= mlMask+minMatch {
		return 1 + (mlen-(mlMask+minMatch))/255
	}
	return 0
}

// hcPricedLitlen is LZ4HC_pricedLitlen: a shorter run for a long one of llen
// literals at the start, which has the same price differences after it.
func hcPricedLitlen(llen int) int {
	const reduceFrom = runMask + 255
	if llen < reduceFrom {
		return llen
	}
	return reduceFrom + (llen-runMask)%255
}

// hcAddMatch is LZ4HC_addMatch: it updates the prices of the positions that m
// reaches from cur, and returns the end of the furthest match, which was last.
func hcAddMatch(opt []hcOptimal, cur int, m hcMatch, last int) int {
	// The price before the literals that end at cur, or 0 if they start
	// before position 0.
	ll, basePrice := int(opt[cur].litlen), 0
	if ll <= cur {
		basePrice = int(opt[cur-ll].price)
	}
	basePrice += hcSequenceBasePrice(ll)
	for ml := minMatch; ml <= m.len; ml++ {
		pos := cur + ml
		price := basePrice + hcMatchLenPrice(ml)
		if pos > last+hcTrailingLits || price <= int(opt[pos].price) {
			opt[pos] = hcOptimal{mlen: int32(ml), off: int32(m.off), price: int32(price)}
			if ml == m.len && last < pos {
				last = pos
			}
		}
	}
	// Complete the following positions with literals.
	for addLit := 1; addLit <= hcTrailingLits; addLit++ {
		opt[last+addLit] = hcOptimal{
			mlen:   1,
			litlen: int32(addLit),
			price:  opt[last].price + int32(hcLiteralsPrice(addLit)),
		}
	}
	return last
}

// compressOptimal is LZ4HC_compress_optimal without favorDecSpeed, for
// levels 10 to 12.
func (h *hcCtx) compressOptimal(nbSearches, sufficientLen, level int) int {
	opt := h.c.opt[:hcOptNum+hcTrailingLits]
	ip, anchor, op := 0, 0, 0
	mflimit := len(h.src) - ccompatMFLimit
	matchlimit := len(h.src) - lastLiterals
	sufficientLen = min(sufficientLen, hcOptNum-1)
	patternAnalysis := hcPatternAll
	if level == 10 {
		patternAnalysis = hcPatternLong
	}
	if len(h.src) < ccompatMinLength {
		return h.encodeLastLiterals(op, anchor)
	}

	for ip <= mflimit {
		seq := h.findLongestMatch(ip, matchlimit, nbSearches, patternAnalysis)
		if seq.len == 0 {
			ip++
			continue
		}

		// The last sequence to encode is seq, at seqPos from ip.
		seqPos := 0
		if seq.len <= sufficientLen {
			// Set prices for the first positions (literals).
			llen := hcPricedLitlen(ip - anchor)
			for rPos := range minMatch {
				opt[rPos] = hcOptimal{
					mlen:   1,
					litlen: int32(llen + rPos),
					price:  int32(hcLiteralsPrice(llen + rPos)),
				}
			}
			last := hcAddMatch(opt, 0, seq, 0)

			// Check further positions.
			cur := 1
			for ; cur < last && ip+cur <= mflimit; cur++ {
				if opt[cur+1].price <= opt[cur].price {
					// Not worth searching if the next position costs the
					// same or less.
					continue
				}
				m := h.findLongestMatch(ip+cur, matchlimit, nbSearches, patternAnalysis)
				if m.len == 0 {
					continue
				}
				if m.len > sufficientLen || m.len+cur >= hcOptNum {
					// Good enough: encode it immediately.
					seq, seqPos = m, cur
					goto encode
				}
				last = hcAddMatch(opt, cur, m, last)
			}
			seq.len, seq.off = int(opt[last].mlen), int(opt[last].off)
			seqPos = last - seq.len
		}

	encode:
		// opt[pos] describes the step that ends at pos. Go back along the
		// path, moving each step to where it starts.
		{
			pos, mlen, off := seqPos, int32(seq.len), int32(seq.off)
			for pos > 0 {
				o := &opt[pos]
				o.mlen, mlen = mlen, o.mlen
				o.off, off = off, o.off
				pos -= int(mlen)
			}
			opt[0].mlen, opt[0].off = mlen, off
		}

		// Encode the sequences in order.
		for rPos := 0; rPos <= seqPos; {
			ml, offset := int(opt[rPos].mlen), int(opt[rPos].off)
			if ml == 1 {
				// A literal.
				ip++
				rPos++
				continue
			}
			rPos += ml
			if op = h.encodeSequence(ip, op, anchor, ml, offset); op < 0 {
				return 0
			}
			ip += ml
			anchor = ip
		}
	}
	return h.encodeLastLiterals(op, anchor)
}
