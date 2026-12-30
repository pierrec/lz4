package lz4block

//go:generate go run -C _gen ./decode -arch amd64 -out ../decode.s -arm64-pair-vector-moves
//go:generate go run -C _gen ./decode -arch arm64 -out ../decode.s -arm64-pair-vector-moves

import (
	"encoding/binary"
)

// decodeBlockGo is the portable decoder. It backs decodeBlock where there
// is no assembly decoder, and is the reference the assembly is fuzzed against.
//
//lean:requires len(dst)+len(src)+len(dict) < space
//lean:ensures decoded(old(dst), old(src), old(dict), dst, src, dict, ret)
func decodeBlockGo(dst, src, dict []byte) (ret int) {
	// Restrict capacities so we don't read or write out of bounds.
	dst = dst[:len(dst):len(dst)]
	src = src[:len(src):len(src)]

	const hasError = -2

	if len(src) == 0 {
		return hasError
	}

	//lean:ensures panicking() ==> ret == -2
	//lean:ensures !panicking() ==> ret == old(ret)
	defer func() {
		if recover() != nil {
			ret = hasError
		}
	}()

	var si, di uint
	//lean:invariant len(dst) == len(old(dst)) && beforeSeq(dst, src, dict, si, di) && (ended() ==> beyond(src, si) <= 0)
	//lean:decreases beyond(dst, di)
	for si < uint(len(src)) {
		// Literals and match lengths (token).
		b := uint(src[si])
		si++

		// Literals.
		if lLen := b >> 4; lLen > 0 {
			if lLen == 0xF {
				//lean:invariant !ended() ==> inLits(dst, src, dict, si, di, b, lLen)
				//lean:invariant ended() ==> beforeLits(dst, src, dict, si, di, b, lLen) && lLen > 0
				//lean:decreases beyond(src, si)
				for {
					x := uint(src[si])
					if lLen += x; int(lLen) < 0 {
						return hasError
					}
					si++
					if x != 0xFF {
						break
					}
				}
			}
			if lLen <= 16 && si+16 < uint(len(src)) {
				// Shortcut 1: if we have enough room in src and dst, and the
				// literal length is at most 16, then copy 16 bytes, even if not
				// all are part of the literal. The compiler inlines this copy.
				copy(dst[di:di+16], src[si:si+16])
			} else {
				copy(dst[di:di+lLen], src[si:si+lLen])
			}
			si += lLen
			di += lLen
		}

		// The block ends after the literals of its last sequence. The
		// match length in that token is unused and must be ignored.
		if si >= uint(len(src)) {
			break
		}

		// Match.
		mLen := b&0xF + minMatch

		offset := u16(src[si:])
		if offset == 0 {
			return hasError
		}
		si += 2

		if mLen <= 16 {
			// Shortcut 2: if the match length is at most 16 and we're far
			// enough from the end of dst, copy 16 bytes unconditionally
			// so that the compiler can inline the copy.
			if mLen <= offset && offset < di && di+16 <= uint(len(dst)) {
				i := di - offset
				copy(dst[di:di+16], dst[i:i+16])
				di += mLen
				continue
			}
		} else if mLen >= 15+minMatch {
			//lean:invariant !ended() ==> inLen(dst, src, dict, si, di, offset, mLen)
			//lean:invariant ended() ==> beforeMatch(dst, src, dict, si, di, offset, mLen)
			//lean:decreases beyond(src, si)
			for {
				x := uint(src[si])
				if mLen += x; int(mLen) < 0 {
					return hasError
				}
				si++
				if x != 0xFF {
					break
				}
			}
		}

		// Copy the match.
		if di < offset {
			// The match is beyond our block, meaning the first part
			// is in the dictionary.
			fromDict := dict[uint(len(dict))+di-offset:]
			n := uint(copy(dst[di:di+mLen], fromDict))
			di += n
			if mLen -= n; mLen == 0 {
				continue
			}
			// We copied n = offset-di bytes from the dictionary,
			// then set di = di+n = offset, so the following code
			// copies from dst[di-offset:] = dst[0:].
		}

		expanded := dst[di-offset:]
		if mLen > offset {
			// Efficiently copy the match dst[di-offset:di] into the dst slice.
			bytesToCopy := offset * (mLen / offset)
			//lean:invariant len(dst) == len(old(dst)) && inMatch(dst, src, dict, si, di, offset, mLen) && doubled(dst, di, offset, n)
			//lean:decreases beyond(dst, n) + 1
			for n := offset; n <= bytesToCopy+offset; n *= 2 {
				copy(expanded[n:], expanded[:n])
			}
			di += bytesToCopy
			mLen -= bytesToCopy
		}
		di += uint(copy(dst[di:di+mLen], expanded[:mLen]))
	}

	return int(di)
}

//lean:ensures len(p) >= 2 && isWord(p, result)
//lean:on_panic len(p) < 2
func u16(p []byte) uint { return uint(binary.LittleEndian.Uint16(p)) }
