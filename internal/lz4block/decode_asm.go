//go:build (amd64 || arm || arm64) && gc && !noasm && !purego

package lz4block

// decodeBlock decodes src into dst and returns the length of the output, or a
// negative number if src is invalid or dst is too short.
//
//lean:trusted
//lean:requires len(dst)+len(src)+len(dict) < space
//lean:ensures decoded(old(dst), old(src), old(dict), dst, src, dict, result)
//go:noescape
func decodeBlock(dst, src, dict []byte) int
