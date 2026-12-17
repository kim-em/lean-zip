/*
 * Wide ByteArray helpers for the DEFLATE hot loops.
 *
 * The word-sized little-endian loads and stores (`ugetUInt32LE`,
 * `ugetUInt64LE`, `usetUInt32LE`, `usetUInt64LE`) that used to live here as a
 * project-local stopgap for lean#14053 are now core primitives; this file keeps
 * only the helpers core does not provide.
 */

#include <lean/lean.h>
#include <limits.h>
#include <stdint.h>

#if defined(_MSC_VER) && !defined(__clang__)
#include <intrin.h>
#endif

/*
 * lean_zip_push_u64le : ByteArray → UInt64 → USize → ByteArray
 *   (a owned, v an unboxed uint64_t, k an unboxed size_t, k ≤ 8)
 *
 * Append the low `k` bytes of `v`, LSB-first — the wide-store form of the
 * BitWriter's per-byte flush loop. The Lean reference body is `k` iterated
 * `a.push v.toUInt8` / `v >>> 8` steps (see `pushUInt64LE` in
 * `Zip/Native/Wide.lean`), and this C must agree with it. Hot path (exclusive
 * array with ≥ 8 spare bytes of capacity): one unconditional 8-byte store at
 * the end — bytes past `size + k` land in capacity slack, which is not part
 * of the value — then bump the size by `k`. Cold path (shared, or capacity
 * tight): fall back to the byte-wise pushes of the model, which handle
 * copy-on-write and growth. The Lean side carries the `k ≤ 8` proof.
 */
LEAN_EXPORT lean_obj_res lean_zip_push_u64le(lean_obj_arg a, uint64_t v, size_t k) {
    size_t sz = lean_sarray_size(a);
    /* cap - sz cannot underflow (size <= capacity is a sarray invariant), and
     * the subtraction form cannot overflow the way `sz + 8` in principle could. */
    if (lean_is_exclusive(a) && lean_sarray_capacity(a) - sz >= 8) {
        uint8_t *p = lean_sarray_cptr(a) + sz;
        p[0] = (uint8_t)(v);
        p[1] = (uint8_t)(v >> 8);
        p[2] = (uint8_t)(v >> 16);
        p[3] = (uint8_t)(v >> 24);
        p[4] = (uint8_t)(v >> 32);
        p[5] = (uint8_t)(v >> 40);
        p[6] = (uint8_t)(v >> 48);
        p[7] = (uint8_t)(v >> 56);
        lean_sarray_set_size(a, sz + k);
        return a;
    }
    for (size_t i = 0; i < k; i++) {
        a = lean_byte_array_push(a, (uint8_t)(v >> (8 * i)));
    }
    return a;
}

/*
 * lean_zip_uint32_log2_clz : UInt32 → UInt32
 *
 * Exact floor-log2 with the same zero/one convention as `UInt32.log2`.
 * GCC/Clang lower `__builtin_clz` to the target's CLZ/LZCNT/BSR sequence;
 * MSVC exposes the equivalent bit-scan-reverse intrinsic. The final fallback
 * is only for compilers providing neither intrinsic.
 */
LEAN_EXPORT uint32_t lean_zip_uint32_log2_clz(uint32_t x) {
    if (x < 2) return 0;
#if defined(_MSC_VER) && !defined(__clang__)
    unsigned long index;
    _BitScanReverse(&index, (unsigned long)x);
    return (uint32_t)index;
#elif defined(__clang__) || defined(__GNUC__)
    /*
     * Do not assume `unsigned int` is 32 bits.  `uint32_t` guarantees the
     * input width, while the sizeof term adjusts for any wider
     * `unsigned long long` accepted by __builtin_clzll.
     */
    return (uint32_t)(sizeof(unsigned long long) * CHAR_BIT - 1u)
        - (uint32_t)__builtin_clzll((unsigned long long)x);
#else
    uint32_t result = 0;
    while (x >= 2) {
        result++;
        x >>= 1;
    }
    return result;
#endif
}

/*
 * lean_zip_ctz64 : UInt64 → UInt64  (count trailing zero bits)
 *
 * Used by the match-extension loop to locate the first mismatching byte from the
 * XOR of two 8-byte words: `ctz(w1 ^ w2) >>> 3` is the little-endian byte index
 * of the first difference. `__builtin_ctzll` is undefined at zero, so the zero
 * case returns 64 to match the Lean reference body `BitVec.ctz` (its spec).
 */
LEAN_EXPORT uint64_t lean_zip_ctz64(uint64_t x) {
    return x ? (uint64_t)__builtin_ctzll(x) : 64;
}
