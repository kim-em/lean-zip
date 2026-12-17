import Std.Tactic.BVDecide

/-!
  Word-sized little-endian `ByteArray` loads and stores for the DEFLATE
  hot loops.

  `ByteArray.ugetUInt32LE a off` reads a 4-byte little-endian word starting at
  byte `off` of `a`. The reference body — and the trusted specification of the
  `@[extern]` — is literally the byte-recombination expression the hot path
  assembles today:

      a[off] ||| a[off+1] <<< 8 ||| a[off+2] <<< 16 ||| a[off+3] <<< 24

  so swapping the inline byte assembly for it is definitional modulo the offset's
  `Nat`/`USize` round-trip; `@[extern]` only changes the compiled implementation
  (`c/bytearray_wide_ffi.c`) to a single wide load. Replacing `hash3`'s four
  bounds-checked byte reads (four `uget` calls) with one `ugetUInt32LE` call is a
  measured ~+3.4% compress win (#2707) — the win is the call-count reduction, and
  it pays because the read is a *fixed* 4 bytes. The 8-byte `ugetUInt64LE`
  reader (below) is the same scheme over eight bytes; it was once removed as
  measured-neutral for the decode refill, which tops up ~1 byte at a time
  (#2630), but the match-extension loop (`lz77Greedy.countMatch`, #2736) is a
  different consumer: it reads runs of many bytes and compares eight per
  iteration, so the wide load pays there.

  `ByteArray.usetUInt32LE a off v` is the four-byte writer twin.  Its reference
  body is four ordinary `ByteArray.set`s, while the native implementation uses
  one owned-buffer store: it mutates when `a` is exclusive and copies first when
  it is shared.  The level-one matcher uses this pair for its packed 65,536-slot
  latest-position table (`0` = unseen, `position + 1` = seen).

  The offset is a `USize`, so a hot loop's index arithmetic stays unboxed (the
  point of mirroring lean#14053's `uget*` readers rather than lean#8165's
  `Nat`-indexed `getUIntN`). The in-bounds hypothesis `off.toNat + 4 ≤ a.size`
  is discharged by the caller's existing guards and means the C does no bounds
  check.

  These four primitives were a project-local stopgap mirroring lean#14053
  (`wide fixed-width load/store`); since lean#14053 landed they are core's, and
  this file only restates their reference bodies (`*_def` lemmas) in the form
  the proofs use.
-/

namespace ByteArray

/-! The loads and stores themselves are core's `ByteArray.ugetUInt32LE`,
`ugetUInt64LE`, `usetUInt32LE` and `usetUInt64LE` (lean#14053). The `_def`
lemmas below restate their reference bodies in the form this project's proofs
were written against (plain `a[off.toNat]`, chained in-bounds `set`s). -/

theorem ugetUInt32LE_def (a : ByteArray) (off : USize)
    (h : off.toNat + 4 ≤ a.size) : a.ugetUInt32LE off h =
  ((a[off.toNat]'(by omega)).toUInt32 |||
  ((a[off.toNat + 1]'(by omega)).toUInt32 <<< 8) |||
  ((a[off.toNat + 2]'(by omega)).toUInt32 <<< 16) |||
  ((a[off.toNat + 3]'(by omega)).toUInt32 <<< 24)) := rfl

theorem ugetUInt64LE_def (a : ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ a.size) : a.ugetUInt64LE off h =
  ((a[off.toNat]'(by omega)).toUInt64 |||
  ((a[off.toNat + 1]'(by omega)).toUInt64 <<< 8) |||
  ((a[off.toNat + 2]'(by omega)).toUInt64 <<< 16) |||
  ((a[off.toNat + 3]'(by omega)).toUInt64 <<< 24) |||
  ((a[off.toNat + 4]'(by omega)).toUInt64 <<< 32) |||
  ((a[off.toNat + 5]'(by omega)).toUInt64 <<< 40) |||
  ((a[off.toNat + 6]'(by omega)).toUInt64 <<< 48) |||
  ((a[off.toNat + 7]'(by omega)).toUInt64 <<< 56)) := rfl

/-- `set` preserves size (missing from core for `ByteArray`; used for the
    chained in-bounds proofs of `usetUInt64LE`'s reference body). -/
protected theorem size_set (a : ByteArray) (i : Nat) (v : UInt8) (h : i < a.size) :
    (a.set i v h).size = a.size := by
  simp only [← ByteArray.size_data, ByteArray.data_set, Array.size_set]

theorem set!_eq_set (a : ByteArray) (i : Nat) (v : UInt8) (h : i < a.size) :
    a.set! i v = a.set i v h := by
  cases a with
  | mk data =>
    have h' : i < data.size := h
    simp only [ByteArray.set!, ByteArray.set, Array.set!_eq_setIfInBounds, Array.setIfInBounds,
      h', dite_true]

theorem usetUInt32LE_def (a : ByteArray) (off : USize) (v : UInt32)
    (h : off.toNat + 4 ≤ a.size) : a.usetUInt32LE off v h =
  ((((a.set off.toNat v.toUInt8 (by omega)).set
    (off.toNat + 1) (v >>> 8).toUInt8 (by simp only [ByteArray.size_set]; omega)).set
    (off.toNat + 2) (v >>> 16).toUInt8 (by simp only [ByteArray.size_set]; omega)).set
    (off.toNat + 3) (v >>> 24).toUInt8 (by simp only [ByteArray.size_set]; omega)) := by
  simp only [ByteArray.usetUInt32LE]
  simp (disch := (try simp only [ByteArray.size_set]); omega) only [set!_eq_set]

theorem usetUInt64LE_def (a : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 8 ≤ a.size) : a.usetUInt64LE off v h =
  ((((((((a.set off.toNat v.toUInt8 (by omega)).set
    (off.toNat + 1) (v >>> 8).toUInt8 (by simp only [ByteArray.size_set]; omega)).set
    (off.toNat + 2) (v >>> 16).toUInt8 (by simp only [ByteArray.size_set]; omega)).set
    (off.toNat + 3) (v >>> 24).toUInt8 (by simp only [ByteArray.size_set]; omega)).set
    (off.toNat + 4) (v >>> 32).toUInt8 (by simp only [ByteArray.size_set]; omega)).set
    (off.toNat + 5) (v >>> 40).toUInt8 (by simp only [ByteArray.size_set]; omega)).set
    (off.toNat + 6) (v >>> 48).toUInt8 (by simp only [ByteArray.size_set]; omega)).set
    (off.toNat + 7) (v >>> 56).toUInt8 (by simp only [ByteArray.size_set]; omega)) := by
  simp only [ByteArray.usetUInt64LE]
  simp (disch := (try simp only [ByteArray.size_set]); omega) only [set!_eq_set]

/-- Reference model for `pushUInt64LE`: push the low `k` bytes of `v`,
    LSB-first. This is exactly the shape of the BitWriter's byte-flush loop
    (`BitWriter.flushBytes`), so wiring the wide store into the writer is a
    definitional step. -/
def pushLEBytes (a : ByteArray) (v : UInt64) : Nat → ByteArray
  | 0 => a
  | k + 1 => pushLEBytes (a.push v.toUInt8) (v >>> 8) k

/-- Append the low `k` bytes (`k ≤ 8`) of `v`, LSB-first — the wide-store form
    of the BitWriter's per-byte flush loop. The reference body `pushLEBytes`
    is the trusted specification of the `@[extern]`; the C
    (`lean_zip_push_u64le`) appends them as one unconditional 8-byte store
    into capacity slack plus a size bump of `k` when the array is exclusive
    with room, falling back to the model's byte pushes otherwise. The `k ≤ 8`
    proof is what makes the single 8-byte store cover every appended byte. -/
@[extern "lean_zip_push_u64le"]
def pushUInt64LE (a : ByteArray) (v : UInt64) (k : USize)
    (h : k.toNat ≤ 8) : ByteArray :=
  pushLEBytes a v k.toNat

end ByteArray

/-- Native floor-log2 for a `UInt32`. The Lean body is exactly `UInt32.log2`,
    including its `0 ↦ 0` convention, and is therefore the trusted logical
    specification of the `@[extern]`. The C implementation uses count-leading-
    zeros (`31 - clz x` for `x ≥ 2`) instead of core's divide-by-two loop. -/
@[extern "lean_zip_uint32_log2_clz"]
def UInt32.log2Clz (x : UInt32) : UInt32 := x.log2

/-- The CLZ-backed runtime override is logically transparent. -/
@[simp] theorem UInt32.log2Clz_eq_log2 (x : UInt32) : x.log2Clz = x.log2 := rfl

/-- Unboxing the result exposes exactly `Nat.log2` of the input word. -/
@[simp] theorem UInt32.toNat_log2Clz (x : UInt32) :
    x.log2Clz.toNat = x.toNat.log2 := rfl

/-- Count trailing zero bits of a `UInt64` (zero case defined as 64). This is the
    pure logical *specification* — its body is `BitVec.ctz`, kept for the
    match-extension proofs (`ctz (w1 ^^^ w2) >>> 3` is the little-endian byte
    index of the first differing byte between two 8-byte words). It carries no
    `@[extern]`: the runtime is supplied by `UInt64.ctzFast` via the `@[csimp]`
    bridge below, so every compiled call to `UInt64.ctz` becomes a call to
    `UInt64.ctzFast` — whose C `@[extern]` compiles to a single `tzcnt`/`bsf`. -/
def UInt64.ctz (x : UInt64) : UInt64 := ⟨BitVec.ctz x.toBitVec⟩

/-- The runtime implementation of counting trailing zeros: a branchy binary
    search over native `UInt64` ops only (`&&&`, `>>>`, `==`, `+`). The C
    `@[extern]` (`lean_zip_ctz64`) compiles it to one `tzcnt`/`bsf`; this fast
    pure-Lean body — proven equal to `UInt64.ctz` (= `BitVec.ctz`) by the
    `@[csimp]` lemma below — is the trusted specification of that extern *and* the
    compiled fallback when the C symbol is unavailable (the interpreter, or a
    platform without the shim), so the fallback runs within ~1% of `tzcnt`, not
    the ~64× slower `BitVec.ctz`. Nested-`if` form (no `do`-notation) so
    `bv_decide` reduces it cleanly. -/
@[extern "lean_zip_ctz64"]
def UInt64.ctzFast (x : UInt64) : UInt64 :=
  if x == 0 then 64 else
    let s5 : UInt64 := if x &&& 0xFFFFFFFF == 0 then 32 else 0
    let x5 := x >>> s5
    let s4 : UInt64 := if x5 &&& 0xFFFF == 0 then 16 else 0
    let x4 := x5 >>> s4
    let s3 : UInt64 := if x4 &&& 0xFF == 0 then 8 else 0
    let x3 := x4 >>> s3
    let s2 : UInt64 := if x3 &&& 0xF == 0 then 4 else 0
    let x2 := x3 >>> s2
    let s1 : UInt64 := if x2 &&& 0x3 == 0 then 2 else 0
    let x1 := x2 >>> s1
    let s0 : UInt64 := if x1 &&& 0x1 == 0 then 1 else 0
    s5 + s4 + s3 + s2 + s1 + s0

/-- `UInt64.ctz` (the `BitVec.ctz` spec) computes exactly `UInt64.ctzFast` (the
    fast binary search). Registered `@[csimp]`, so every compiled call to
    `UInt64.ctz` is replaced by `UInt64.ctzFast` — which is `@[extern]`, hence the
    production path is the C `tzcnt` (measured 0% cost) while the fallback stays
    the fast pure-Lean search. -/
@[csimp] theorem UInt64.ctz_eq_ctzFast : UInt64.ctz = UInt64.ctzFast := by
  funext x
  unfold UInt64.ctz UInt64.ctzFast
  bv_decide
