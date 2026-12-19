import Zip.Native.InflateBulk

/-!
Pipeline and table experiments. Algorithm reference: anthropics/rattle 3237c1496bb7,
rattle/examples/zlib/inflate/src/{tables,symbols}.rt (see rattle/NOTICE).
The block dispatch and cold path follow lean-zip's InflateFast.lean.
The existing verified API does not depend on this module.
-/
namespace Zip.Native
open ZipCommon (BitReader)
namespace InflateBuf

-- Compile-time settings for the configuration proved in PipelineBlocks.
@[inline] private def fixedIndex : Bool := true
@[inline] private def early : Bool := true
@[inline] private def twice : Bool := true
@[inline] private def unified : Bool := true
@[inline] private def specialized : Bool := false
@[inline] private def certified : Bool := false
@[inline] private def adaptive : Bool := false
@[inline] private def packedBack : Bool := false
@[inline] private def direct : Bool := false

open Zip.Native.HuffTree (DecodeTable LongDecode unpackLen unpackSym)

@[inline] def resolve (t : DecodeTable) (ld : LongDecode) (bits : UInt64) : UInt32 :=
  let e := t.entryAt (bits.toUSize &&& 2047).toNat
  if unpackLen e != 0 || unpackSym e == 0 then e
  else ld.subs[((unpackSym e).toUSize - (1 : USize) + ((bits.toUSize >>> 11) &&& 15)).toNat]!

/-- Variable-width root lookup, bits 0..4 = total bits consumed. Tags in bits 30..31:
* 0: zero escapes to canonical resolution, otherwise a split length.
* 1/2: one or two literal bytes starting at bit 8.
* 3: whole short match. Bits 9..13 hold length minus 3, 14..29 hold
  distance base. Both codes and the length extras fit in the root prefix.
For a split length or whole match, bits 5..8 count trailing extra bits
for the length or distance respectively, read from the live reservoir. -/
@[inline] def stepFor (lit dist : DecodeTable) (ld : LongDecode) (width i : USize) : UInt32 := Id.run do
  let e := resolve lit ld i.toUInt64
  let n := (unpackLen e).toUSize
  let s := (unpackSym e).toUSize
  if n == 0 || n > width then return 0
  if s < 256 then
    let b := lit.entryAt (i >>> n).toNat
    let m := (unpackLen b).toUSize
    if m != 0 && n + m ≤ width && unpackSym b < 256 then
      return (0x80000000 : UInt32) ||| (unpackSym b).toUInt32 <<< 16 ||| s.toUInt32 <<< 8 ||| (n+m).toUInt32
    return (0x40000000 : UInt32) ||| s.toUInt32 <<< 8 ||| n.toUInt32
  if s < 257 || s > 285 then return 0
  let k := s - 257
  let x := Inflate.lengthExtra[k.toNat]!.toUSize
  let split := (Inflate.lengthBase[k.toNat]!.toUInt32 <<< 9) |||
    (x.toUInt32 <<< 5) ||| (n+x).toUInt32
  if n + x ≥ width || k > 16 then return split
  let b := dist.entryAt (i >>> (n+x)).toNat
  let d := (unpackSym b).toUSize
  let m := (unpackLen b).toUSize
  if m == 0 || d ≥ 30 || n+x+m > width then return split
  let y := Inflate.distExtra[d.toNat]!.toUSize
  let len := Inflate.lengthBase[k.toNat]!.toUSize + ((i >>> n) &&& ((1 <<< x) - 1))
  if len > 32 then return split
  let base := Inflate.distBase[d.toNat]!.toUInt32
  if unified && base.toUSize < len then return split
  return (0xc0000000 : UInt32) ||| (base <<< 14) ||| ((len-3).toUInt32 <<< 9) |||
    (y.toUInt32 <<< 5) ||| (n+x+m+y).toUInt32

-- Optional experiment: establish the two-step bit budget once per table.
-- An over-budget entry escapes to canonical decoding through the zero slot.
def Fits24 (e : UInt32) : Prop := (e &&& 31).toNat ≤ 24

@[inline] def limitStep (e : UInt32) : UInt32 :=
  if (e &&& 31) ≤ 24 then e else 0

structure BudgetTable (n : Nat) where
  slots : Array UInt32
  size : slots.size = n
  fits : ∀ i : Fin slots.size, Fits24 slots[i.val]

@[specialize] def compileBudget (n : Nat) (f : Nat → UInt32) : BudgetTable n where
  slots := Array.ofFn fun i : Fin n => limitStep (f i.val)
  size := by simp
  fits := by
    intro i
    simp only [Array.getElem_ofFn, limitStep]
    split
    · rename_i h
      exact UInt32.le_iff_toNat_le.mp h
    · unfold Fits24; decide

@[inline] def BudgetTable.push {n : Nat} (t : BudgetTable n) (e : UInt32) :
    BudgetTable (n+1) where
  slots := t.slots.push (limitStep e)
  size := by simp [t.size]
  fits := by
    intro i
    rw [Array.getElem_push]
    split
    · rename_i hi
      exact t.fits ⟨i.val, hi⟩
    · unfold limitStep
      split
      · rename_i h
        exact UInt32.le_iff_toNat_le.mp h
      · unfold Fits24; decide

-- The index tracks size only in the proof. Each iteration pushes in place
-- when the runtime owns the array exclusively.
@[specialize] def fillBudget (f : Nat → UInt32) (n : Nat) (i : Nat)
    (t : BudgetTable i) (hi : i ≤ n) : BudgetTable n :=
  if h : i < n then fillBudget f n (i+1) (t.push (f i)) h
  else (Nat.le_antisymm hi (Nat.le_of_not_lt h)) ▸ t
termination_by n - i

theorem BudgetTable.two_fit {n : Nat} (t : BudgetTable n)
    (i j : Fin t.slots.size) {cnt : Nat} (h : 48 ≤ cnt) :
    (t.slots[i.val] &&& 31).toNat + (t.slots[j.val] &&& 31).toNat ≤ cnt :=
  Nat.le_trans (Nat.add_le_add (t.fits i) (t.fits j)) h

def buildSteps (lit dist : DecodeTable) (ld : LongDecode) (width : Nat) : Array UInt32 := Id.run do
  if certified && specialized then
    let n := 1 <<< width
    let t : BudgetTable 0 := ⟨Array.emptyWithCapacity n, by simp, by intro i; exact Fin.elim0 i⟩
    return (fillBudget (fun i => stepFor lit dist ld width.toUSize i.toUSize) n 0 t (Nat.zero_le _)).slots
  if certified then
    return (compileBudget (1 <<< width)
      (fun i => stepFor lit dist ld width.toUSize i.toUSize)).slots
  let mut a := Array.emptyWithCapacity (1 <<< width)
  for i in [:(1 <<< width : Nat)] do a := a.push (stepFor lit dist ld width.toUSize i.toUSize)
  return a

-- Canonical symbols grouped by length. Keep the low 16 bits for the
-- bit-reversed word and the high half for the symbol.
private def buckets (lens : Array UInt8) (counts : Array Nat) (limit : Nat) :
    Array (Array UInt32) := Id.run do
  let mut codes := Huffman.Spec.nextCodes counts 15
  let mut bins : Array (Array UInt32) := Array.replicate (limit + 1) #[]
  for i in [:lens.size] do
    let n := lens[i]!.toNat
    if n > 0 && n ≤ limit then
      let c := codes[n]!
      codes := codes.set! n (c+1)
      let word := (HuffTree.bitReverse c n 0).toUInt32
      bins := bins.modify n fun b => b.push (word ||| (i.toUInt32 <<< 16))
  return bins

-- Grow one bit at a time. Replicate shorter entries before overriding
-- exactly the new codes, literal pairs and non-overlapping complete runs.
private def levels (lit dist : Array (Array UInt32)) (width : Nat) :
    Array UInt32 := Id.run do
  let mut table : Array UInt32 := (Array.emptyWithCapacity (1 <<< width)).push 0
  let mut runs : Array (Array UInt32) := Array.replicate (width+1) #[]
  for n in [1:width+1] do
    for j in [:table.size] do
      let v := table[j]!
      table := table.push v
    for item in lit[n]! do
      let i := (item &&& 65535).toNat
      let sym := item >>> 16
      if sym < 256 then
        table := table.set! i ((0x40000000 : UInt32) ||| (sym <<< 8) ||| n.toUInt32)
      else if sym > 256 && sym ≤ 285 then
        let k := sym.toNat - 257
        let base := Inflate.lengthBase[k]!.toNat
        let x := Inflate.lengthExtra[k]!.toNat
        table := table.set! i ((base.toUInt32 <<< 9) ||| (x.toUInt32 <<< 5) ||| (n+x).toUInt32)
        if base ≤ 32 && n+x < width then
          for extra in [:min (1 <<< x) (33-base)] do
            let r := (i + (extra <<< n)).toUInt32 ||| ((base+extra).toUInt32 <<< 16)
            runs := runs.modify (n+x) (·.push r)
    for a in [1:n] do
      let b := n-a
      for x in lit[a]! do
        if x >>> 16 ≥ 256 then break
        for y in lit[b]! do
          if y >>> 16 ≥ 256 then break
          let i := (x &&& 65535) ||| ((y &&& 65535) <<< a.toUInt32)
          let pair := (0x80000000 : UInt32) ||| (y &&& (0xff0000 : UInt32)) ||| ((x >>> 16) <<< 8)
          table := table.set! i.toNat (pair ||| n.toUInt32)
      for run in runs[a]! do
        let len := run >>> 16
        for item in dist[b]! do
          let d := (item >>> 16).toNat
          if d ≥ 30 then continue
          let base := Inflate.distBase[d]!.toUInt32
          if base < len then continue
          let y := Inflate.distExtra[d]!.toUInt32
          let i := (run &&& 65535) ||| ((item &&& 65535) <<< a.toUInt32)
          let v := (0xc0000000 : UInt32) ||| (base <<< 14) ||| ((len-3) <<< 9)
          table := table.set! i.toNat (v ||| (y <<< 5) ||| (n.toUInt32+y))
  return table

def widthFor (size : Nat) : Nat :=
  if !adaptive then 11 else if size < 500 then 9 else if size < 1500 then 10
  else if size < 4000 then 11 else 12

structure Tables where
  main : Array UInt32
  back : Array UInt32
  deriving Inhabited

def makeTables (width : Nat) (lit dist : DecodeTable) (ld : LongDecode)
    (litLens distLens : Array UInt8) (lc dc : Array Nat) : Tables := Id.run do
  let main := if direct && !certified then levels (buckets litLens lc width) (buckets distLens dc width) width
    else buildSteps lit dist ld width
  let mut back : Array UInt32 := #[]
  if packedBack then
    let size := 1 <<< (width-2)
    back := Array.emptyWithCapacity size
    for i in [:size] do
      let e := dist.entryAt i
      let n := (unpackLen e).toNat
      let d := (unpackSym e).toNat
      if n == 0 || n > width-2 || d ≥ 30 then back := back.push 0
      else
        let y := Inflate.distExtra[d]!.toUInt32
        back := back.push ((Inflate.distBase[d]!.toUInt32 <<< 9) ||| (y <<< 5) ||| (n.toUInt32+y))
  return ⟨main, back⟩

def fixed : Array Tables := Id.run do
  let mut out := #[]
  for w in [9:13] do
    out := out.push (makeTables w Inflate.fixedLitTF.1 Inflate.fixedDistTF.1 Inflate.fixedLitTF.2
      Inflate.fixedLitLengths Inflate.fixedDistLengths Inflate.fixedLitCount Inflate.fixedDistCount)
  return out

@[inline] def lookup (steps : Array UInt32) (mask : USize) (bits : UInt64) : UInt32 :=
  steps[(bits.toUSize &&& mask).toNat]!

@[inline] def readMain (steps : Array UInt32) (mask : USize)
    (sz : fixedIndex = true → steps.size = 2048) (bits : UInt64) : UInt32 :=
  if h : fixedIndex then
    steps.uget (bits.toUSize &&& 2047)
      (by rw [sz h]; exact HuffTree.toUSize_and_0x7FF_toNat_lt bits)
  else lookup steps mask bits

-- The scratch suffix is not part of the decoded prefix. At the exact-size
-- API it is either overwritten before success or discarded on error.
@[inline] def copyRun (a : ByteArray) (atPos d len : USize)
    (room : atPos.toNat + 299 ≤ a.size) : ByteArray :=
  if h : 8 ≤ d ∧ len ≤ 8 ∧ d ≤ atPos then
    let src := a.ugetUInt64LE (atPos-d) (by rw [USize.toNat_sub_of_le _ _ h.2.2]; omega)
    a.usetUInt64LE atPos src (by omega)
  else a.copyWithinAtU atPos d len

-- Execute a complete entry. In unified mode a literal has a dummy distance
-- of 128 and a zero run, and a match advances by zero literal bytes.
@[inline] def whole (output : ByteArray) (p : USize) (e : UInt32) (bits : UInt64)
    (room : p.toNat + 299 ≤ output.size) : Except String (ByteArray × USize) := do
  let tag := e >>> 30
  let used := (e &&& 31).toUSize
  let y := ((e >>> 5) &&& 15).toUSize
  let distance := ((e >>> 14) &&& 65535).toUSize +
    ((bits.toUSize >>> (used-y)) &&& ((1 <<< y)-1))
  let length := ((e >>> 9) &&& 31).toUSize + 3
  if unified && p > 128 then
    let mask := (0 : USize) - ((tag &&& (tag >>> 1)).toUSize)
    let count := tag.toUSize &&& (~~~mask)
    let run := length &&& mask
    let d := (distance &&& mask) ||| (128 &&& (~~~mask))
    if d > p then throw "Inflate: distance exceeds cursor"
    let a := output.usetUInt32LE p (e >>> 8) (by omega)
    let q := p + count
    -- A zero run still performs the scratch copy, as for a short match.
    if h : d ≤ q ∧ q.toNat + 8 ≤ a.size ∧ run ≤ 8 then
      let word := a.ugetUInt64LE (q-d) (by rw [USize.toNat_sub_of_le _ _ h.1]; omega)
      return (a.usetUInt64LE q word h.2.1, q+run)
    return (a.copyWithinAtU q d run, q+run)
  if tag == 3 then
    if distance > p then throw "Inflate: distance exceeds cursor"
    return (copyRun output p distance length room, p+length)
  return (output.usetUInt32LE p (e >>> 8) (by omega), p+tag.toUSize)

-- The tail-monad rule exposes the equation for the original do-block.
-- No extra argument, reference run or progress test is added to the loop.
-- This equation alone does not establish termination.
set_option maxRecDepth 4096 in
attribute [local partial_fixpoint_monotone] Lean.Order.MonadTail.monotone_bind_right in
def fusedLoop (steps back : Array UInt32) (mask : USize) (cached : UInt32)
    (sz : fixedIndex = true → steps.size = 2048) (litTable distTable : DecodeTable)
    (litLD distLD : LongDecode) (data : ByteArray) (maxOut : Nat)
    (pos : USize) (bitBuf : UInt64) (cnt : USize)
    (hsz : data.size < USize.size)
    (hlp : litTable.packed.size = 2 ^ HuffTree.fastBits)
    (output : ByteArray) (outPos : USize) :
    Except String (ByteArray × USize × USize × UInt64 × USize) := do
  if hmt : outPos.toNat + 299 ≤ output.size then
    let cntBefore := cnt
    let r := wideRefillU data pos bitBuf cnt hsz
    let pos := r.pos
    let bitBuf := r.bitBuf
    let cnt := r.cnt
    if cnt < 48 then
      return ← goCurUW litTable distTable litLD distLD 15 data maxOut pos bitBuf cnt hsz hlp output outPos
    -- Refilling changes only bits beyond cntBefore. Never reuse an
    -- index computed before we had a complete root prefix.
    let e := if early && cntBefore ≥ 12 then cached else readMain steps mask sz bitBuf
    if e >>> 30 != 0 then
      let used := (e &&& 31).toUSize
      let rest := bitBuf >>> used.toUInt64
      let next := if early then readMain steps mask sz rest else 0
      let (out, p) ← whole output outPos e bitBuf hmt
      if twice then
        let second := if early then next else readMain steps mask sz rest
        -- A whole step consumes at most 12 prefix and 13 extra bits.
        if second >>> 30 != 0 && (certified || cnt ≥ 50) then
          if room : p.toNat + 299 ≤ out.size then
            let n := (second &&& 31).toUSize
            let tailBits := rest >>> n.toUInt64
            let ahead := if early then readMain steps mask sz tailBits else 0
            let (out', q) ← whole out p second rest room
            return ← fusedLoop steps back mask ahead sz litTable distTable litLD distLD data maxOut pos
              tailBits (cnt-used-n) hsz hlp out' q
      return ← fusedLoop steps back mask next sz litTable distTable litLD distLD data maxOut pos
        rest (cnt-used) hsz hlp out p
    -- 48 bits cover the longest length/distance (15+5+15+13).
    let packed := if e != 0 then e else
      let le := resolve litTable litLD bitBuf
      let sym := unpackSym le
      let n := (unpackLen le).toUInt32
      if n == 0 || sym ≤ 256 || sym > 285 then 0 else
        let li := sym.toNat - 257
        let x := Inflate.lengthExtra[li]!.toUInt32
        (Inflate.lengthBase[li]!.toUInt32 <<< 9) ||| (x <<< 5) ||| (n+x)
    if packed == 0 then
      let le := resolve litTable litLD bitBuf
      let used := (unpackLen le).toUSize
      if used != 0 && unpackSym le < 256 then
        let ahead := if early then readMain steps mask sz (bitBuf >>> used.toUInt64) else 0
        return ← fusedLoop steps back mask ahead sz litTable distTable litLD distLD data maxOut pos
          (bitBuf >>> used.toUInt64) (cnt-used) hsz hlp
          (output.uset outPos (unpackSym le).toUInt8 (by omega)) (outPos+1)
      return ← goCurUW litTable distTable litLD distLD 15 data maxOut pos bitBuf cnt hsz hlp output outPos
    let used := (packed &&& 31).toUSize
    let x := ((packed >>> 5) &&& 15).toUSize
    let length := (packed >>> 9).toUSize + ((bitBuf.toUSize >>> (used-x)) &&& ((1 <<< x)-1))
    let ds := bitBuf >>> used.toUInt64
    let cachedDist := if packedBack then lookup back (mask >>> 2) ds else 0
    let de := if cachedDist != 0 then cachedDist else
      let code := resolve distTable distLD ds
      let di := (unpackSym code).toNat
      let nd := (unpackLen code).toUInt32
      if nd == 0 || di ≥ 30 then 0 else
        let extra := Inflate.distExtra[di]!.toUInt32
        (Inflate.distBase[di]!.toUInt32 <<< 9) ||| (extra <<< 5) ||| (nd+extra)
    if de == 0 then
      return ← goCurUW litTable distTable litLD distLD 15 data maxOut pos bitBuf cnt hsz hlp output outPos
    let total := (de &&& 31).toUSize
    let y := ((de >>> 5) &&& 15).toUSize
    let distance := (de >>> 9).toUSize + ((ds.toUSize >>> (total-y)) &&& ((1 <<< y)-1))
    if distance > outPos then throw "Inflate: distance exceeds cursor"
    let rest := ds >>> total.toUInt64
    let ahead := if early then readMain steps mask sz rest else 0
    let out := copyRun output outPos distance length hmt
    fusedLoop steps back mask ahead sz litTable distTable litLD distLD data maxOut pos
      rest (cnt-used-total) hsz hlp out (outPos+length)
  else
    goCur litTable distTable litLD distLD 15 data maxOut pos (trimBitBufU bitBuf cnt) cnt hsz hlp output outPos
  partial_fixpoint

def decodeFused (tables : Tables) (br : BitReader) (output : ByteArray) (outPos : Nat)
    (litTable distTable : DecodeTable) (litLD distLD : LongDecode) (maxOut : Nat)
    (hlp : litTable.packed.size = 2 ^ HuffTree.fastBits) :
    Except String (ByteArray × Nat × BitReader) := do
  let (pos, bitBuf, cnt) := refill br.data br.pos 0 0
  let bitBuf := bitBuf >>> br.bitOff.toUInt64
  let cnt := cnt - br.bitOff
  if hsz : br.data.size.toUSize.toNat = br.data.size then
    let hlt : br.data.size < USize.size := by rw [← hsz]; exact USize.toNat_lt_two_pow_numBits _
    let mask := tables.main.size.toUSize - 1
    let first := if early then lookup tables.main mask bitBuf else 0
    if sz : fixedIndex = true → tables.main.size = 2048 then
      let (out, outPos', pos', bitBuf', cnt') ←
       fusedLoop tables.main tables.back mask first sz litTable distTable litLD distLD br.data maxOut
         pos.toUSize bitBuf cnt.toUSize hlt hlp output outPos.toUSize
      let _ := bitBuf'
      let endbit := pos'.toNat * 8 - cnt'.toNat
      .ok (out, outPos'.toNat, { data := br.data, pos := endbit / 8, bitOff := endbit % 8 })
    else throw "bad fused table"
  else
    throw "Inflate: input too large for cursor decode"

/-- A fresh 2048-entry table needs enough work to amortize its cost.
Remaining input includes possible trailing data. A one-bit code for
length 258 also catches run-heavy blocks embedded in larger inputs.
When every code needs at least six bits, an 11-bit index cannot fuse
two literals. Short matches can still benefit, so restrict this test
to small outputs. Both branches have the same observation. -/
@[inline] def skipSteps (br : BitReader) (lens : Array UInt8) (counts : Array Nat)
    (remaining : Nat) : Bool :=
  br.data.size - br.pos < 3072 || (remaining ≤ 1048576 && lens[285]? == some 1) ||
    (remaining ≤ 65536 && (counts[1]! + counts[2]! + counts[3]! + counts[4]! + counts[5]! == 0))

@[specialize] def inflateLoopFused
    (stored : BitReader → ByteArray → Nat → Nat → Except String (ByteArray × Nat × BitReader))
    (br : BitReader) (output : ByteArray) (outPos : Nat)
    (maxOut dataSize : Nat) : Except String (ByteArray × Nat × Nat) := do
  let (bfinal, br₁) ← br.readBits 1
  let (btype, br₂) ← br₁.readBits 2
  let (output', outPos', br') ← match btype with
    | 0 => do
      let (o, p, b) ← stored br₂ output outPos maxOut
      pure (o, p, b)
    | 1 =>
      decodeFused fixed[widthFor dataSize - 9]! br₂ output outPos
        Inflate.fixedLitTF.1 Inflate.fixedDistTF.1 Inflate.fixedLitTF.2 Inflate.fixedDistTF.2 maxOut
        (HuffTree.buildTreeFreeWithCount_size Inflate.fixedLitLengths Inflate.fixedLitCount 15)
    | 2 => do
      let (litLens, distLens, br₃) ← Inflate.decodeDynamicLengthsOnly br₂
      let litCount := HuffTree.countLengthsFast litLens 15
      let distCount := HuffTree.countLengthsFast distLens 15
      let litTF := HuffTree.buildTreeFreeWithCount litLens litCount 15
      let distTF := HuffTree.buildTreeFreeWithCount distLens distCount 15
      if skipSteps br₃ litLens litCount (maxOut - outPos) then
        decodeHuffmanCurTablesU br₃ output outPos litTF.1 distTF.1 litTF.2 distTF.2 maxOut
          (HuffTree.buildTreeFreeWithCount_size litLens litCount 15)
      else
        let tables := makeTables (widthFor dataSize) litTF.1 distTF.1 litTF.2
          litLens distLens litCount distCount
        decodeFused tables br₃ output outPos litTF.1 distTF.1 litTF.2 distTF.2 maxOut
          (HuffTree.buildTreeFreeWithCount_size litLens litCount 15)
    | _ => throw s!"Inflate: reserved block type {btype}"
  if bfinal == 1 then
    return (output', outPos', br'.alignToByte.pos)
  else
    if _h₁ : br'.bitPos ≤ br.bitPos then
      throw "Inflate: no progress in inflate loop"
    else if _h₂ : dataSize * 8 < br'.bitPos then
      throw "Inflate: bit position out of range"
    else
      inflateLoopFused stored br' output' outPos' maxOut dataSize
  termination_by dataSize * 8 - br.bitPos
  decreasing_by all_goals omega

end InflateBuf

namespace Inflate
/-- Experimental raw DEFLATE path requiring an exact, bounded output size.
See Zip.Spec.PipelineBlocks for equivalence of the two concrete wrappers. -/
@[inline] def inflateRawPipelineWith
    (stored : BitReader → ByteArray → Nat → Nat → Except String (ByteArray × Nat × BitReader))
    (data : ByteArray) (startPos : Nat := 0)
    (maxOutputSize : Nat := 1024 * 1024 * 1024) (sizeHint : Nat := 0) :
    Except String (ByteArray × Nat) := do
  if sizeHint > maxOutputSize then throw "Inflate: sizeHint exceeds maximum output size"
  -- The cursor tail checks maxOut before set!, so bound it by the
  -- allocation even if the caller passes a larger policy cap.
  if sizeHint < 16384 then return ← inflateRawFastU data startPos sizeHint sizeHint
  let br : BitReader := { data, pos := startPos, bitOff := 0 }
  let (output, outPos, endPos) ←
    InflateBuf.inflateLoopFused stored br (ByteArray.presize sizeHint) 0 sizeHint data.size
  if outPos ≠ output.size then
    throw s!"Inflate: fast decode produced {outPos} bytes, sizeHint was {output.size}"
  return (output, endPos)

def inflateRawPipeline (data : ByteArray) (startPos : Nat := 0)
    (maxOutputSize : Nat := 1024 * 1024 * 1024) (sizeHint : Nat := 0) :=
  inflateRawPipelineWith InflateBuf.decodeStoredCur data startPos maxOutputSize sizeHint

def inflateRawPipelineBulk (data : ByteArray) (startPos : Nat := 0)
    (maxOutputSize : Nat := 1024 * 1024 * 1024) (sizeHint : Nat := 0) :=
  inflateRawPipelineWith InflateBuf.decodeStoredBulk data startPos maxOutputSize sizeHint

end Inflate
end Zip.Native
