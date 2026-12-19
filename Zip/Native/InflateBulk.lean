import Zip.Native.InflateFast

namespace Zip.Native
open ZipCommon (BitReader)
namespace InflateBuf

/-- Read stored payload directly into the cursor buffer, avoiding the temporary
slice and per-byte writes. Keep the logical set! behavior on a bad size hint. -/
def decodeStoredBulk (br : BitReader) (output : ByteArray) (outPos : Nat)
    (maxOut : Nat) : Except String (ByteArray × Nat × BitReader) := do
  let (len, br) ← br.readUInt16LE
  let (nlen, br) ← br.readUInt16LE
  if len ^^^ nlen != 0xFFFF then
    throw "Inflate: stored block length check failed"
  if outPos + len.toNat > maxOut then
    throw "Inflate: output exceeds maximum size"
  let r := br.alignToByte
  let n := len.toNat
  if r.pos + n > r.data.size then throw "BitReader: unexpected end of input reading bytes"
  let out := if outPos + n ≤ output.size then
      r.data.copySlice r.pos output outPos n
    else storedCopyLoop output (r.data.extract r.pos (r.pos+n)) outPos 0 n
  return (out, outPos + n, { r with pos := r.pos + n })

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
def inflateLoopBulk (br : BitReader) (output : ByteArray) (outPos : Nat)
    (maxOut dataSize : Nat) : Except String (ByteArray × Nat × Nat) := do
  let (bfinal, br₁) ← br.readBits 1
  let (btype, br₂) ← br₁.readBits 2
  let (output', outPos', br') ← match btype with
    | 0 => do
      let (o, p, b) ← decodeStoredBulk br₂ output outPos maxOut
      pure (o, p, b)
    | 1 =>
      decodeHuffmanCurTablesU br₂ output outPos
        Inflate.fixedLitTF.1 Inflate.fixedDistTF.1 Inflate.fixedLitTF.2 Inflate.fixedDistTF.2 maxOut
        (HuffTree.buildTreeFreeWithCount_size Inflate.fixedLitLengths Inflate.fixedLitCount 15)
    | 2 => do
      let (litLens, distLens, br₃) ← Inflate.decodeDynamicLengthsOnly br₂
      let litCount := HuffTree.countLengthsFast litLens 15
      let distCount := HuffTree.countLengthsFast distLens 15
      let litTF := HuffTree.buildTreeFreeWithCount litLens litCount 15
      let distTF := HuffTree.buildTreeFreeWithCount distLens distCount 15
      decodeHuffmanCurTablesU br₃ output outPos litTF.1 distTF.1 litTF.2 distTF.2 maxOut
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
      inflateLoopBulk br' output' outPos' maxOut dataSize
  termination_by dataSize * 8 - br.bitPos
  decreasing_by all_goals omega

end InflateBuf

namespace Inflate
def inflateRawBulk (data : ByteArray) (startPos : Nat := 0)
    (maxOutputSize : Nat := 1024 * 1024 * 1024) (sizeHint : Nat := 0) :
    Except String (ByteArray × Nat) := do
  if sizeHint > maxOutputSize then throw "Inflate: sizeHint exceeds maximum output size"
  let br : BitReader := { data, pos := startPos, bitOff := 0 }
  let (output, outPos, endPos) ←
    InflateBuf.inflateLoopBulk br (ByteArray.presize sizeHint) 0 maxOutputSize data.size
  if outPos ≠ output.size then
    throw s!"Inflate: fast decode produced {outPos} bytes, sizeHint was {output.size}"
  return (output, endPos)

end Inflate
end Zip.Native
