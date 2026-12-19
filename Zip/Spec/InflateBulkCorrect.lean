import Zip.Native.InflateBulk
import Zip.Spec.InflateFastCorrect

namespace Zip.Native
open ZipCommon (BitReader)
open InflateBuf

-- Local copy of the private helper in InflateFastCorrect.
private theorem getElem!_ba_append (a b : ByteArray) (j : Nat) :
    (a ++ b)[j]! = if j < a.size then a[j]! else b[j - a.size]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos (a ++ b) j (by rw [ByteArray.size_append]; omega),
      getElem!_pos a j hj, ByteArray.getElem_append_left hj, ite_eq_left hj]
  · rw [ite_eq_right hj]
    by_cases hj2 : j - a.size < b.size
    · rw [getElem!_pos (a ++ b) j (by rw [ByteArray.size_append]; omega),
        getElem!_pos b (j - a.size) hj2, ByteArray.getElem_append_right (by omega)]
    · rw [getElem!_neg (a ++ b) j (by rw [ByteArray.size_append]; omega),
        getElem!_neg b (j - a.size) hj2]

theorem bulk_copy (src dst : ByteArray) (s p n : Nat)
    (hs : s+n ≤ src.size) (hp : p+n ≤ dst.size) :
    src.copySlice s dst p n = storedCopyLoop dst (src.extract s (s+n)) p 0 n := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_data, ByteArray.size_data,
      Nat.min_eq_left (by omega)]
  symm
  apply ByteArray.ext_getElem!
  · simp only [storedCopyLoop_size, ByteArray.size_append, ByteArray.size_extract]
    omega
  intro j hj
  rw [storedCopyLoop_size] at hj
  rw [storedCopyLoop_getElem!, getElem!_ba_append, getElem!_ba_append]
  simp only [ByteArray.size_append, ByteArray.size_extract]
  by_cases h : j < p
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ByteArray.getElem!_extract _ _ _ _ (by omega), Nat.zero_add]
  by_cases h' : j < p+n
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    congr 1
    omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ByteArray.getElem!_extract _ _ _ _ (by omega)]
  congr 1
  omega

theorem bulk_block : decodeStoredBulk = decodeStoredCur := by
  funext br buf p cap
  unfold decodeStoredBulk decodeStoredCur
  cases br.readUInt16LE with
  | error => rfl
  | ok r =>
    obtain ⟨len, r⟩ := r
    simp only [bind, Except.bind]
    cases r.readUInt16LE with
    | error => rfl
    | ok r =>
      obtain ⟨nl, r⟩ := r
      simp only [ZipCommon.BitReader.readBytes]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      split
      · rw [bulk_copy _ _ _ _ _ (by omega) (by omega)]
      · rfl

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem bulk_loop (br : BitReader) (buf : ByteArray) (p cap size : Nat) :
    inflateLoopBulk br buf p cap size = inflateLoopCurU br buf p cap size := by
  induction h : size * 8 - br.bitPos using Nat.strongRecOn generalizing br buf p with
  | ind n ih =>
    have step (b : BitReader) (out : ByteArray) (q : Nat)
        (h₁ : ¬ b.bitPos ≤ br.bitPos) (h₂ : ¬ size * 8 < b.bitPos) :
        inflateLoopBulk b out q cap size = inflateLoopCurU b out q cap size :=
      ih _ (by omega : size * 8 - b.bitPos < n) b out q rfl
    have guard (b : BitReader) (out : ByteArray) (q : Nat) :
        (if b.bitPos ≤ br.bitPos then throw "Inflate: no progress in inflate loop"
         else if size * 8 < b.bitPos then throw "Inflate: bit position out of range"
         else inflateLoopBulk b out q cap size) =
        (if b.bitPos ≤ br.bitPos then throw "Inflate: no progress in inflate loop"
         else if size * 8 < b.bitPos then throw "Inflate: bit position out of range"
         else inflateLoopCurU b out q cap size) := by
      split
      · rfl
      split
      · rfl
      exact step _ _ _ (by assumption) (by assumption)
    rw [inflateLoopBulk, inflateLoopCurU, bulk_block]
    simp only [dite_eq_ite, guard]
    rfl

theorem bulk_eq : @Inflate.inflateRawBulk = @Inflate.inflateRawFastU := by
  funext data start cap hint
  unfold Inflate.inflateRawBulk Inflate.inflateRawFastU
  simp only [bulk_loop]

end Zip.Native
