import Zip.Spec.PipelineHot
namespace Zip.Native.Pipeline
open InflateBuf HuffTree
private theorem subIndex (bits : UInt64) :
    ((bits.toUSize >>> 11) &&& 15).toNat = ((bits >>> 11) &&& 15).toNat := by
  rcases System.Platform.numBits_eq with hb | hb <;>
    simp only [USize.toNat_and, USize.toNat_shiftRight, UInt64.toNat_toUSize,
      USize.toNat_ofNat, UInt64.toNat_and, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat, hb] <;>
    change (((_ % _) >>> 11) &&& (2 ^ 4 - 1)) = ((_ >>> 11) &&& (2 ^ 4 - 1)) <;>
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] <;> omega

private theorem offset (bits : UInt64) (sym : UInt16) (h : sym ≠ 0) :
    (sym.toUSize - (1 : USize) + ((bits.toUSize >>> 11) &&& 15)).toNat =
      sym.toNat - 1 + ((bits >>> 11) &&& 15).toNat := by
  have hn : 1 ≤ sym.toNat := Nat.pos_of_ne_zero (fun he => h (UInt16.toNat_inj.mp he))
  have hm : ((bits >>> 11) &&& 15).toNat ≤ 15 := by
    rw [UInt64.toNat_and]; exact Nat.and_le_right
  rw [USize.toNat_add, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr
    (by rw [UInt16.toNat_toUSize, USize.toNat_one]; exact hn)),
    UInt16.toNat_toUSize, USize.toNat_one, subIndex]
  apply Nat.mod_eq_of_lt
  rw [← USize.size_eq_two_pow]
  have := USize.le_size
  have := sym.toNat_lt
  omega

theorem resolve_eq (t : DecodeTable) (ld : LongDecode) (bits : UInt64) :
    resolve t ld bits =
    let e := t.entryAt (bits &&& 2047).toNat
    if unpackLen e = 0 ∧ unpackSym e ≠ 0 then
      ld.subs[(unpackSym e).toNat - 1 + ((bits >>> 11) &&& 15).toNat]!
    else e := by
  rw [resolve, ← and_0x7FF_toUSize_eq_toUSize_and, and_0x7FF_toUSize_toNat_eq]
  generalize t.entryAt _ = e
  by_cases hl : unpackLen e = 0
  · by_cases hs : unpackSym e = 0
    · simp [hl, hs]
    · dsimp only; rw [offset bits _ hs]; simp [hl, hs]
  · simp [hl]

/-- Compare one canonical symbol including long-code subdivision. A zero
length is the escape to Kim's invalid-code error. -/
theorem resolve_canon (t : DecodeTable) (ld : LongDecode) (bits : UInt64) (cnt : Nat)
    (enough : (unpackLen (resolve t ld bits)).toNat ≤ cnt) :
    decodeSymCanon ld t 15 bits cnt =
    let e := resolve t ld bits
    let len := (unpackLen e).toNat
    if len = 0 then .error "Inflate: invalid Huffman code"
    else .ok (unpackSym e, bits >>> len.toUInt64, cnt-len, len) := by
  rw [resolve_eq] at enough ⊢
  unfold decodeSymCanon subLookup
  dsimp only
  generalize t.entryAt _ = e at enough ⊢
  have hlen : (unpackLen e).toNat = 0 ↔ unpackLen e = 0 :=
    @UInt8.toNat_inj (unpackLen e) 0
  have hsym : (unpackSym e).toNat = 0 ↔ unpackSym e = 0 :=
    @UInt16.toNat_inj (unpackSym e) 0
  by_cases hl : unpackLen e = 0
  · by_cases hs : unpackSym e = 0
    · simp [hl, hs]
    · simp only [hl, hs, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        UInt8.toNat_zero, BEq.rfl, Bool.true_or, hsym, beq_iff_eq] at enough ⊢
      simp only [not_true_eq_false, ↓reduceIte, show fastBits.toUInt64 = 11 by decide,
        show (2 ^ (15-fastBits) - 1 : Nat).toUInt64 = 15 by decide, Nat.not_lt.mpr enough]
  · simp only [hl, false_and, ↓reduceIte] at enough
    simp [hl, hlen, Nat.not_lt.mpr enough]

theorem resolve_bound (t : DecodeTable) (ld : LongDecode)
    (bound : ∀ b n s bb c used, decodeSymCanon ld t 15 b n = .ok (s,bb,c,used) → used ≤ 15)
    (bits : UInt64) : (unpackLen (resolve t ld bits)).toNat ≤ 15 := by
  have h := resolve_canon t ld bits 255 (by have := (unpackLen (resolve t ld bits)).toNat_lt; omega)
  dsimp only at h
  split at h
  · omega
  · exact bound _ _ _ _ _ _ h

theorem readMain_lookup (steps : Array UInt32) (hs : steps.size = 2048) (b : UInt64) :
    readMain steps 2047 (fun _ => hs) b = lookup steps 2047 b := by
  simp (config := {decide := true}) only [readMain, ↓reduceDIte, lookup]
  rw [getElem!_pos _ _ (by rw [hs]; exact toUSize_and_0x7FF_toNat_lt b)]
  rfl

theorem readMain_step (lit dist : DecodeTable) (ld : LongDecode) (b : UInt64) :
    readMain (buildSteps lit dist ld 11) 2047 (fun _ => Hot.table_size _ _ _) b =
      stepFor lit dist ld 11 (b.toUSize &&& 2047) := by
  rw [readMain_lookup _ (Hot.table_size _ _ _), Hot.lookup_eq]

end Zip.Native.Pipeline
