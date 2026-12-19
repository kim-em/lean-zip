import Zip.Spec.PipelinePrefix
namespace Zip.Native.Pipeline
open InflateBuf

def Writes (r : Except String (ByteArray × USize)) (q : Nat) (b : ByteArray) : Prop :=
  ∃ a p, r = .ok (a,p) ∧ p.toNat = q ∧ Same q a b

variable {a b : ByteArray} {p : USize}
    (h : Same p.toNat a b) (ha : a.size < USize.size)
    (room : p.toNat + 299 ≤ a.size) (e : UInt32) (bits : UInt64)

private theorem add_ok (p n : USize) (hr : p.toNat+n.toNat < USize.size) :
    (p+n).toNat = p.toNat+n.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; exact hr)]

private theorem literal {c : UInt32} {b' : ByteArray} (hc : c = 1 ∨ c = 2)
    (tag : e >>> 30 = c) (ha : a.size < USize.size)
    (hw : Same (p.toNat+c.toNat) (a.usetUInt32LE p (e >>> 8) (by omega)) b') :
    Writes (whole a p e bits room) (p.toNat+c.toNat) b' := by
  have hm : (c &&& (c >>> 1)).toUSize = 0 := by
    apply USize.toNat_inj.mp
    rw [UInt32.toNat_toUSize, USize.toNat_zero]
    rcases hc with rfl|rfl <;> decide
  have ht : c ≠ 3 := by rcases hc with rfl|rfl <;> decide
  have hn : c.toNat ≤ 2 := by rcases hc with rfl|rfl <;> decide
  have hp : (p+c.toUSize).toNat = p.toNat+c.toNat := by
    rw [add_ok, UInt32.toNat_toUSize]; rw [UInt32.toNat_toUSize]; omega
  unfold whole
  simp only [tag, hm, USize.sub_zero, USize.not_zero, USize.and_neg_one, USize.and_zero,
    USize.zero_or, USize.add_zero, beq_iff_eq, ht, ↓reduceIte]
  split
  · rename_i high
    have hi := of_decide_eq_true (Bool.and_eq_true_iff.mp high).2
    rw [ite_eq_right (USize.not_lt.mpr (USize.le_of_lt hi))]
    split
    · refine ⟨_, _, rfl, hp, ?_⟩
      exact hw.scratch64 _ _ _ (by omega)
    · refine ⟨_, _, rfl, hp, ?_⟩
      simp [ByteArray.copyWithinAtU, ByteArray.copyWithinAt, ByteArray.copyWithinAtGo]
      exact hw
  · exact ⟨_, _, rfl, hp, hw⟩

include h ha in
theorem whole_one (tag : e >>> 30 = 1) :
    Writes (whole a p e bits room) (p.toNat+1) (b.set! p.toNat (e >>> 8).toUInt8) :=
  literal room e bits (.inl rfl) tag ha (Same.one _ h _ _)

include h ha in
theorem whole_two (tag : e >>> 30 = 2) :
    Writes (whole a p e bits room) (p.toNat+2)
      ((b.set! p.toNat (e >>> 8).toUInt8).set! (p.toNat+1) ((e >>> 8) >>> 8).toUInt8) :=
  literal room e bits (.inr rfl) tag ha (Same.two _ h _ _)

def runLength (e : UInt32) := ((e >>> 9) &&& 31).toUSize + 3
def runDistance (e : UInt32) (bits : UInt64) :=
  let used := (e &&& 31).toUSize
  let y := ((e >>> 5) &&& 15).toUSize
  ((e >>> 14) &&& 65535).toUSize + ((bits.toUSize >>> (used-y)) &&& ((1 <<< y)-1))

include h ha in
theorem whole_match (tag : e >>> 30 = 3) (d n : USize)
    (hd : runDistance e bits = d) (hn : runLength e = n)
    (hw : d ≤ p) (hpos : 0 < d.toNat) (hnd : n.toNat ≤ d.toNat) (hlen : n.toNat ≤ 32) :
    Writes (whole a p e bits room) (p.toNat+n.toNat) (b.copyWithinAtU p d n) := by
  have hp := add_ok p n (by omega)
  have hm : ((3 : UInt32) &&& ((3 : UInt32) >>> 1)).toUSize = 1 := by
    apply USize.toNat_inj.mp
    rw [UInt32.toNat_toUSize, USize.toNat_one]
    decide
  have hnot : ~~~(-1 : USize) = 0 := by rw [← USize.not_zero, USize.not_not]
  unfold runDistance at hd
  unfold runLength at hn
  simp only [whole, tag, hm, USize.zero_sub, hnot, USize.and_neg_one, USize.and_zero,
    USize.or_zero, USize.add_zero, hd, hn, beq_iff_eq, ↓reduceIte, show ¬ d > p from USize.not_lt.mpr hw]
  split
  · have hs := h.scratch32 p (e >>> 8) (by omega) (Nat.le_refl _)
    split
    · rename_i good
      have h8 := USize.le_iff_toNat_le.mp good.2.2
      rw [USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 8 < 2^32) USize.le_size)] at h8
      refine ⟨_, _, rfl, hp, ?_⟩
      exact hs.short p d hw _ h8 hnd hpos good.2.1
    · refine ⟨_, _, rfl, hp, ?_⟩
      exact hs.copy hpos (USize.le_iff_toNat_le.mp hw) (by have := hs.size; have := h.size; omega)
  · exact ⟨_, _, rfl, hp, copyRun_eq h hpos hw (by omega) room⟩

theorem whole_bad_distance (tag : e >>> 30 = 3) (bad : runDistance e bits > p) :
    whole a p e bits room = .error "Inflate: distance exceeds cursor" := by
  have hm : ((3 : UInt32) &&& ((3 : UInt32) >>> 1)).toUSize = 1 := by
    apply USize.toNat_inj.mp
    rw [UInt32.toNat_toUSize, USize.toNat_one]
    decide
  have hnot : ~~~(-1 : USize) = 0 := by rw [← USize.not_zero, USize.not_not]
  unfold runDistance at bad
  simp only [whole, tag, hm, USize.zero_sub, hnot, USize.and_neg_one, USize.and_zero,
    USize.or_zero, USize.add_zero, beq_iff_eq, ↓reduceIte, bad]
  split <;> rfl

end Zip.Native.Pipeline
