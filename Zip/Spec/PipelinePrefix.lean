import Zip.Native.InflatePipeline
import Zip.Spec.InflateFastCorrect

namespace Zip.Native.Pipeline

/-- Memory after the cursor is scratch. A relation at a cursor also records
the bounds needed to turn it back into literal equality at the end. -/
structure Same (p : Nat) (a b : ByteArray) : Prop where
  size : a.size = b.size
  room : p ≤ a.size
  byte : ∀ i, i < p → a[i]! = b[i]!

namespace Same
variable {a b c : ByteArray} {p : Nat}

theorem refl (h : p ≤ a.size) : Same p a a := ⟨rfl, h, fun _ _ => rfl⟩

theorem symm (h : Same p a b) : Same p b a :=
  ⟨h.size.symm, h.size ▸ h.room, fun i hi => (h.byte i hi).symm⟩

theorem trans (h : Same p a b) (g : Same p b c) : Same p a c :=
  ⟨h.size.trans g.size, h.room, fun i hi => (h.byte i hi).trans (g.byte i hi)⟩

theorem finish (h : Same p a b) (he : p = a.size) : a = b :=
  ByteArray.ext_getElem! h.size (fun i hi => h.byte i (he.symm ▸ hi))

theorem extract (h : Same p a b) : a.extract 0 p = b.extract 0 p := by
  have := h.size
  have := h.room
  apply ByteArray.ext_getElem!
  · simp only [ByteArray.size_extract]; omega
  intro i hi
  rw [ByteArray.size_extract] at hi
  rw [ByteArray.getElem!_extract _ _ _ _ (by omega), ByteArray.getElem!_extract _ _ _ _ (by omega)]
  exact h.byte _ (by omega)

theorem scratch (h : Same p a b) (i : Nat) (v : UInt8) (hp : p ≤ i) :
    Same p (a.set! i v) b := by
  refine ⟨(ByteArray.size_set! ..).trans h.size, by simpa using h.room, ?_⟩
  intro j hj
  rw [ByteArray.getElem!_set!, ite_eq_right (by omega)]
  exact h.byte j hj

theorem lit (h : Same p a b) (v : UInt8) (hp : p < a.size) :
    Same (p+1) (a.set! p v) (b.set! p v) := by
  have := h.size
  refine ⟨by simp only [ByteArray.size_set!, h.size], by rw [ByteArray.size_set!]; omega, ?_⟩
  intro i hi
  rw [ByteArray.getElem!_set!, ByteArray.getElem!_set!]
  by_cases he : i = p
  · simp [he, hp, show p < b.size by omega]
  · simpa [he] using h.byte i (by omega)

theorem copy (h : Same p a b) {d n : Nat} (hd : 0 < d) (hle : d ≤ p) (hr : p+n ≤ a.size) :
    Same (p+n) (a.copyWithinAt p d n) (b.copyWithinAt p d n) := by
  have := h.size
  refine ⟨by rw [copyWithinAt_size, copyWithinAt_size, h.size], by rwa [copyWithinAt_size], ?_⟩
  intro i hi
  rw [ByteArray.copyWithinAt, ite_eq_right (by omega), ByteArray.copyWithinAt,
    ite_eq_right (by omega)]
  by_cases hip : i < p
  · rw [copyWithinAtGo_getElem!_lt _ _ _ _ _ _ (by omega),
      copyWithinAtGo_getElem!_lt _ _ _ _ _ _ (by omega)]
    exact h.byte _ hip
  rw [copyWithinAtGo_getElem!_written _ _ _ _ _ _ hd hle hr (by omega) hi,
      copyWithinAtGo_getElem!_written _ _ _ _ _ _ hd hle (by omega) (by omega) hi]
  have := Nat.mod_lt (i-p) hd
  exact h.byte _ (by omega)

theorem scratch32 (h : Same p a b) (off : USize) (v : UInt32)
    (hr : off.toNat + 4 ≤ a.size) (hp : p ≤ off.toNat) :
    Same p (a.usetUInt32LE off v hr) b := by
  unfold ByteArray.usetUInt32LE
  refine scratch ?_ _ _ (by omega)
  refine scratch ?_ _ _ (by omega)
  refine scratch ?_ _ _ (by omega)
  exact h.scratch _ _ hp

theorem one (off : USize) (h : Same off.toNat a b) (v : UInt32)
    (hr : off.toNat + 4 ≤ a.size) :
    Same (off.toNat+1) (a.usetUInt32LE off v hr) (b.set! off.toNat v.toUInt8) := by
  unfold ByteArray.usetUInt32LE
  refine scratch ?_ _ _ (by omega)
  refine scratch ?_ _ _ (by omega)
  refine scratch ?_ _ _ (by omega)
  exact h.lit _ (by omega)

theorem two (off : USize) (h : Same off.toNat a b) (v : UInt32)
    (hr : off.toNat + 4 ≤ a.size) :
    Same (off.toNat+2) (a.usetUInt32LE off v hr)
      ((b.set! off.toNat v.toUInt8).set! (off.toNat+1) (v >>> 8).toUInt8) := by
  unfold ByteArray.usetUInt32LE
  refine scratch ?_ _ _ (by omega)
  refine scratch ?_ _ _ (by omega)
  exact (h.lit _ (by omega)).lit _ (by rw [ByteArray.size_set!]; omega)

theorem scratch64 (h : Same p a b) (off : USize) (v : UInt64)
    (hr : off.toNat + 8 ≤ a.size) (hp : p ≤ off.toNat) :
    Same p (a.usetUInt64LE off v hr) b := by
  refine ⟨by rw [ByteArray.size_usetUInt64LE, h.size],
    by rw [ByteArray.size_usetUInt64LE]; exact h.room, ?_⟩
  intro i hi
  rw [ByteArray.getElem!_usetUInt64LE]
  repeat' rw [ite_eq_right (by omega)]
  exact h.byte _ hi

theorem short (off dist : USize) (h : Same off.toNat a b)
    (hd : dist ≤ off) (n : Nat) (hlen : n ≤ 8) (hnd : n ≤ dist.toNat)
    (hpos : 0 < dist.toNat) (hr : off.toNat + 8 ≤ a.size) :
    Same (off.toNat+n)
      (a.usetUInt64LE off (a.ugetUInt64LE (off-dist)
        (by rw [USize.toNat_sub_of_le _ _ hd]; omega)) hr)
      (b.copyWithinAt off.toNat dist.toNat n) := by
  have hs := h.size
  have hd' := USize.le_iff_toNat_le.mp hd
  refine ⟨by rw [ByteArray.size_usetUInt64LE, copyWithinAt_size, hs],
    by rw [ByteArray.size_usetUInt64LE]; omega, ?_⟩
  intro i hi
  rw [ByteArray.copyWithinAt, ite_eq_right (by omega)]
  by_cases hip : i < off.toNat
  · rw [copyWithinAtGo_getElem!_lt _ _ _ _ _ _ (by omega)]
    exact (h.scratch64 off _ hr (by omega)).byte i hip
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hip)
  rw [ByteArray.getElem!_usetUInt64LE_at _ _ _ _ _ (by omega),
    ByteArray.ugetUInt64LE_byte _ _ _ _ (by omega), USize.toNat_sub_of_le _ _ hd,
    copyWithinAtGo_getElem!_written _ _ _ _ _ _ hpos hd' (by omega) (by omega) hi,
    Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (show k < dist.toNat by omega)]
  exact h.byte _ (by omega)

end Same
end Zip.Native.Pipeline

namespace Zip.Native.Pipeline

/-- Simulation for the actual split-match writer. It also covers overlapping
back-references via the fallback, and permits unrelated scratch suffixes. -/
theorem copyRun_eq {a b : ByteArray} {p d n : USize} (h : Same p.toNat a b)
    (hd : 0 < d.toNat) (hw : d ≤ p) (hn : n.toNat ≤ 258)
    (room : p.toNat + 299 ≤ a.size) :
    Same (p.toNat + n.toNat) (InflateBuf.copyRun a p d n room)
      (b.copyWithinAtU p d n) := by
  unfold InflateBuf.copyRun ByteArray.copyWithinAtU
  split
  · rename_i hs
    have lo := USize.le_iff_toNat_le.mp hs.1
    have hi := USize.le_iff_toNat_le.mp hs.2.1
    rw [USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 8 < 2^32) USize.le_size)] at lo hi
    exact h.short p d hw _ (by omega) (by omega) hd (by omega)
  · exact h.copy hd (USize.le_iff_toNat_le.mp hw) (by omega)

end Zip.Native.Pipeline
