import Zip.Spec.PipelineMatch
import Zip.Spec.PipelineFields

namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot Inflate

def extra (b : UInt64) (used width : USize) :=
  (b.toUSize >>> (used-width)) &&& ((1 <<< width)-1)

theorem extra_eq (b : UInt64) (u x : USize) (n m : Nat)
    (hu : u.toNat = n+m) (hx : x.toNat = m) (hm : m ≤ 13) (hn : n+m ≤ 31) :
    (extra b u x).toNat = field (b >>> n.toUInt64) m := by
  have he : (u-x).toNat = n := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega
  rw [extra, extra_word _ _ _ (by omega) (by omega), he, hx]; rfl

def width (e : UInt32) := ((e >>> 5) &&& 15).toUSize
def value (e : UInt32) (b : UInt64) :=
  (e >>> 9).toUSize + extra b (Decoder.cost e) (width e)

theorem half_value (base x n : UInt32) (b : UInt64) (hb : base.toNat ≤ 32768)
    (hx : x.toNat ≤ 13) (hn : 0 < n.toNat) (hc : n.toNat ≤ 15) :
    let e := packHalf base x n
    e ≠ 0 ∧ e >>> 30 = 0 ∧ (Decoder.cost e).toNat = n.toNat + x.toNat ∧
    (value e b).toNat = base.toNat + field (b >>> n.toNat.toUInt64) x.toNat := by
  obtain ⟨hz,tag,bas,ex,tr⟩ := half_fields base x n hb hx hn hc
  refine ⟨hz,tag,(UInt32.toNat_toUSize _).trans tr,?_⟩
  have val := extra_eq b (Decoder.cost (packHalf base x n)) (width (packHalf base x n))
    n.toNat x.toNat ((UInt32.toNat_toUSize _).trans tr)
    ((UInt32.toNat_toUSize _).trans ex) hx (by omega)
  rw [value,USize.toNat_add, val, UInt32.toNat_toUSize, bas, Nat.mod_eq_of_lt]
  have := field_lt (b >>> n.toNat.toUInt64) _ hx
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  rw [← USize.size_eq_two_pow]; have := USize.le_size; omega

namespace Match
variable (r : Match)

def wholeCode (b : UInt64) := packRun distBase[r.d.toNat]!.toUInt32
  (r.len b - 3).toUInt32 distExtra[r.d.toNat]!.toUInt32 r.used.toUInt32

def splitCode := packHalf lengthBase[r.l.toNat-257]!.toUInt32
  lengthExtra[r.l.toNat-257]!.toUInt32 r.n.toUInt32
def backCode := packHalf distBase[r.d.toNat]!.toUInt32
  distExtra[r.d.toNat]!.toUInt32 r.m.toUInt32

theorem split_fields (b : UInt64) :
    r.splitCode ≠ 0 ∧ r.splitCode >>> 30 = 0 ∧ (Decoder.cost r.splitCode).toNat = r.start ∧
      (value r.splitCode b).toNat = r.len b := by
  have hl := r.lengths
  have hn : r.n.toUInt32.toNat = r.n := by simp [Nat.toUInt32]; have := r.ln; omega
  have h := half_value lengthBase[r.l.toNat-257]!.toUInt32
    lengthExtra[r.l.toNat-257]!.toUInt32 r.n.toUInt32 b
    (by rw [UInt16.toNat_toUInt32]; have := Nat.two_pow_pos r.x; omega)
    (by rw [UInt8.toNat_toUInt32]; exact Nat.le_trans hl.1 (by decide)) (by rw [hn]; exact r.hn) (by rw [hn]; exact r.ln)
  rw [hn,UInt16.toNat_toUInt32,UInt8.toNat_toUInt32] at h
  exact h

theorem back_fields (b : UInt64) :
    r.backCode ≠ 0 ∧ r.backCode >>> 30 = 0 ∧ (Decoder.cost r.backCode).toNat = r.m+r.y ∧
      (value r.backCode (b >>> r.start.toUInt64)).toNat = r.dist b := by
  have hd := r.distances
  have hm : r.m.toUInt32.toNat = r.m := by simp [Nat.toUInt32]; have := r.dm; omega
  have h := half_value distBase[r.d.toNat]!.toUInt32
    distExtra[r.d.toNat]!.toUInt32 r.m.toUInt32 (b >>> r.start.toUInt64)
    (by rw [UInt16.toNat_toUInt32]; have := Nat.two_pow_pos r.y; omega)
    (by rw [UInt8.toNat_toUInt32]; exact hd.1) (by rw [hm]; exact r.hm) (by rw [hm]; exact r.dm)
  rw [hm,UInt16.toNat_toUInt32,UInt8.toNat_toUInt32] at h
  exact h

theorem whole_fields (b : UInt64) (hs : r.start+r.m ≤ 11) (hl : r.len b ≤ 32) :
    let e := r.wholeCode b
    e >>> 30 = 3 ∧ (e &&& 31).toNat = r.used ∧
      (runLength e).toNat = r.len b ∧ (runDistance e b).toNat = r.dist b := by
  have hy := r.distances
  have hb := r.bounds b
  have hu : r.used ≤ 24 := by unfold used; omega
  have hu' : r.used.toUInt32.toNat = r.used := by simp [Nat.toUInt32]; omega
  have hl' : (r.len b - 3).toUInt32.toNat = r.len b - 3 := by simp [Nat.toUInt32]; omega
  obtain ⟨tag,db,lx,dy,total⟩ := run_fields distBase[r.d.toNat]!.toUInt32 (r.len b-3).toUInt32
    distExtra[r.d.toNat]!.toUInt32 r.used.toUInt32
    (by rw [UInt16.toNat_toUInt32]; exact UInt16.toNat_lt _)
    (by rw [hl']; omega) (by rw [UInt8.toNat_toUInt32]; exact hy.1) (by rwa [hu'])
  rw [UInt16.toNat_toUInt32] at db
  rw [hl'] at lx
  rw [UInt8.toNat_toUInt32] at dy
  rw [hu'] at total
  refine ⟨tag,total,?_,?_⟩
  · rw [runLength, USize.toNat_add, UInt32.toNat_toUSize, wholeCode, lx,
        USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 3 < 2^32) USize.le_size),
        Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; have := USize.le_size; omega)]
    omega
  · have ex := extra_eq b (Decoder.cost (r.wholeCode b)) (width (r.wholeCode b)) (r.start+r.m) r.y
      (by rw [Decoder.cost,UInt32.toNat_toUSize,wholeCode,total,used,Nat.add_assoc])
      ((UInt32.toNat_toUSize _).trans dy) hy.1 (by omega)
    rw [← Decoder.pair_shift _ (by omega : r.start+r.m < 64)] at ex
    change (((r.wholeCode b >>> 14) &&& 65535).toUSize +
      extra b (Decoder.cost (r.wholeCode b)) (width (r.wholeCode b))).toNat = _
    rw [USize.toNat_add, UInt32.toNat_toUSize, ex, wholeCode, db]
    change r.dist b % 2^System.Platform.numBits = _
    rw [Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; have := USize.le_size; omega)]

end Match

namespace Decoder
variable (D : Decoder)
def splitOut (a : ByteArray) (p d n : USize) (room : p.toNat+299 ≤ a.size) :
    Except String (ByteArray × USize) :=
  if d > p then .error "Inflate: distance exceeds cursor"
  else .ok (copyRun a p d n room,p+n)

theorem split_effect {k q c av : Nat} {b : UInt64} {r : Match}
    (h : WideBufCorr D.data k q b c av) (reads : r.Reads D b c)
    {a : ByteArray} {p : USize} (ha : a.size < USize.size) (room : p.toNat+299 ≤ a.size)
    (d n : USize) (hd : d.toNat = r.dist b) (hn : n.toNat = r.len b) :
    D.Effect q b c k av a p r.used (splitOut a p d n room) := by
  have hb := r.bounds b
  apply D.match_effect h reads ha room
  · intro hw
    have hw' : d ≤ p := USize.le_iff_toNat_le.mpr (by omega)
    rw [splitOut, ite_eq_right (USize.not_lt.mpr hw'), ← hd, ← hn]
    refine ⟨_,_,rfl,?_,copyRun_eq (Same.refl (by omega)) (by omega) hw' (by omega) room⟩
    rw [USize.toNat_add,Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)]
  · intro he
    simp only [splitOut, show d > p from USize.lt_iff_toNat_lt.mpr (by omega), ↓reduceIte]
    exact ⟨_,rfl⟩

theorem run_effect {k q c av : Nat} {b : UInt64} {r : Match}
    (h : WideBufCorr D.data k q b c av) (reads : r.Reads D b c)
    {a : ByteArray} {p : USize} (ha : a.size < USize.size) (room : p.toNat+299 ≤ a.size)
    (hs : r.start+r.m ≤ 11) (hl : r.len b ≤ 32) (hd : r.len b ≤ r.dist b) :
    D.Effect q b c k av a p (r.wholeCode b &&& 31).toNat (whole a p (r.wholeCode b) b room) := by
  obtain ⟨tag,total,hn,hw⟩ := r.whole_fields b hs hl
  rw [total]
  have hb := r.bounds b
  apply D.match_effect h reads ha room
  · intro hd'
    have hq : runDistance (r.wholeCode b) b ≤ p := USize.le_iff_toNat_le.mpr (by omega)
    have eq := whole_match (Same.refl (a := a) (p := p.toNat) (by omega)) ha room _ b tag
      _ _ rfl rfl hq (by omega) (by omega) (by omega)
    unfold ByteArray.copyWithinAtU at eq
    rwa [hn,hw] at eq
  · intro he
    exact ⟨_, whole_bad_distance room _ b tag (USize.lt_iff_toNat_lt.mpr (by omega))⟩

end Decoder
end Zip.Native.Pipeline
