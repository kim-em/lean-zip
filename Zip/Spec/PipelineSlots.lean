import Zip.Spec.PipelineEnd
namespace Zip.Native.Pipeline
open InflateBuf HuffTree

/-- A short code read from a truncated window survives any high-bit completion. -/
def Stable (t : DecodeTable) : Prop :=
  ∀ i j, i < 2048 → j < 2048 → t.lenAt i ≠ 0 → (t.lenAt i).toNat ≤ 11 →
    i % 2^(t.lenAt i).toNat = j % 2^(t.lenAt i).toNat →
    t.lenAt j = t.lenAt i ∧ t.symAt j = t.symAt i

theorem stable_tree (t : HuffTree) : Stable t.buildTable := by
  intro i j hi hj
  rw [buildTable_lenAt _ _ hi, buildTable_lenAt _ _ hj, buildTable_symAt _ _ hi,
      buildTable_symAt _ _ hj]
  generalize he : tableEntry t i = e
  obtain ⟨s,n⟩ := e
  simp only
  intro hn hb hm
  have hp : 0 < n.toNat := Nat.pos_of_ne_zero (fun h => hn (UInt8.toNat_inj.mp h))
  have leaf := hasLeaf_of_tableEntry_go t i 0 s n he hb hp (by omega)
  rw [Nat.sub_zero, ← cwOf_mod, hm, cwOf_mod] at leaf
  have hit := tableEntry_go_of_hasLeaf t j 0 n.toNat s leaf (by simpa [fastBits] using hb)
  simp [tableEntry, hit]

theorem stable_treeFree (lens : Array UInt8)
    (hv : Huffman.Spec.ValidLengths (lens.toList.map UInt8.toNat) 15)
    (hb : lens.size ≤ UInt16.size) :
    Stable (buildTreeFreeWithCount lens (countLengthsFast lens 15) 15).1 := by
  intro i j hi hj
  rw [treeFree_lenAt_eq _ _ (by decide) hv hb _ hi,
      treeFree_lenAt_eq _ _ (by decide) hv hb _ hj]
  intro hn hlen hm
  obtain ⟨hl,hs⟩ := stable_tree (fromLengthsTree lens 15) i j hi hj hn hlen hm
  rw [treeFree_symAt_eq _ _ (by decide) hv hb _ hi hn,
      treeFree_symAt_eq _ _ (by decide) hv hb _ hj (hl.symm ▸ hn)]
  exact ⟨hl,hs⟩

def slot (b : UInt64) (n : USize) := ((b.toUSize &&& 2047) >>> n).toNat

theorem slot_eq (b : UInt64) (n : USize) (hn : n.toNat ≤ 11) :
    slot b n = (b.toNat / 2^n.toNat) % 2^(11-n.toNat) := by
  unfold slot
  rw [USize.toNat_shiftRight, ← and_0x7FF_toUSize_eq_toUSize_and, and_0x7FF_toUSize_toNat_eq,
      UInt64.toNat_and, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h|h <;> omega),
      Nat.shiftRight_eq_div_pow, show (2047 : UInt64).toNat = 2^11-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, ← Nat.mod_mul_right_div_self, ← Nat.pow_add,
      Nat.add_sub_of_le hn]

theorem second_slot (t : DecodeTable) (ht : Stable t) (b : UInt64) (n : USize)
    (hp : t.lenAt (slot b n) ≠ 0) (hb : n.toNat + (t.lenAt (slot b n)).toNat ≤ 11) :
    let j := ((b >>> n.toUInt64) &&& 2047).toNat
    t.lenAt j = t.lenAt (slot b n) ∧ t.symAt j = t.symAt (slot b n) := by
  have hn : n.toNat ≤ 11 := by omega
  have hs : slot b n < 2048 := by
    unfold slot
    rw [USize.toNat_shiftRight, ← and_0x7FF_toUSize_eq_toUSize_and, and_0x7FF_toUSize_toNat_eq,
      UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  refine ht _ _ hs (by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    hp (by omega) ?_
  generalize (t.lenAt (slot b n)).toNat = m at hb ⊢
  rw [slot_eq b n hn, UInt64.toNat_and, UInt64.toNat_shiftRight, USize.toNat_toUInt64,
      Nat.mod_eq_of_lt (by omega : n.toNat < 64), Nat.shiftRight_eq_div_pow,
      show (2047 : UInt64).toNat = 2^11-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : m ≤ 11-n.toNat)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : m ≤ 11))]

theorem second_decodes (t : DecodeTable) (ld : LongDecode) (ht : Stable t)
    (b : UInt64) (n : USize) (cnt : Nat) (hc : 11 ≤ cnt)
    (hp : t.lenAt (slot b n) ≠ 0) (hb : n.toNat + (t.lenAt (slot b n)).toNat ≤ 11) :
    let len := (t.lenAt (slot b n)).toNat
    decodeSymCanon ld t 15 (b >>> n.toUInt64) (cnt-n.toNat) =
      .ok (t.symAt (slot b n), (b >>> n.toUInt64) >>> len.toUInt64, cnt-n.toNat-len, len) := by
  obtain ⟨h1,h2⟩ := second_slot t ht b n hp hb
  have hn : (t.lenAt (slot b n)).toNat ≠ 0 := fun h => hp (UInt8.toNat_inj.mp h)
  rw [DecodeTable.lenAt_eq_unpackLen_entryAt] at h1
  rw [DecodeTable.symAt_eq_unpackSym_entryAt] at h2
  simp only [decodeSymCanon, h1, h2, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, hn,
    show ¬ (t.lenAt (slot b n)).toNat > cnt - n.toNat by omega, or_self, ↓reduceIte]

def literalWord (tag : UInt32) (x y : UInt16) (used : USize) : UInt32 :=
  (tag <<< 30) ||| (y.toUInt32 <<< 16) ||| (x.toUSize.toUInt32 <<< 8) ||| used.toUInt32

theorem literal_fields (tag : UInt32) (x y : UInt16) (used : USize)
    (ht : tag.toNat < 4) (hx : x < 256) (hy : y < 256) (hu : used.toNat ≤ 11) :
    let e := literalWord tag x y used
    e >>> 30 = tag ∧ (e &&& 31).toUSize = used ∧ (e >>> 8).toUInt8 = x.toUInt8 ∧
      ((e >>> 8) >>> 8).toUInt8 = y.toUInt8 := by
  rw [UInt16.lt_iff_toNat_lt] at hx hy
  change x.toNat < 256 at hx
  change y.toNat < 256 at hy
  have eq : (literalWord tag x y used).toNat =
      tag.toNat <<< 30 + (y.toNat <<< 16 + (x.toNat <<< 8 + used.toNat)) := by
    simp only [literalWord, UInt32.toNat_or, UInt32.toNat_shiftLeft,
      UInt16.toNat_toUInt32, USize.toNat_toUInt32, UInt16.toNat_toUSize,
      Nat.or_assoc]
    change (tag.toNat <<< 30) % 2^32 ||| ((y.toNat <<< 16) % 2^32 |||
      (((x.toNat % 2^32) <<< 8) % 2^32 ||| (used.toNat % 2^32))) = _
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : tag.toNat <<< 30 < 2^32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : y.toNat <<< 16 < 2^32),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2^32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : x.toNat <<< 8 < 2^32),
      Nat.mod_eq_of_lt (by omega : used.toNat < 2^32),
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : used.toNat < 2^8),
      ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega :
        x.toNat <<< 8 + used.toNat < 2^16),
      ← Nat.shiftLeft_add_eq_or_of_lt (by simp only [Nat.shiftLeft_eq]; omega :
        y.toNat <<< 16 + (x.toNat <<< 8 + used.toNat) < 2^30)]
  dsimp only
  simp only [← UInt32.toNat_inj, ← USize.toNat_inj, ← UInt8.toNat_inj,
    UInt32.toNat_toUSize, UInt32.toNat_toUInt8, UInt16.toNat_toUInt8, UInt32.toNat_and,
    UInt32.toNat_shiftRight, eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (31 : UInt32).toNat = 2^5-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (30 : UInt32).toNat % 32 = 30 by decide, show (8 : UInt32).toNat % 32 = 8 by decide]
  omega

abbrev idx (b : UInt64) := (b &&& 2047).toNat

theorem root_window (t : DecodeTable) (ld : LongDecode) (bits : UInt64)
    (h : t.lenAt (idx bits) ≠ 0) :
    resolve t ld (bits.toUSize &&& 2047).toUInt64 = t.entryAt (idx bits) := by
  have hm : (((bits.toUSize &&& 2047).toUInt64) &&& 2047).toNat = idx bits := by
    rw [UInt64.toNat_and, USize.toNat_toUInt64, ← and_0x7FF_toUSize_eq_toUSize_and,
      and_0x7FF_toUSize_toNat_eq, UInt64.toNat_and, Nat.and_assoc, Nat.and_self, idx, UInt64.toNat_and]
  rw [root_resolve, hm]
  rwa [hm, ← DecodeTable.lenAt_eq_unpackLen_entryAt]

def Picks (t : DecodeTable) (ld : LongDecode) (b : UInt64) (cnt : Nat) (s : UInt16) (n : Nat) :=
  decodeSymCanon ld t 15 b cnt = .ok (s, b >>> n.toUInt64, cnt-n,n)

inductive Literal (t : DecodeTable) (ld : LongDecode) (b : UInt64) (cnt : Nat) (e : UInt32) : Prop
  | one (x : UInt16) (n : Nat) (hx : x < 256) (hp : 0 < n) (hn : n ≤ 11)
      (first : Picks t ld b cnt x n) (tag : e >>> 30 = 1)
      (used : (e &&& 31).toNat = n) (byte : (e >>> 8).toUInt8 = x.toUInt8)
  | two (x y : UInt16) (n m : Nat) (hx : x < 256) (hy : y < 256)
      (hp : 0 < n) (hq : 0 < m) (hn : n+m ≤ 11)
      (first : Picks t ld b cnt x n) (second : Picks t ld (b >>> n.toUInt64) (cnt-n) y m)
      (tag : e >>> 30 = 2) (used : (e &&& 31).toNat = n+m)
      (byte : (e >>> 8).toUInt8 = x.toUInt8) (byte' : ((e >>> 8) >>> 8).toUInt8 = y.toUInt8)

theorem literal_slot (t d : DecodeTable) (ld : LongDecode) (ht : Stable t)
    (b : UInt64) (cnt : Nat) (hc : 11 ≤ cnt) (hp : t.lenAt (idx b) ≠ 0)
    (hn : (t.lenAt (idx b)).toNat ≤ 11) (hx : t.symAt (idx b) < 256) :
    Literal t ld b cnt (stepFor t d ld 11 (b.toUSize &&& 2047)) := by
  let x := t.symAt (idx b)
  let n := (t.lenAt (idx b)).toUSize
  have nn : n.toNat = (t.lenAt (idx b)).toNat := UInt8.toNat_toUSize _
  have nz : 0 < n.toNat := by
    rw [nn]
    exact Nat.pos_of_ne_zero (fun h => hp (UInt8.toNat_inj.mp h))
  have hnu : ¬ (n == 0 || decide (n > 11)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt, USize.lt_iff_toNat_lt,
      ← USize.toNat_inj, USize.toNat_zero,
      USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 11 < 2^32) USize.le_size)]
    omega
  have hxu : x.toUSize < 256 := by
    rw [USize.lt_iff_toNat_lt, UInt16.toNat_toUSize,
      USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 256 < 2^32) USize.le_size)]
    exact UInt16.lt_iff_toNat_lt.mp hx
  have hfirst : Picks t ld b cnt x n.toNat := by
    unfold Picks decodeSymCanon
    rw [nn]
    simp only [← DecodeTable.lenAt_eq_unpackLen_entryAt, ← DecodeTable.symAt_eq_unpackSym_entryAt,
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [ite_eq_right (show ¬ ((t.lenAt (idx b)).toNat = 0 ∨ (t.lenAt (idx b)).toNat > cnt) by omega)]
  simp only [stepFor, root_window t ld b hp, ← DecodeTable.lenAt_eq_unpackLen_entryAt,
    ← DecodeTable.symAt_eq_unpackSym_entryAt]
  unfold n at hnu
  unfold x at hxu
  rw [ite_eq_right hnu, ite_eq_left hxu]
  split
  · rename_i hit
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hit
    let m := t.lenAt (slot b n)
    let y := t.symAt (slot b n)
    have hm : m ≠ 0 := by
      intro hz
      apply hit.1.1
      change m.toUSize = 0
      rw [hz]; rfl
    have hm' : 0 < m.toNat := Nat.pos_of_ne_zero (fun h => hm (UInt8.toNat_inj.mp h))
    have hs : (n + m.toUSize).toNat = n.toNat + m.toNat := by
      rw [USize.toNat_add, UInt8.toNat_toUSize m, Nat.mod_eq_of_lt]
      rw [← USize.size_eq_two_pow]
      have := USize.le_size
      have := m.toNat_lt
      omega
    have hs' : (n + m.toUSize).toNat ≤ 11 := by
      have h := USize.le_iff_toNat_le.mp hit.1.2
      rw [USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 11 < 2^32) USize.le_size)] at h
      exact h
    have hb : n.toNat + m.toNat ≤ 11 := hs ▸ hs'
    have hy : y < 256 := hit.2
    have sec := second_decodes t ld ht b n cnt hc hm hb
    rw [show n.toUInt64 = n.toNat.toUInt64 by
      apply UInt64.toNat_inj.mp
      simp only [USize.toNat_toUInt64, Nat.toUInt64, UInt64.toNat_ofNat']; omega] at sec
    obtain ⟨h1,h2,h3,h4⟩ := literal_fields 2 x y (n+m.toUSize) (by decide) hx hy hs'
    refine Literal.two x y n.toNat m.toNat hx hy nz hm' hb hfirst sec h1 ?_ h3 h4
    exact (UInt32.toNat_toUSize _).symm.trans ((congrArg USize.toNat h2).trans hs)
  · obtain ⟨h1,h2,h3,_⟩ := literal_fields 1 x 0 n (by decide) hx (by decide) (by omega)
    refine Literal.one x n.toNat hx nz (by omega) hfirst h1 ?_ h3
    exact (UInt32.toNat_toUSize _).symm.trans (congrArg USize.toNat h2)
end Zip.Native.Pipeline
