import Zip.Native.InflatePipeline
namespace Zip.Native.Pipeline

theorem extra_word (b : UInt64) (n x : USize)
    (hx : x.toNat ≤ 13) (hn : n.toNat + x.toNat ≤ 31) :
    ((b.toUSize >>> n) &&& ((1 <<< x)-1)).toNat =
      ((b >>> n.toNat.toUInt64) &&& ((1 <<< x.toNat.toUInt64)-1)).toNat := by
  have small : ∀ i : Fin 14, (((1 : UInt64) <<< i.val.toUInt64)-1).toNat = 2^i.val-1 := by decide
  have mask : (((1 : USize) <<< x)-1).toNat = 2^x.toNat-1 := by
    have h : ((1 : USize) <<< x).toNat = 2^x.toNat := by
      rw [USize.toNat_shiftLeft, USize.toNat_one, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (show x.toNat < System.Platform.numBits by
          rcases System.Platform.numBits_eq with h|h <;> omega), Nat.mod_eq_of_lt]
      exact Nat.pow_lt_pow_right (by decide) (by rcases System.Platform.numBits_eq with h|h <;> omega)
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by
      rw [h,USize.toNat_one]; exact Nat.two_pow_pos _)), h,USize.toNat_one]
  have conv : n.toNat.toUInt64.toNat % 64 = n.toNat := by simp [Nat.toUInt64]; omega
  have hnum : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h|h <;> omega
  rw [USize.toNat_and, mask, USize.toNat_shiftRight, UInt64.toNat_toUSize,
    Nat.mod_eq_of_lt (by omega : n.toNat < System.Platform.numBits),
    UInt64.toNat_and, small ⟨x.toNat,by omega⟩, UInt64.toNat_shiftRight, conv,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have mul : 2^System.Platform.numBits = 2^n.toNat * 2^(System.Platform.numBits-n.toNat) := by
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  rw [mul,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

def packHalf (base extra n : UInt32) :=
  (base <<< 9) ||| (extra <<< 5) ||| (n+extra)

theorem half_fields (base extra n : UInt32) (hb : base.toNat ≤ 32768)
    (hx : extra.toNat ≤ 13) (hn : 0 < n.toNat) (hc : n.toNat ≤ 15) :
    let e := packHalf base extra n
    e ≠ 0 ∧ e >>> 30 = 0 ∧ (e >>> 9).toNat = base.toNat ∧
      ((e >>> 5) &&& 15).toNat = extra.toNat ∧ (e &&& 31).toNat = n.toNat + extra.toNat := by
  have eq : (packHalf base extra n).toNat =
      512*base.toNat + (32*extra.toNat + (n.toNat + extra.toNat)) := by
    simp only [packHalf,UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt32.toNat_add,Nat.or_assoc]
    change (base.toNat <<< 9) % 2^32 ||| ((extra.toNat <<< 5) % 2^32 |||
      ((n.toNat + extra.toNat) % 2^32)) = _
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : base.toNat <<< 9 < 2^32),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : extra.toNat <<< 5 < 2^32),
        Nat.mod_eq_of_lt (by omega : n.toNat+extra.toNat < 2^32),
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega : n.toNat+extra.toNat < 2^5),
        ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega :
          extra.toNat <<< 5 + (n.toNat+extra.toNat) < 2^9)]
    simp only [Nat.shiftLeft_eq]; omega
  dsimp only
  simp only [ne_eq, ← UInt32.toNat_inj, UInt32.toNat_zero, UInt32.toNat_and, UInt32.toNat_shiftRight, eq,
    Nat.shiftRight_eq_div_pow, show (31 : UInt32).toNat = 2^5-1 by decide,
    show (15 : UInt32).toNat = 2^4-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show (30 : UInt32).toNat % 32 = 30 by decide,
    show (9 : UInt32).toNat % 32 = 9 by decide, show (5 : UInt32).toNat % 32 = 5 by decide]
  simp only [show (2:Nat)^5 = 32 by decide, show (2:Nat)^9 = 512 by decide]
  clear eq
  have div : (512*base.toNat + (32*extra.toNat + (n.toNat+extra.toNat))) / 32 = 16*base.toNat + extra.toNat := by omega
  rw [div]
  omega

def packRun (base size extra total : UInt32) : UInt32 :=
  (0xc0000000 : UInt32) ||| (base <<< 14) ||| (size <<< 9) ||| (extra <<< 5) ||| total

theorem run_fields (base size extra total : UInt32)
    (hb : base.toNat < 65536) (hs : size.toNat < 32) (hx : extra.toNat ≤ 13)
    (ht : total.toNat ≤ 24) :
    let e := packRun base size extra total
    e >>> 30 = 3 ∧ ((e >>> 14) &&& 65535).toNat = base.toNat ∧
      ((e >>> 9) &&& 31).toNat = size.toNat ∧
      ((e >>> 5) &&& 15).toNat = extra.toNat ∧ (e &&& 31).toNat = total.toNat := by
  have eq : (packRun base size extra total).toNat =
      3221225472 + 16384*base.toNat + 512*size.toNat + 32*extra.toNat + total.toNat := by
    simp only [packRun, UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.or_assoc]
    change (3 <<< 30) ||| ((base.toNat <<< 14) % 2^32 ||| ((size.toNat <<< 9) % 2^32 |||
      ((extra.toNat <<< 5) % 2^32 ||| total.toNat))) = _
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : base.toNat <<< 14 < 2^32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : size.toNat <<< 9 < 2^32),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : extra.toNat <<< 5 < 2^32),
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : total.toNat < 2^5),
      ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega :
        extra.toNat <<< 5 + total.toNat < 2^9),
      ← Nat.shiftLeft_add_eq_or_of_lt (by simp only [Nat.shiftLeft_eq]; omega :
        size.toNat <<< 9 + (extra.toNat <<< 5 + total.toNat) < 2^14),
      ← Nat.shiftLeft_add_eq_or_of_lt (by simp only [Nat.shiftLeft_eq]; omega :
        base.toNat <<< 14 + (size.toNat <<< 9 + (extra.toNat <<< 5 + total.toNat)) < 2^30)]
    simp only [Nat.shiftLeft_eq]; omega
  dsimp only
  simp only [← UInt32.toNat_inj, UInt32.toNat_and, UInt32.toNat_shiftRight, eq,
    Nat.shiftRight_eq_div_pow, show (31 : UInt32).toNat = 2^5-1 by decide,
    show (15 : UInt32).toNat = 2^4-1 by decide, show (65535 : UInt32).toNat = 2^16-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (3 : UInt32).toNat = 3 by decide,
    show (30 : UInt32).toNat % 32 = 30 by decide, show (14 : UInt32).toNat % 32 = 14 by decide,
    show (9 : UInt32).toNat % 32 = 9 by decide, show (5 : UInt32).toNat % 32 = 5 by decide]
  omega

end Zip.Native.Pipeline
