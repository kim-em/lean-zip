import Zip.Spec.PipelineSlots
import Zip.Spec.PipelineWriter
namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot

theorem resolve_low {a b : UInt64} (h : LowEq a b 15) (t : DecodeTable) (ld : LongDecode) :
    resolve t ld a = resolve t ld b := by
  have hs : (a >>> 11) &&& (15 : UInt64) = (b >>> 11) &&& (15 : UInt64) :=
    (h.shiftRight (k := 11) (by decide) (by decide)).and_eq (mask := 15) (by decide)
  rw [resolve_eq, resolve_eq, hs, h.and_eq (mask := 2047) (by decide)]

theorem Picks.transfer {a b : UInt64} {t : DecodeTable} {ld : LongDecode} {x : UInt16}
    {n ca cb : Nat} (pick : Picks t ld a ca x n)
    (bound : ∀ b n s bb c used, decodeSymCanon ld t 15 b n = .ok (s,bb,c,used) → used ≤ 15)
    (ha : 15 ≤ ca) (hb : 15 ≤ cb) (agree : LowEq a b 15) : Picks t ld b cb x n := by
  unfold Picks at *
  rw [resolve_canon _ _ _ _ (Nat.le_trans (resolve_bound t ld bound a) ha),
      resolve_low agree] at pick
  rw [resolve_canon _ _ _ _ (Nat.le_trans (resolve_bound t ld bound b) hb)]
  dsimp only at pick ⊢
  split at pick
  · contradiction
  · rename_i h
    simp only [Except.ok.injEq, Prod.mk.injEq] at pick
    rw [ite_eq_right h, pick.2.2.2, pick.1]

structure Decoder where
  lit : DecodeTable
  dist : DecodeTable
  ld : LongDecode
  dd : LongDecode
  data : ByteArray
  hd : data.size < USize.size
  hl : lit.packed.size = 2 ^ fastBits
  v : Valid lit dist ld dd

namespace Decoder
variable (D : Decoder)

def ref (pos : Nat) (bits : UInt64) (cnt : Nat) (a : ByteArray) (p : USize) :=
  goCur D.lit D.dist D.ld D.dd 15 D.data a.size pos.toUSize (trimBits bits cnt)
    cnt.toUSize D.hd D.hl a p

theorem ref_same {k p q n m u v : Nat} {x y : UInt64}
    (h : WideBufCorr D.data k p x n u) (g : WideBufCorr D.data k q y m v)
    (a : ByteArray) (i : USize) : D.ref p x n a i = D.ref q y m a i := by
  obtain ⟨s,b,c,he⟩ : ∃ s b c, refill D.data p (trimBits x n) n = (s,b,c) :=
    ⟨_,_,_,rfl⟩
  obtain ⟨hc,hfull⟩ := refill_corr h.trim he
  have f := goCurU_absorb_wide D.lit D.dist D.ld D.dd D.data a.size D.hd D.hl h hc.toWide hfull a i
  have r := goCurU_absorb_wide D.lit D.dist D.ld D.dd D.data a.size D.hd D.hl g hc.toWide hfull a i
  have eq := f.trans r.symm
  simp only [goCurU_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _)] at eq
  exact eq

theorem ref_full {k q c : Nat} {b : UInt64} (h : BufCorr D.data k q b c)
    (a : ByteArray) (i : USize) :
    D.ref q b c a i = goCur D.lit D.dist D.ld D.dd 15 D.data a.size q.toUSize b c.toUSize
      D.hd D.hl a i := by
  rw [ref, trimBits_eq_self h.cntLe h.high]

theorem ref_literal_full {k q c n : Nat} {b : UInt64} {x : UInt16}
    (h : BufCorr D.data k q b c) (hf : 56 < c ∨ q = D.data.size)
    (pick : Picks D.lit D.ld b c x n) (hx : x < 256) (hn : 0 < n) (hs : n ≤ c)
    (a : ByteArray) (i : USize) (room : i.toNat < a.size) :
    D.ref q b c a i =
      D.ref q (b >>> n.toUInt64) (c-n) (a.set! i.toNat x.toUInt8) (i+1) := by
  have hc : c.toUSize.toNat = c := toUSize_toNat_of_lt (Nat.lt_of_le_of_lt h.cntLe
    (Nat.lt_of_lt_of_le (by decide) USize.le_size))
  have hq : q.toUSize.toNat = q := toUSize_toNat_of_lt (Nat.lt_of_le_of_lt h.posLe D.hd)
  have guard := refillGuard_usize_false_of_full D.data q.toUSize c.toUSize D.hd (by rwa [hc,hq])
  have hn64 : n < 64 := Nat.lt_of_le_of_lt (D.v.first _ _ _ _ _ _ pick) (by decide)
  have ht := h.toWide.consume hs hn64
  have hhigh : (b >>> n.toUInt64).toNat < 2^(c-n) := ht.high
  rw [ref_full D h, ref, trimBits_eq_self (by have := h.cntLe; omega) hhigh, ByteArray.size_set!,
    goCur, dite_eq_right guard]
  simp only [DecodeTable.entryAtU_window_eq, hc]
  unfold Picks at pick
  split
  · rename_i hot
    obtain ⟨hnz,hle,hx'⟩ := hot
    rw [USize.le_iff_toNat_le, hc, UInt8.toNat_toUSize] at hle
    have hne : (unpackLen (D.lit.entryAt (b &&& 2047).toNat)).toNat ≠ 0 :=
      fun he => hnz (UInt8.toNat_inj.mp he)
    simp only [decodeSymCanon, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hne,
      Nat.not_lt.mpr hle, or_self, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at pick
    have he := pick.2.2.2
    have shift : (unpackLen (D.lit.entryAt (b &&& 2047).toNat)).toUInt64 = n.toUInt64 := by
      apply UInt64.toNat_inj.mp
      simpa [Nat.toUInt64, Nat.mod_eq_of_lt (by omega : n < 2^64)] using he
    have sub : c.toUSize - (unpackLen (D.lit.entryAt (b &&& 2047).toNat)).toUSize =
        (c-n).toUSize := by
      apply USize.toNat_inj.mp
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rwa [hc, UInt8.toNat_toUSize])),
        hc, UInt8.toNat_toUSize, he, toUSize_toNat_of_lt (by have := h.cntLe; have := USize.le_size; omega)]
    rw [ite_eq_right (Nat.not_le.mpr room), shift, sub, pick.1]
  · rw [pick]
    simp only [hx, ↓reduceIte, show ¬ i.toNat ≥ a.size from Nat.not_le.mpr room,
      show ¬ c ≤ c-n by omega, ↓reduceDIte]

theorem ref_literal {k q c n av : Nat} {b : UInt64} {x : UInt16}
    (h : WideBufCorr D.data k q b c av) (hc : 15 ≤ c)
    (pick : Picks D.lit D.ld b c x n) (hx : x < 256) (hn : 0 < n)
    (a : ByteArray) (i : USize) (room : i.toNat < a.size) :
    D.ref q b c a i =
      D.ref q (b >>> n.toUInt64) (c-n) (a.set! i.toNat x.toUInt8) (i+1) := by
  obtain ⟨s,w,r,he⟩ : ∃ s w r, refill D.data q (trimBits b c) c = (s,w,r) := ⟨_,_,_,rfl⟩
  obtain ⟨hw,hfull⟩ := refill_corr h.trim he
  have hr : 15 ≤ r := by have := h.span; have := hw.span; have := h.posLe; omega
  have agree : LowEq b w 15 := by
    intro j hj
    rw [h.bits _ (by have := h.cntLe; omega), hw.bits _ (by omega)]
  have hn' := D.v.first _ _ _ _ _ _ pick
  have eq := pick.transfer D.v.first hc hr agree
  rw [D.ref_same h hw.toWide, D.ref_literal_full hw hfull eq hx hn (by omega) a i room]
  exact D.ref_same (hw.toWide.consume (by omega : n ≤ r) (by omega))
    (h.consume (by omega) (by omega)) _ _

theorem pair_shift (b : UInt64) {n m : Nat} (h : n+m < 64) :
    (b >>> n.toUInt64) >>> m.toUInt64 = b >>> (n+m).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have conv (i : Nat) (hi : i < 64) : i.toUInt64.toNat % 64 = i := by simp [Nat.toUInt64]; omega
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      conv n (by omega), conv m (by omega), conv _ h, Nat.shiftRight_add]

def Advances (pos : Nat) (bits : UInt64) (cnt k av : Nat) (a : ByteArray) (p : USize)
    (used : Nat) (result : Except String (ByteArray × USize)) : Prop :=
  ∃ out q, result = .ok (out,q) ∧ out.size = a.size ∧
    p.toNat < q.toNat ∧ q.toNat ≤ out.size ∧ 0 < used ∧ used ≤ cnt ∧
    WideBufCorr D.data (k+used) pos (bits >>> used.toUInt64) (cnt-used) (av-used) ∧
    observe (D.ref pos bits cnt a p) =
      observe (D.ref pos (bits >>> used.toUInt64) (cnt-used) out q)

theorem commit {pos cnt k av n : Nat} {bits : UInt64} {a b : ByteArray} {p q : USize}
    {result : Except String (ByteArray × USize)}
    (h : WideBufCorr D.data k pos bits cnt av) (ha : a.size < USize.size)
    (hn : 0 < n) (hs : n ≤ cnt) (hb : n < 64)
    (hw : Writes result q.toNat b) (he : b.size = a.size) (hq : p.toNat < q.toNat)
    (eq : D.ref pos bits cnt a p = D.ref pos (bits >>> n.toUInt64) (cnt-n) b q) :
    D.Advances pos bits cnt k av a p n result := by
  obtain ⟨out,r,ok,hr,same⟩ := hw
  have : r = q := USize.toNat_inj.mp hr
  subst r
  refine ⟨out,q,ok,same.size.trans he,hq,same.room,hn,hs,h.consume hs hb,?_⟩
  rw [eq]
  exact resume _ _ _ _ _ _ _ _ _ _ _ (by omega) (by
    rw [toUSize_toNat_of_lt (Nat.lt_of_le_of_lt h.posLe D.hd)]
    exact h.posLe) same.symm

theorem literal_advance {pos cnt k av : Nat} {bits : UInt64} {a : ByteArray} {p : USize}
    (h : WideBufCorr D.data k pos bits cnt av) (ha : a.size < USize.size)
    (hc : 26 ≤ cnt) (room : p.toNat + 299 ≤ a.size) (e : UInt32)
    (lit : Literal D.lit D.ld bits cnt e) :
    D.Advances pos bits cnt k av a p (e &&& 31).toNat (whole a p e bits room) := by
  have h1 : (p+1).toNat = p.toNat+1 := by
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)]
  have h2 : (p+1+1).toNat = p.toNat+2 := by
    rw [USize.toNat_add, h1, USize.toNat_one, Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; omega)]
  have same := Same.refl (a := a) (p := p.toNat) (by omega)
  cases lit with
  | one x n hx hp hn first tag used byte =>
    have hw := whole_one same ha room e bits tag
    rw [byte, ← h1] at hw
    rw [used]
    exact D.commit h ha hp (by omega) (by omega) hw (by simp) (by omega)
      (D.ref_literal h (by omega) first hx hp a p (by omega))
  | two x y n m hx hy hp hq hn first second tag used byte byte' =>
    have hw := whole_two same ha room e bits tag
    rw [byte', byte, ← h2, ← h1] at hw
    rw [used]
    refine D.commit h ha (by omega) (by omega) (by omega) hw (by simp) (by omega) ?_
    rw [D.ref_literal h (by omega) first hx hp a p (by omega),
        D.ref_literal (h.consume (by omega : n ≤ cnt) (by omega)) (by omega)
          second hy hq _ (p+1) (by rw [ByteArray.size_set!]; omega),
        pair_shift _ (by omega : n+m < 64), Nat.sub_sub]

end Decoder
end Zip.Native.Pipeline
