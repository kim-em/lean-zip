import Zip.Spec.PipelinePacked
namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot Inflate

def LongOnly (t : DecodeTable) (ld : LongDecode) : Prop :=
  ∀ b, t.lenAt (idx b) = 0 →
    (unpackLen (resolve t ld b)).toNat = 0 ∨ 11 < (unpackLen (resolve t ld b)).toNat

theorem long_treeFree (lens : Array UInt8)
    (hv : Huffman.Spec.ValidLengths (lens.toList.map UInt8.toNat) 15)
    (hb : lens.size ≤ UInt16.size) :
    let tf := buildTreeFreeWithCount lens (countLengthsFast lens 15) 15
    LongOnly tf.1 tf.2 := by
  intro tf b hp
  rw [DecodeTable.lenAt_eq_unpackLen_entryAt] at hp
  rw [resolve_eq]
  dsimp only
  split
  · rename_i h
    change (unpackLen (subSlot tf.2 tf.1 15 b)).toNat = 0 ∨
      11 < (unpackLen (subSlot tf.2 tf.1 15 b)).toNat
    by_cases hz : (unpackLen (subSlot tf.2 tf.1 15 b)).toNat = 0
    · exact .inl hz
    by_cases hl : hasLongCode (countLengthsFast lens 15) 15 = true
    · have hs := h.2
      rw [DecodeTable.entryAt_eq] at hp hs
      obtain ⟨i,_,hi,_,_,eq⟩ := subFill_sound lens 15 (by decide) hv hb hl b hp hs hz
      right
      change subSlot tf.2 tf.1 15 b = _ at eq
      rw [eq,unpackLen_packEntry]
      exact hi
    · left
      simp [tf,buildTreeFreeWithCount,hl,subSlot,unpackLen]
      rfl
  · left
    rw [hp]; rfl

def mainPack (le : UInt32) : UInt32 :=
  let sym := unpackSym le
  let n := (unpackLen le).toUInt32
  if n == 0 || sym ≤ 256 || sym > 285 then 0 else
    let li := sym.toNat - 257
    let x := lengthExtra[li]!.toUInt32
    (lengthBase[li]!.toUInt32 <<< 9) ||| (x <<< 5) ||| (n+x)

def backPack (de : UInt32) : UInt32 :=
  let di := (unpackSym de).toNat
  let nd := (unpackLen de).toUInt32
  if nd == 0 || di ≥ 30 then 0 else
    let extra := distExtra[di]!.toUInt32
    (distBase[di]!.toUInt32 <<< 9) ||| (extra <<< 5) ||| (nd+extra)

namespace Decoder
variable (D : Decoder)
structure Tables : Prop where
  lit : Stable D.lit
  dist : Stable D.dist
  long : LongOnly D.lit D.ld

inductive Class (b : UInt64) (c : Nat) (e : UInt32) : Prop
  | literal (lit : Literal D.lit D.ld b c e)
  | matchCode (r : Match) (reads : r.Reads D b c) (hs : r.start+r.m ≤ 11)
      (hl : r.len b ≤ 32) (hd : r.len b ≤ r.dist b) (eq : e = r.wholeCode b)
  | slow (tag : e >>> 30 = 0) (eq : e = 0 ∨ e = mainPack (resolve D.lit D.ld b))

theorem escape (b : UInt64) (hl : LongOnly D.lit D.ld) (hp : D.lit.lenAt (idx b) = 0) :
    D.code b = 0 := by
  let w := (b.toUSize &&& 2047).toUInt64
  have hm : idx w = idx b := by
    unfold idx w
    rw [UInt64.toNat_and, USize.toNat_toUInt64, ← and_0x7FF_toUSize_eq_toUSize_and,
      and_0x7FF_toUSize_toNat_eq, UInt64.toNat_and, Nat.and_assoc, Nat.and_self]
  have he := hl w (by rwa [hm])
  have hg : ((unpackLen (resolve D.lit D.ld w)).toUSize == 0 ||
      decide ((unpackLen (resolve D.lit D.ld w)).toUSize > 11)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt,
      USize.lt_iff_toNat_lt, ← USize.toNat_inj, USize.toNat_zero, UInt8.toNat_toUSize,
      USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 11 < 2^32) USize.le_size)]
    exact he
  rw [code,table,lookup_eq]
  unfold w at hg
  simp only [stepFor,hg,↓reduceIte]
  rfl

theorem picks_resolve (t : DecodeTable) (ld : LongDecode) (b : UInt64) (c : Nat)
    (hc : 15 ≤ c)
    (v : ∀ b n s bb c used, decodeSymCanon ld t 15 b n = .ok (s,bb,c,used) → used ≤ 15)
    (hp : 0 < (unpackLen (resolve t ld b)).toNat) :
    Picks t ld b c (unpackSym (resolve t ld b)) (unpackLen (resolve t ld b)).toNat := by
  rw [Picks,resolve_canon _ _ _ _ (Nat.le_trans (resolve_bound t ld v b) hc)]
  simp only [Nat.ne_of_gt hp, ↓reduceIte]

theorem short_len_eq (b : UInt64) (r : Match) (n x : USize)
    (hn : n.toNat = r.n) (hx : x.toNat = r.x) (hs : r.start ≤ 11) :
    (lengthBase[r.l.toNat-257]!.toUSize +
      (((b.toUSize &&& 2047) >>> n) &&& ((1 <<< x)-1))).toNat = r.len b := by
  let w := (b.toUSize &&& 2047).toUInt64
  have hw : w = b &&& 2047 := by
    apply UInt64.toNat_inj.mp
    rw [USize.toNat_toUInt64, ← and_0x7FF_toUSize_eq_toUSize_and, and_0x7FF_toUSize_toNat_eq]
  have hlow : LowEq w b 11 := by
    intro i hi
    rw [hw, UInt64.toNat_and, show (2047 : UInt64).toNat = 2^11-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have hcast : w.toUSize = b.toUSize &&& 2047 := by
    rw [hw, and_0x7FF_toUSize_eq_toUSize_and]
  have hb := r.bounds b
  have hm := r.lengths
  have hc : r.n + r.x = r.start := rfl
  have he := extra_word w n x (by omega) (by omega)
  rw [hcast,hn,hx] at he
  have low := field_same (hlow.shiftRight (by omega : r.n ≤ 11) (by omega))
    (by omega : r.x ≤ 13) (by omega)
  rw [USize.toNat_add, he, UInt16.toNat_toUSize]
  change (lengthBase[r.l.toNat-257]!.toNat + field (w >>> r.n.toUInt64) r.x) % _ = _
  rw [low]
  exact Nat.mod_eq_of_lt (by change r.len b < _; rw [← USize.size_eq_two_pow]; have := USize.le_size; omega)

def fullWord (base : UInt16) (len y total : USize) :=
  packRun base.toUInt32 (len-3).toUInt32 y.toUInt32 total.toUInt32

theorem full_eq (r : Match) (b : UInt64) (len y total : USize)
    (hl : len.toNat = r.len b) (hy : y.toNat = r.y) (ht : total.toNat = r.used) :
    fullWord distBase[r.d.toNat]! len y total = r.wholeCode b := by
  unfold fullWord Match.wholeCode
  have hb := r.bounds b
  have hn : (len-3).toUInt32 = (r.len b-3).toUInt32 := by
    apply UInt32.toNat_inj.mp
    have h3 := USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 3 < 2^32) USize.le_size)
    rw [USize.toNat_toUInt32, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [h3]; omega)), hl,h3]
    rfl
  have he : y.toUInt32 = distExtra[r.d.toNat]!.toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [USize.toNat_toUInt32, hy, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (by have := r.distances; omega)]
    rfl
  rw [hn,he, show total.toUInt32 = r.used.toUInt32 by
    apply UInt32.toNat_inj.mp; rw [USize.toNat_toUInt32,ht]; rfl]

def litCost (l : UInt16) (n : UInt8) := n.toUSize + lengthExtra[l.toNat-257]!.toUSize
def measured (b : UInt64) (l : UInt16) (n : UInt8) :=
  lengthBase[l.toNat-257]!.toUSize +
    (((b.toUSize &&& 2047) >>> n.toUSize) &&& ((1 <<< lengthExtra[l.toNat-257]!.toUSize)-1))

theorem hit (t : D.Tables) (b : UInt64) (c : Nat) (hc : 26 ≤ c)
    (l : UInt16) (n : UInt8) (lo : 257 ≤ l.toNat) (hi : l.toNat ≤ 285)
    (hn : 0 < n.toNat) (hn' : n.toNat ≤ 11)
    (first : Picks D.lit D.ld b c l n.toNat)
    (dm : UInt8) (d : UInt16)
    (hl : D.dist.lenAt (slot b (litCost l n)) = dm)
    (hd : D.dist.symAt (slot b (litCost l n)) = d)
    (hm : dm.toUSize ≠ 0) (hdi : ¬ d.toUSize ≥ 30)
    (hs : ¬ litCost l n + dm.toUSize > 11)
    (hlen : ¬ measured b l n > 32)
    (hbase : ¬ distBase[d.toNat]!.toUInt32.toUSize < measured b l n) :
    D.Class b c (fullWord distBase[d.toNat]! (measured b l n) distExtra[d.toNat]!.toUSize
      (litCost l n + dm.toUSize + distExtra[d.toNat]!.toUSize)) := by
  have hp : 0 < dm.toNat := Nat.pos_of_ne_zero (fun hz => hm
    (USize.toNat_inj.mp (by rw [UInt8.toNat_toUSize,hz,USize.toNat_zero])))
  have di : d.toNat < 30 := by
    have hh := USize.lt_iff_toNat_lt.mp (USize.not_le.mp hdi)
    rwa [UInt16.toNat_toUSize,USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le
      (by decide : 30 < 2^32) USize.le_size)] at hh
  have hs0 : (litCost l n).toNat = n.toNat + lengthExtra[l.toNat-257]!.toNat := by
    rw [litCost,USize.toNat_add,UInt8.toNat_toUSize,UInt8.toNat_toUSize,Nat.mod_eq_of_lt]
    rw [← USize.size_eq_two_pow]; have := USize.le_size; have := lengthExtra[l.toNat-257]!.toNat_lt; omega
  have hs1 : (litCost l n + dm.toUSize).toNat = (litCost l n).toNat + dm.toNat := by
    rw [USize.toNat_add,UInt8.toNat_toUSize,Nat.mod_eq_of_lt]
    rw [← USize.size_eq_two_pow]; have := USize.le_size; have := lengthExtra[l.toNat-257]!.toNat_lt
    have := dm.toNat_lt; omega
  have hs2 := USize.le_iff_toNat_le.mp (USize.not_lt.mp hs)
  rw [hs1, USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 11 < 2^32) USize.le_size)] at hs2
  let r : Match := ⟨l,d,n.toNat,dm.toNat,lo,hi,di,hn,hp,by omega,by omega⟩
  have hstart : (litCost l n).toNat = r.start := hs0
  have hsum : r.start + r.m ≤ 11 := by rw [← hstart]; exact hs2
  have hw : (measured b l n).toNat = r.len b :=
    short_len_eq b r _ _ (UInt8.toNat_toUSize n) (UInt8.toNat_toUSize _) (by omega)
  have ht : (litCost l n + dm.toUSize + distExtra[d.toNat]!.toUSize).toNat = r.used := by
    rw [USize.toNat_add, hs1, hstart, UInt8.toNat_toUSize, Nat.mod_eq_of_lt]
    · exact Nat.add_assoc _ _ _
    · rw [← USize.size_eq_two_pow]; have := USize.le_size; have := distExtra[d.toNat]!.toNat_lt; omega
  rw [full_eq r b _ _ _ hw (UInt8.toNat_toUSize _) ht]
  have hs3 := USize.le_iff_toNat_le.mp (USize.not_lt.mp hlen)
  rw [hw,USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2^32) USize.le_size)] at hs3
  have hbase' := USize.le_iff_toNat_le.mp (USize.not_lt.mp hbase)
  rw [hw, UInt32.toNat_toUSize, UInt16.toNat_toUInt32] at hbase'
  have hs4 : r.len b ≤ r.dist b := Nat.le_trans hbase' (Nat.le_add_right ..)
  refine Class.matchCode r ⟨first,?_,?_,by omega⟩ hsum hs3 hs4 rfl
  · have se := second_decodes D.dist D.dd t.dist b (litCost l n) c (by omega)
      (by rw [hl]; intro eq; apply hm; rw [eq]; rfl) (by rw [hl]; exact hs2)
    dsimp only at se
    rw [hl,hd,hstart, show (litCost l n).toUInt64 = r.start.toUInt64 by
      apply UInt64.toNat_inj.mp; rw [USize.toNat_toUInt64,hstart]
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega] at se
    exact se
  · unfold Match.used; have := r.distances; omega

def splitWord (l : UInt16) (n : UInt8) := packHalf lengthBase[l.toNat-257]!.toUInt32
  lengthExtra[l.toNat-257]!.toUInt32 n.toUInt32

theorem pack_main (le : UInt32) (hp : 0 < (unpackLen le).toNat)
    (lo : 257 ≤ (unpackSym le).toNat) (hi : (unpackSym le).toNat ≤ 285) :
    mainPack le = splitWord (unpackSym le) (unpackLen le) := by
  have hn : (unpackLen le).toUInt32 ≠ 0 := by
    intro he
    have hz := congrArg UInt32.toNat he
    rw [UInt8.toNat_toUInt32, UInt32.toNat_zero] at hz; omega
  have hs : ¬ unpackSym le ≤ 256 := by
    rw [UInt16.le_iff_toNat_le]; change ¬ (unpackSym le).toNat ≤ 256; omega
  have hb : ¬ unpackSym le > 285 := by
    rw [gt_iff_lt, UInt16.lt_iff_toNat_lt]; change ¬ (285 : Nat) < _; omega
  simp only [mainPack, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hn,hs,hb,or_self,↓reduceIte]
  rfl

theorem cast8 (n : UInt8) : n.toUSize.toUInt32 = n.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [USize.toNat_toUInt32,UInt8.toNat_toUSize,UInt8.toNat_toUInt32,
    Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]

theorem castAdd (n m : UInt8) :
    (n.toUSize+m.toUSize).toUInt32 = n.toUInt32+m.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [USize.toNat_toUInt32,USize.toNat_add,UInt8.toNat_toUSize,UInt8.toNat_toUSize,
    UInt32.toNat_add,UInt8.toNat_toUInt32,UInt8.toNat_toUInt32,
    Nat.mod_eq_of_lt (by rw [← USize.size_eq_two_pow]; have := USize.le_size
                         have := n.toNat_lt; have := m.toNat_lt; omega :
      n.toNat + m.toNat < 2 ^ System.Platform.numBits)]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem classify_all (t : D.Tables) (b : UInt64) (c : Nat) (hc : 26 ≤ c) :
    D.Class b c (D.code b) := by
  by_cases hp : D.lit.lenAt (idx b) = 0
  · rw [D.escape b t.long hp]; exact .slow (by decide) (.inl rfl)
  have hun : unpackLen (D.lit.entryAt (idx b)) ≠ 0 := by
    rwa [← DecodeTable.lenAt_eq_unpackLen_entryAt]
  have hx := D.v.root b
  change (D.lit.lenAt (idx b)).toNat ≤ 11 at hx
  rw [code,table,lookup_eq]
  by_cases h : D.lit.symAt (idx b) < 256
  · exact .literal (literal_slot _ _ _ t.lit b c (by omega) hp hx h)
  let le := D.lit.entryAt (idx b)
  let n := unpackLen le
  let l := unpackSym le
  have hn : 0 < n.toNat := Nat.pos_of_ne_zero (fun he => hun (UInt8.toNat_inj.mp he))
  have hn' : n.toNat ≤ 11 := by rwa [DecodeTable.lenAt_eq_unpackLen_entryAt] at hx
  have zero : D.Class b c 0 := .slow (by decide) (.inl rfl)
  have hr : resolve D.lit D.ld b = le := root_resolve _ _ b hun
  have hs : ¬ l.toUSize < 256 := by
    rw [DecodeTable.symAt_eq_unpackSym_entryAt, UInt16.lt_iff_toNat_lt] at h
    rw [USize.lt_iff_toNat_lt,UInt16.toNat_toUSize, USize.toNat_ofNat_of_lt
      (Nat.lt_of_lt_of_le (by decide : 256 < 2^32) USize.le_size)]
    exact h
  have hw : resolve D.lit D.ld (b.toUSize &&& 2047).toUInt64 = le := root_window _ _ b hp
  simp only [stepFor,hw]
  split
  · exact zero
  split
  · exact zero
  rename_i hg
  simp only [Bool.or_eq_true,decide_eq_true_eq,gt_iff_lt,USize.lt_iff_toNat_lt,UInt16.toNat_toUSize,
    USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 257 < 2^32) USize.le_size),
    USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 285 < 2^32) USize.le_size)] at hg
  have lo : 257 ≤ l.toNat := by unfold l; omega
  have hi : l.toNat ≤ 285 := by unfold l; omega
  have hk : (l.toUSize - (257:USize)).toNat = l.toNat-257 := by
    have h257 := USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 257 < 2^32) USize.le_size)
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr
      (by rw [h257, UInt16.toNat_toUSize]; exact lo)),UInt16.toNat_toUSize,h257]
  have first := picks_resolve _ _ b c (by omega) D.v.first (by rw [hr]; exact hn)
  rw [hr] at first
  have splitOk : D.Class b c (splitWord l n) := by
    have ht := half_fields lengthBase[l.toNat-257]!.toUInt32 lengthExtra[l.toNat-257]!.toUInt32
      n.toUInt32
      (by rw [UInt16.toNat_toUInt32]; exact
        (by decide : ∀ i : Fin 29, lengthBase[i.val]!.toNat ≤ 32768) ⟨_,by omega⟩)
      (by rw [UInt8.toNat_toUInt32]; exact
        (by decide : ∀ i : Fin 29, lengthExtra[i.val]!.toNat ≤ 13) ⟨_,by omega⟩)
      (by rwa [UInt8.toNat_toUInt32]) (by rw [UInt8.toNat_toUInt32]; omega)
    exact .slow ht.2.1 (.inr (by rw [hr,pack_main _ hn lo hi]))
  unfold l at hk
  rw [hk]
  split
  · simp only [cast8,castAdd]; exact splitOk
  split
  · simp only [cast8,castAdd]; exact splitOk
  rename_i valid
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,not_or] at valid
  rw [UInt16.toNat_toUSize]
  split
  · simp only [cast8,castAdd]; exact splitOk
  rename_i hlen
  split
  · simp only [cast8,castAdd]; exact splitOk
  rename_i hbase
  have hb : ¬ distBase[(D.dist.symAt (slot b (litCost l n))).toNat]!.toUInt32.toUSize <
      measured b l n := by
    intro hg
    rw [DecodeTable.symAt_eq_unpackSym_entryAt] at hg
    exact hbase (Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true hg⟩)
  rw [DecodeTable.symAt_eq_unpackSym_entryAt] at hb
  exact D.hit t b c hc l n lo hi hn hn' first _ _ (DecodeTable.lenAt_eq_unpackLen_entryAt _ _) (DecodeTable.symAt_eq_unpackSym_entryAt _ _) valid.1.1 valid.1.2 valid.2 hlen hb

theorem whole_effect (t : D.Tables) {b : UInt64} {c k q av : Nat} {a : ByteArray} {p : USize}
    (h : WideBufCorr D.data k q b c av) (ha : a.size < USize.size)
    (hc : 26 ≤ c) (room : p.toNat+299 ≤ a.size) (tag : D.code b >>> 30 ≠ 0) :
    (D.code b &&& 31).toNat ≤ 24 ∧
    D.Effect q b c k av a p (D.code b &&& 31).toNat (whole a p (D.code b) b room) := by
  cases D.classify_all t b c hc with
  | literal lit => exact ⟨Nat.le_trans lit.tag_bound.2 (by decide),
      .inl (D.literal_advance h ha hc room _ lit)⟩
  | slow ht _ => exact False.elim (tag ht)
  | matchCode r reads hs hl hd eq =>
    rw [eq]
    refine ⟨?_,D.run_effect h reads ha room hs hl hd⟩
    rw [(r.whole_fields b hs hl).2.1,Match.used]
    have := r.distances
    omega

theorem slow_code (t : D.Tables) (b : UInt64) (c : Nat) (hc : 26 ≤ c)
    (tag : D.code b >>> 30 = 0) :
    (if D.code b != 0 then D.code b else mainPack (resolve D.lit D.ld b)) =
      mainPack (resolve D.lit D.ld b) := by
  cases D.classify_all t b c hc with
  | literal lit => exact False.elim (lit.tag_bound.1 tag)
  | matchCode r _ hs hl _ eq =>
    rw [eq,(r.whole_fields b hs hl).1] at tag; contradiction
  | slow _ eq => rcases eq with hz|hz <;> rw [hz] <;> simp

end Decoder
end Zip.Native.Pipeline
