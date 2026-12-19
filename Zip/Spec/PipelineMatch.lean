import Zip.Spec.PipelineLoop

namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot Inflate

def field (b : UInt64) (n : Nat) := (b &&& ((1 <<< n.toUInt64) - 1)).toNat

theorem mask_eq (n : Nat) (hn : n ≤ 13) :
    (((1 : UInt64) <<< n.toUInt64)-1).toNat = 2^n-1 := by
  have h : ∀ i : Fin 14, (((1 : UInt64) <<< i.val.toUInt64)-1).toNat = 2^i.val-1 := by decide
  exact h ⟨n,by omega⟩

theorem field_lt (b : UInt64) (n : Nat) (hn : n ≤ 13) : field b n < 2^n := by
  rw [field, UInt64.toNat_and, mask_eq _ hn]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by have := Nat.two_pow_pos n; omega)

theorem field_same {a b : UInt64} {n k : Nat} (h : LowEq a b k) (hn : n ≤ 13) (hk : n ≤ k) :
    field a n = field b n := by
  unfold field
  rw [h.and_eq (mask := (1 <<< n.toUInt64)-1) (by
    rw [mask_eq _ hn]
    have := Nat.two_pow_pos n
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega)]

structure Match where
  l : UInt16
  d : UInt16
  n : Nat
  m : Nat
  lo : 257 ≤ l.toNat
  hi : l.toNat ≤ 285
  di : d.toNat < 30
  hn : 0 < n
  hm : 0 < m
  ln : n ≤ 15
  dm : m ≤ 15

namespace Match
variable (r : Match)
def x := lengthExtra[r.l.toNat - 257]!.toNat
def y := distExtra[r.d.toNat]!.toNat
def start := r.n + r.x
def used := r.start + (r.m + r.y)
def len (b : UInt64) := lengthBase[r.l.toNat - 257]!.toNat + field (b >>> r.n.toUInt64) r.x
def dist (b : UInt64) := distBase[r.d.toNat]!.toNat +
    field ((b >>> r.start.toUInt64) >>> r.m.toUInt64) r.y

theorem lengths : r.x ≤ 5 ∧ 3 ≤ lengthBase[r.l.toNat - 257]!.toNat ∧
    lengthBase[r.l.toNat - 257]!.toNat + 2^r.x ≤ 259 := by
  have h : ∀ i : Fin 29, lengthExtra[i.val]!.toNat ≤ 5 ∧ 3 ≤ lengthBase[i.val]!.toNat ∧
      lengthBase[i.val]!.toNat + 2^lengthExtra[i.val]!.toNat ≤ 259 := by decide
  exact h ⟨r.l.toNat - 257, by have := r.hi; omega⟩

theorem distances : r.y ≤ 13 ∧ 1 ≤ distBase[r.d.toNat]!.toNat ∧
    distBase[r.d.toNat]!.toNat + 2^r.y ≤ 32769 := by
  have h : ∀ i : Fin 30, distExtra[i.val]!.toNat ≤ 13 ∧ 1 ≤ distBase[i.val]!.toNat ∧
      distBase[i.val]!.toNat + 2^distExtra[i.val]!.toNat ≤ 32769 := by decide
  exact h ⟨r.d.toNat, r.di⟩

theorem bounds (b : UInt64) :
    3 ≤ r.len b ∧ r.len b ≤ 258 ∧ 0 < r.dist b ∧ r.dist b ≤ 32768 ∧ 0 < r.used ∧ r.used ≤ 48 := by
  have := r.lengths
  have := r.distances
  have := r.hn
  have := r.ln
  have := r.dm
  have := r.hm
  have := field_lt (b >>> r.n.toUInt64) r.x (by omega)
  have := field_lt ((b >>> r.start.toUInt64) >>> r.m.toUInt64) r.y (by omega)
  unfold len dist used
  have : r.start ≤ 20 := by unfold start; omega
  omega

structure Reads (D : Decoder) (b : UInt64) (cnt : Nat) : Prop where
  first : Picks D.lit D.ld b cnt r.l r.n
  second : Picks D.dist D.dd (b >>> r.start.toUInt64) (cnt-r.start) r.d r.m
  room : r.used ≤ cnt
  enough : r.start + 15 ≤ cnt

end Match

namespace Decoder
variable (D : Decoder)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem ref_match_full {k q c : Nat} {b : UInt64} {r : Match}
    (h : BufCorr D.data k q b c) (hf : 56 < c ∨ q = D.data.size)
    (reads : r.Reads D b c) (a : ByteArray) (p : USize) (room : p.toNat+299 ≤ a.size) :
    observe (D.ref q b c a p) =
      if r.dist b > p.toNat then none
      else observe (D.ref q (b >>> r.used.toUInt64) (c-r.used)
        (a.copyWithinAt p.toNat (r.dist b) (r.len b)) (p+(r.len b).toUSize)) := by
  have hc : c.toUSize.toNat = c := toUSize_toNat_of_lt (Nat.lt_of_le_of_lt h.cntLe
    (Nat.lt_of_lt_of_le (by decide) USize.le_size))
  have hq : q.toUSize.toNat = q := toUSize_toNat_of_lt (Nat.lt_of_le_of_lt h.posLe D.hd)
  have guard := refillGuard_usize_false_of_full D.data q.toUSize c.toUSize D.hd (by rwa [hc,hq])
  have hlen := r.bounds b
  have hl := r.lo
  have hi := r.hi
  have hd := r.di
  have hlit : ¬ r.l < 256 := by rw [UInt16.lt_iff_toNat_lt]; change ¬r.l.toNat < 256; omega
  have hne : r.l ≠ 256 := fun he => by rw [he] at hl; exact (by decide : ¬257 ≤ (256 : UInt16).toNat) hl
  have no : ¬ (unpackLen (D.lit.entryAt (b &&& 2047).toNat) ≠ 0 ∧
      (unpackLen (D.lit.entryAt (b &&& 2047).toNat)).toUSize ≤ c.toUSize ∧
      unpackSym (D.lit.entryAt (b &&& 2047).toNat) < 256) := by
    rintro ⟨nz,le,lt⟩
    rw [USize.le_iff_toNat_le, hc, UInt8.toNat_toUSize] at le
    have ne : (unpackLen (D.lit.entryAt (b &&& 2047).toNat)).toNat ≠ 0 :=
      fun he => nz (UInt8.toNat_inj.mp he)
    have pick := reads.first
    simp only [Picks, decodeSymCanon, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ne,
      Nat.not_lt.mpr le, or_self, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at pick
    exact hlit (pick.1 ▸ lt)
  have ht := h.toWide.consume reads.room (by omega)
  have hu := reads.room
  have hs := reads.enough
  have hu' : r.start + (r.m + r.y) = r.used := rfl
  have hs' : r.n + r.x = r.start := rfl
  have take (w : UInt64) (cnt n : Nat) (hh : n ≤ cnt) :
      takeBits w cnt n = .ok (field w n,w >>> n.toUInt64,cnt-n) := by
    rw [takeBits, ite_eq_right (Nat.not_lt.mpr hh)]
    rfl
  have t1 := take (b >>> r.n.toUInt64) (c-r.n) r.x (by omega)
  rw [pair_shift _ (by omega : r.n+r.x < 64), Nat.sub_sub, hs'] at t1
  have t2 := take ((b >>> r.start.toUInt64) >>> r.m.toUInt64) (c-r.start-r.m) r.y (by omega)
  rw [pair_shift _ (by omega : r.m+r.y < 64), pair_shift _ (by omega : r.start+(r.m+r.y) < 64),
      Nat.sub_sub _ r.m, Nat.sub_sub c r.start (r.m+r.y), hu'] at t2
  have h1 := reads.first
  have h2 := reads.second
  unfold Picks at h1 h2
  rw [ref_full D h, goCur, dite_eq_right guard]
  simp only [DecodeTable.entryAtU_window_eq, no, ↓reduceDIte, hc, h1, hlit, beq_iff_eq, hne,
    ↓reduceIte, show ¬ r.l.toNat-257 ≥ lengthBase.size by simp; omega]
  have lx : (lengthExtra[r.l.toNat-257]'(by simp; omega)).toNat = r.x := by
    rw [Match.x,getElem!_pos]
  have dy : (distExtra[r.d.toNat]'(by simp; omega)).toNat = r.y := by
    rw [Match.y,getElem!_pos]
  have lb : r.l.toNat-257 < lengthBase.size := by simp; omega
  have db : r.d.toNat < distBase.size := by simpa using hd
  have el : lengthBase[r.l.toNat-257].toNat + field (b >>> r.n.toUInt64) r.x = r.len b := by
    rw [Match.len,getElem!_pos lengthBase _ lb]
  have ed : distBase[r.d.toNat].toNat +
      field ((b >>> r.start.toUInt64) >>> r.m.toUInt64) r.y = r.dist b := by
    rw [Match.dist,getElem!_pos distBase _ db]
  simp only [lx, t1, bind, Except.bind, h2,
    show ¬ r.d.toNat ≥ distBase.size by simpa using Nat.not_le.mpr hd, ↓reduceDIte,
    dy,t2,el,ed, show r.dist b ≠ 0 by omega, show ¬ p.toNat + r.len b > a.size by omega,
    show ¬ c ≤ c-r.used by omega, ↓reduceIte]
  split
  · rfl
  · rw [ref, trimBits_eq_self (by have := h.cntLe; omega) ht.high, copyWithinAt_size]

theorem ref_match {k q c av : Nat} {b : UInt64} {r : Match}
    (h : WideBufCorr D.data k q b c av) (reads : r.Reads D b c)
    (a : ByteArray) (p : USize) (room : p.toNat+299 ≤ a.size) :
    observe (D.ref q b c a p) =
      if r.dist b > p.toNat then none
      else observe (D.ref q (b >>> r.used.toUInt64) (c-r.used)
        (a.copyWithinAt p.toNat (r.dist b) (r.len b)) (p+(r.len b).toUSize)) := by
  obtain ⟨s,w,j,he⟩ : ∃ s w j, refill D.data q (trimBits b c) c = (s,w,j) := ⟨_,_,_,rfl⟩
  obtain ⟨hw,hfull⟩ := refill_corr h.trim he
  let z := min c j
  have hu := reads.room
  have hs := reads.enough
  have ht := r.bounds b
  have hx := r.lengths.1
  have hy := r.distances.1
  have hstart : r.n+r.x = r.start := rfl
  have hend : r.start+(r.m+r.y) = r.used := rfl
  have hz : r.used ≤ z ∧ r.start+15 ≤ z := by
    have := h.span
    have := hw.span
    have := h.posLe
    have := r.ln
    unfold z; omega
  have low : LowEq b w z := by
    intro i hi
    have : i < min c j := hi
    rw [h.bits _ (by have := h.cntLe; omega), hw.bits _ (by omega)]
  have low' := low.shiftRight (by omega : r.start ≤ z) (by omega)
  have rw' : r.Reads D w j := by
    refine ⟨reads.first.transfer D.v.first (by omega) (by omega) ?_,
      reads.second.transfer D.v.second (by omega) (by omega) ?_,by omega,by omega⟩
    · exact fun i hi => low i (by omega)
    · exact fun i hi => low' i (by omega)
  have el : r.len b = r.len w := by
    unfold Match.len
    rw [field_same (low.shiftRight (by omega : r.n ≤ z) (by omega)) (by omega) (by omega)]
  have ed : r.dist b = r.dist w := by
    unfold Match.dist
    rw [field_same (low'.shiftRight (by omega : r.m ≤ z-r.start) (by omega)) (by omega) (by omega)]
  rw [D.ref_same h hw.toWide, D.ref_match_full hw hfull rw' a p room, ed, el,
    D.ref_same (h.consume hu (by omega)) (hw.toWide.consume rw'.room (by omega))]

def Effect (pos : Nat) (bits : UInt64) (cnt k av : Nat) (a : ByteArray) (p : USize)
    (used : Nat) (result : Except String (ByteArray × USize)) : Prop :=
  D.Advances pos bits cnt k av a p used result ∨
    (∃ msg, result = .error msg) ∧ observe (D.ref pos bits cnt a p) = none

theorem match_effect {k q c av : Nat} {b : UInt64} {r : Match}
    (h : WideBufCorr D.data k q b c av) (reads : r.Reads D b c)
    {a : ByteArray} {p : USize} (ha : a.size < USize.size)
    (room : p.toNat+299 ≤ a.size) (out : Except String (ByteArray × USize))
    (good : r.dist b ≤ p.toNat → Writes out (p.toNat+r.len b)
      (a.copyWithinAt p.toNat (r.dist b) (r.len b)))
    (bad : r.dist b > p.toNat → ∃ msg, out = .error msg) :
    D.Effect q b c k av a p r.used out := by
  have eq := D.ref_match h reads a p room
  split at eq
  · rename_i hm
    exact .inr ⟨bad hm,eq⟩
  · rename_i hm
    obtain ⟨o,s,ok,hs,same⟩ := good (by omega)
    have hb := r.bounds b
    have hu := reads.room
    have hsz := copyWithinAt_size a p.toNat (r.dist b) (r.len b)
    refine .inl ⟨o,s,ok,same.size.trans hsz,by omega,hs ▸ same.room,by omega,hu,
      h.consume hu (by omega),?_⟩
    have hp : (p + (r.len b).toUSize) = s := by
      apply USize.toNat_inj.mp
      rw [USize.toNat_add, toUSize_toNat_of_lt (by omega), Nat.mod_eq_of_lt
        (by rw [← USize.size_eq_two_pow]; omega), hs]
    rw [eq,hp]
    unfold ref
    apply resume
    · omega
    · rw [toUSize_toNat_of_lt (Nat.lt_of_le_of_lt h.posLe D.hd)]; exact h.posLe
    · rw [hs]; exact same.symm

end Decoder
end Zip.Native.Pipeline
