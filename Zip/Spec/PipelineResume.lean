import Zip.Spec.PipelineHot

namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot

/-- The fast table can be cached across a refill whenever both reservoirs
represent eleven or more bits of the same suffix. -/
theorem cache_valid {data : ByteArray} {k p q n m a b : Nat} {u v : UInt64}
    (hu : WideBufCorr data k p u n a) (hv : WideBufCorr data k q v m b)
    (hn : 11 ≤ n) (hm : 11 ≤ m) (steps : Array UInt32)
    (hs : steps.size = 2048) :
    readMain steps 2047 (fun _ => hs) u = readMain steps 2047 (fun _ => hs) v := by
  have h : LowEq u v 11 := by
    intro j hj
    rw [hu.bits _ (by have := hu.cntLe; omega), hv.bits _ (by have := hv.cntLe; omega)]
  have idx : u.toUSize &&& 2047 = v.toUSize &&& 2047 := by
    rw [← and_0x7FF_toUSize_eq_toUSize_and, ← and_0x7FF_toUSize_eq_toUSize_and,
        h.and_eq (mask := 2047) (by decide)]
  simp (config := {decide := true}) only [readMain, ↓reduceDIte, idx]

variable (lit dist : DecodeTable) (ld dd : LongDecode)
    (data : ByteArray) (hd : data.size < USize.size)
    (hl : lit.packed.size = 2 ^ fastBits)
    (pos : USize) (bits : UInt64) (cnt p : USize)

theorem resume_ok {a b : ByteArray} (ha : a.size < USize.size)
    (hp : pos.toNat ≤ data.size) (same : Same p.toNat a b)
    {out : ByteArray} {q r : USize} {v : UInt64} {s : USize}
    (ok : goCur lit dist ld dd 15 data a.size pos bits cnt hd hl a p = .ok (out,q,r,v,s)) :
    ∃ out', goCur lit dist ld dd 15 data b.size pos bits cnt hd hl b p = .ok (out',q,r,v,s) ∧
      out'.extract 0 q.toNat = out.extract 0 q.toNat := by
  have hq := goCur_outPos_le_maxOut lit dist ld dd 15 data a.size hd hl ha
    pos bits cnt a p same.room _ _ _ _ _ ok
  have hsz := goCur_size lit dist ld dd 15 data a.size hd hl pos bits cnt a p _ _ _ _ _ ok
  have h := goCur_treeFree lit dist ld dd 15 data a.size hd hl ha pos bits cnt a p
    hp same.room ha _ _ _ _ _ ok hq
  rw [same.extract] at h
  have hs := same.size
  have eq : (out.extract 0 q.toNat).size = q.toNat := by rw [ByteArray.size_extract]; omega
  obtain ⟨o, ho, he⟩ := goCur_eq lit dist ld dd 15 data a.size hd hl pos bits cnt b p
    hp same.symm.room (by omega) _ _ _ _ h (by omega)
  rw [eq, show q.toNat.toUSize = q from USize.ofNat_toNat, hs] at ho
  rw [eq] at he
  exact ⟨o, ho, he⟩

theorem resume {a b : ByteArray} (ha : a.size < USize.size)
    (hp : pos.toNat ≤ data.size) (same : Same p.toNat a b) :
    observe (goCur lit dist ld dd 15 data a.size pos bits cnt hd hl a p) =
    observe (goCur lit dist ld dd 15 data b.size pos bits cnt hd hl b p) := by
  cases h : goCur lit dist ld dd 15 data a.size pos bits cnt hd hl a p with
  | ok val =>
    obtain ⟨out,q,r,v,s⟩ := val
    obtain ⟨o, ho, he⟩ := resume_ok lit dist ld dd data hd hl pos bits cnt p ha hp same h
    rw [ho]
    have so := goCur_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    have so' := goCur_size _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ho
    simp only [observe, he, so, so', same.size]
  | error e =>
    cases g : goCur lit dist ld dd 15 data b.size pos bits cnt hd hl b p with
    | error => rfl
    | ok val =>
      obtain ⟨out,q,r,v,s⟩ := val
      obtain ⟨o, ho, _⟩ := resume_ok lit dist ld dd data hd hl pos bits cnt p
        (same.size ▸ ha) hp same.symm g
      rw [h] at ho
      contradiction

structure Valid : Prop where
  root : ∀ b : UInt64, (lit.lenAt (b &&& 2047).toNat).toNat ≤ fastBits
  first : ∀ b n s bb c used, decodeSymCanon ld lit 15 b n = .ok (s,bb,c,used) → used ≤ 15
  second : ∀ b n s bb c used, decodeSymCanon dd dist 15 b n = .ok (s,bb,c,used) → used ≤ 15

theorem cold_exit {a b : ByteArray} (ha : a.size < USize.size)
    (same : Same p.toNat a b) (tail : ¬ p.toNat + 299 ≤ a.size)
    (v : Valid lit dist ld dd) {k m : Nat} (hc : WideBufCorr data k pos.toNat bits cnt.toNat m)
    (steps back : Array UInt32) (sz : steps.size = 2048) (mask : USize) (cache : UInt32) :
    observe (fusedLoop steps back mask cache (fun _ => sz) lit dist ld dd data a.size
      pos bits cnt hd hl a p) =
    observe (goCurUW lit dist ld dd 15 data b.size pos bits cnt hd hl b p) := by
  rw [fusedLoop.eq_1, dite_eq_right tail, trimBitBufU_eq_trimBits _ _ (Nat.le_trans hc.cntLe hc.availLe),
    goCurUW_eq lit dist ld dd data b.size hd hl v.root v.first v.second _ _ _ _ _ _ _ hc (by exact Nat.le_refl _),
    goCurU_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _)]
  exact resume _ _ _ _ _ _ _ _ _ _ _ ha hc.posLe same


theorem refill_resume {a b : ByteArray} (ha : a.size < USize.size)
    (same : Same p.toNat a b) (v : Valid lit dist ld dd)
    {k m : Nat} (hc : WideBufCorr data k pos.toNat bits cnt.toNat m) :
    let r := wideRefillU data pos bits cnt hd
    observe (goCurUW lit dist ld dd 15 data a.size r.pos r.bitBuf r.cnt hd hl a p) =
    observe (goCurUW lit dist ld dd 15 data b.size pos bits cnt hd hl b p) := by
  dsimp only
  obtain ⟨m', hc'⟩ := wideRefillU_corr pos cnt hd hc
  rw [goCurUW_eq lit dist ld dd data a.size hd hl v.root v.first v.second _ _ _ _ _ _ _ hc' (Nat.le_refl _),
    goCurUW_eq lit dist ld dd data b.size hd hl v.root v.first v.second _ _ _ _ _ _ _ hc (Nat.le_refl _)]
  have absorb :
      goCurU lit dist ld dd 15 data a.size pos (trimBits bits cnt.toNat) cnt hd hl a p =
      goCurU lit dist ld dd 15 data a.size (wideRefillU data pos bits cnt hd).pos
        (trimBits (wideRefillU data pos bits cnt hd).bitBuf
          (wideRefillU data pos bits cnt hd).cnt.toNat)
        (wideRefillU data pos bits cnt hd).cnt hd hl a p := by
    by_cases hw : (wideRefillU data pos bits cnt hd).didWide = false
    · simp only [wideRefillU] at hw ⊢
      split at hw
      · contradiction
      · rename_i hn
        rw [dite_eq_right hn]
    obtain ⟨_,h₁,full⟩ := wideRefillU_full_of_no_tail pos cnt hd hc (fun h => hw h.1)
    exact goCurU_absorb_wideU _ _ _ _ _ _ _ _ hc h₁ full _ _
  rw [← absorb, goCurU_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _),
      goCurU_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _)]
  exact resume _ _ _ _ _ _ _ _ _ _ _ ha hc.posLe same

theorem input_exit {a b : ByteArray} (ha : a.size < USize.size)
    (same : Same p.toNat a b) (short : (wideRefillU data pos bits cnt hd).cnt < 48)
    (v : Valid lit dist ld dd) {k m : Nat} (hc : WideBufCorr data k pos.toNat bits cnt.toNat m)
    (steps back : Array UInt32) (sz : steps.size = 2048) (mask : USize) (cache : UInt32) :
    observe (fusedLoop steps back mask cache (fun _ => sz) lit dist ld dd data a.size
      pos bits cnt hd hl a p) =
    observe (goCurUW lit dist ld dd 15 data b.size pos bits cnt hd hl b p) := by
  by_cases tail : p.toNat + 299 ≤ a.size
  · rw [fusedLoop.eq_1, dite_eq_left tail]
    simp only [short, ↓reduceIte]
    exact refill_resume _ _ _ _ _ _ _ _ _ _ _ ha same v hc
  exact cold_exit _ _ _ _ _ _ _ _ _ _ _ ha same tail v hc steps back sz mask cache

end Zip.Native.Pipeline
