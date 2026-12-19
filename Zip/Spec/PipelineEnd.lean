import Zip.Spec.PipelineResume
import Zip.Spec.PipelineSymbol

namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot

variable (lit dist : DecodeTable) (ld dd : LongDecode) (bits : UInt64)

theorem root_resolve (h : unpackLen (lit.entryAt (bits &&& 2047).toNat) ≠ 0) :
    resolve lit ld bits = lit.entryAt (bits &&& 2047).toNat := by
  rw [resolve_eq]
  simp only [h, false_and, ↓reduceIte]

theorem root_step_eob (h : unpackLen (lit.entryAt (bits &&& 2047).toNat) ≠ 0)
    (he : unpackSym (lit.entryAt (bits &&& 2047).toNat) = 256) :
    stepFor lit dist ld 11 (bits.toUSize &&& 2047) = 0 := by
  have hm : (((bits.toUSize &&& 2047).toUInt64) &&& 2047).toNat = (bits &&& 2047).toNat := by
    rw [UInt64.toNat_and, USize.toNat_toUInt64, ← and_0x7FF_toUSize_eq_toUSize_and,
      and_0x7FF_toUSize_toNat_eq, UInt64.toNat_and, Nat.and_assoc, Nat.and_self]
  have hr := root_resolve lit ld (bits.toUSize &&& 2047).toUInt64 (by rw [hm]; exact h)
  rw [hm] at hr
  have h₁ : ¬ (256 : UInt16).toUSize < 256 := by
    rw [USize.lt_iff_toNat_lt, UInt16.toNat_toUSize, USize.toNat_ofNat_of_lt
      (Nat.lt_of_lt_of_le (by decide : 256 < 2^32) USize.le_size)]
    decide
  have h₂ : (256 : UInt16).toUSize < 257 := by
    rw [USize.lt_iff_toNat_lt, UInt16.toNat_toUSize, USize.toNat_ofNat_of_lt
      (Nat.lt_of_lt_of_le (by decide : 257 < 2^32) USize.le_size)]
    decide
  simp only [stepFor, hr, he, h₁, h₂, decide_true, Bool.true_or, ↓reduceIte, ite_self]
  rfl

variable (data : ByteArray) (hd : data.size < USize.size)
    (hl : lit.packed.size = 2 ^ fastBits) (pos cnt p : USize)

theorem root_end {a b : ByteArray} (ha : a.size < USize.size)
    (same : Same p.toNat a b) (v : Valid lit dist ld dd)
    {k m : Nat} (hc : WideBufCorr data k pos.toNat bits cnt.toNat m)
    (hr : unpackLen (lit.entryAt ((wideRefillU data pos bits cnt hd).bitBuf &&& 2047).toNat) ≠ 0)
    (he : unpackSym (lit.entryAt ((wideRefillU data pos bits cnt hd).bitBuf &&& 2047).toNat) = 256) :
    observe (fusedLoop (buildSteps lit dist ld 11) #[] 2047
      (lookup (buildSteps lit dist ld 11) 2047 bits) (fun _ => table_size _ _ _)
      lit dist ld dd data a.size pos bits cnt hd hl a p) =
    observe (goCurUW lit dist ld dd 15 data b.size pos bits cnt hd hl b p) := by
  by_cases tail : p.toNat + 299 ≤ a.size
  case neg => exact cold_exit _ _ _ _ _ _ _ _ _ _ _ ha same tail v hc _ _ (table_size ..) _ _
  by_cases short : (wideRefillU data pos bits cnt hd).cnt < 48
  case pos => exact input_exit _ _ _ _ _ _ _ _ _ _ _ ha same short v hc _ _ (table_size ..) _ _
  have h0 := root_step_eob lit dist ld _ hr he
  have hs := table_size lit dist ld
  have entry : (if cnt ≥ 12 then lookup (buildSteps lit dist ld 11) 2047 bits
      else readMain (buildSteps lit dist ld 11) 2047 (fun _ => hs)
        (wideRefillU data pos bits cnt hd).bitBuf) = 0 := by
    split
    · rename_i hn
      obtain ⟨_,hc'⟩ := wideRefillU_corr pos cnt hd hc
      have hm := USize.le_iff_toNat_le.mp hn
      have hm' := USize.le_iff_toNat_le.mp (USize.not_lt.mp short)
      rw [USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 12 < 2^32) USize.le_size)] at hm
      rw [USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 48 < 2^32) USize.le_size)] at hm'
      rw [← readMain_lookup _ hs, cache_valid hc hc' (by omega) (by omega) _ hs,
        readMain_step, h0]
    · rw [readMain_step, h0]
  rw [fusedLoop.eq_1, dite_eq_left tail]
  simp (config := {decide := true}) only [short, ↓reduceIte, Bool.and_eq_true, true_and,
    decide_eq_true_eq, entry, root_resolve lit ld _ hr, he]
  simp only [decide_true, decide_false, Bool.or_true, Bool.true_or, BEq.rfl, and_false, ↓reduceIte]
  exact refill_resume _ _ _ _ _ _ _ _ _ _ _ ha same v hc

end Zip.Native.Pipeline

namespace Zip.Native.Pipeline.Hot
open InflateBuf HuffTree

theorem stream : WideBufCorr src 0 (6 : USize).toNat 2 (48 : USize).toNat 48 := by
  rw [USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 6 < 2^32) USize.le_size),
      USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by decide : 48 < 2^32) USize.le_size)]
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hc : ∀ i : Fin 48, (2 : UInt64).toNat.testBit i.val = streamBit src (0+i.val) := by decide
  exact fun i hi => hc ⟨i,hi⟩

private theorem used (t : DecodeTable)
    (h : ∀ i, i < 2048 → unpackLen (t.entryAt i) = 1) :
    ∀ b n s bb c u, decodeSymCanon unused t 15 b n = .ok (s,bb,c,u) → u ≤ 15 := by
  intro b n s bb c u he
  have hb : (b &&& 2047).toNat < 2048 := by
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [decodeSymCanon, subLookup, h _ hb] at he
  split at he
  · contradiction
  · have : (1 : UInt8).toNat = u := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Except.ok.inj he)).2).2).2
    rw [← this]; decide

theorem valid : Valid alphabet distances unused unused := by
  have h : ∀ i, i < 2048 → unpackLen (alphabet.entryAt i) = 1 := by
    intro i hi
    rw [code i hi]
    split <;> rfl
  refine ⟨?_, used alphabet h, used distances ?_⟩
  · intro b
    rw [DecodeTable.lenAt_eq_unpackLen_entryAt, h]
    · decide
    · rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · intro i hi
    simp [distances, DecodeTable.entryAt, hi, -unpackLen_packEntry]
    have hi2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases hi2 with h0|h0 <;> rw [h0] <;> rfl

/-- Full tuple equality fails even with a counted reservoir, a correctly
built 11-bit table and its actual cached entry, and bounded canonical codes.
This statement is about internal loop states, not final raw output. -/
theorem not_equal_on_valid_states :
    ¬ (∀ (lit dist : DecodeTable) (ld dd : LongDecode) (data : ByteArray)
        (hd : data.size < USize.size) (hl : lit.packed.size = 2 ^ fastBits)
        (pos : USize) (bits : UInt64) (cnt : USize) (a : ByteArray) (p : USize) (k m : Nat),
      Valid lit dist ld dd → WideBufCorr data k pos.toNat bits cnt.toNat m →
      p.toNat + 299 ≤ a.size → a.size < USize.size →
      fusedLoop (buildSteps lit dist ld 11) #[] 2047 (lookup (buildSteps lit dist ld 11) 2047 bits)
        (fun _ => table_size _ _ _) lit dist ld dd data a.size pos bits cnt hd hl a p =
      goCurUW lit dist ld dd 15 data a.size pos bits cnt hd hl a p) := by
  intro h
  apply different_buffers
  exact h alphabet distances unused unused src fits shape 6 2 48 blank 0 0 48 valid stream
    (by have := room; simp; omega)
    (Nat.lt_of_lt_of_le (by simp [blank, ByteArray.presize, ByteArray.size]) USize.le_size)

end Zip.Native.Pipeline.Hot
