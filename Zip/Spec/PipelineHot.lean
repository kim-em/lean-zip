import Zip.Spec.PipelinePrefix

/-! A literal followed by EOB distinguishes the private scratch area
of the two loops. Both return exactly the same committed byte and bit
position. The table construction proof covers arbitrary root widths. -/
namespace Zip.Native.Pipeline.Hot
open InflateBuf HuffTree
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def src : ByteArray := ⟨#[2,0,0,0,0,0]⟩
theorem fits : src.size < USize.size := Nat.lt_of_lt_of_le (by decide) USize.le_size

local macro "word_arith" : tactic => `(tactic|
  (rcases System.Platform.numBits_eq with hb | hb <;>
   simp only [gt_iff_lt, ge_iff_le, USize.lt_iff_toNat_lt, USize.le_iff_toNat_le,
     USize.toNat_ofNat, USize.toNat_sub, USize.toNat_add, UInt32.toNat_toUSize,
     UInt8.toNat_toUSize, USize.toNat_toUInt64, hb] <;> decide))

theorem noRefill (c : USize) (b : UInt64) :
    wideRefillU src 6 b c fits = ⟨6,b,c,false⟩ := by
  unfold wideRefillU
  rw [dite_eq_right]
  intro h
  have := ((refillGuardWide_usize src 6 c fits).mp h).2
  have : 8 ≤ src.size := by omega
  exact (by decide : ¬ 8 ≤ src.size) this

theorem write (a : ByteArray) (h : (0 : USize).toNat + 299 ≤ a.size) :
    whole a 0 0x40004101 2 h =
    .ok (a.usetUInt32LE 0 0x400041 (by omega), 1) := by
  have h0 : ¬ (0 : USize) > 128 := by word_arith
  have h1 : (0x40004101 : UInt32) >>> 30 = 1 := by decide
  have h2 : (0 : USize) + (1 : UInt32).toUSize = 1 := by
    apply USize.toNat_inj.mp
    word_arith
  simp only [whole, h1, h2, gt_iff_lt, show ¬ (128 : USize) < 0 from h0,
    decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (1 : UInt32) ≠ 3 by decide, beq_iff_eq]
  rfl

section
variable (lt dt : DecodeTable) (ld dd : LongDecode)
    (hl : lt.packed.size = 2 ^ fastBits)

theorem eob (a : ByteArray) (hr : (1 : USize).toNat + 299 ≤ a.size)
    (he : lt.entryAt 1 = packEntry 256 1) :
    goCurUW lt dt ld dd 15 src a.size 6 1 47 fits hl a 1 =
      .ok (a,1,6,0,46) := by
  have hn : ¬ (6 : USize) < src.size.toUSize := by
    rw [USize.lt_iff_toNat_lt, toUSize_toNat_of_lt fits]
    word_arith
  rw [goCurUW, dite_eq_left hr]
  simp only [noRefill, hn, and_false, ↓reduceDIte,
    DecodeTable.entryAtU_native_window_eq, decodeSymCanon,
    show ((1 : UInt64) &&& 2047).toNat = 1 by decide, he]
  rw [dite_eq_right (fun h => (by decide : ¬ unpackSym (packEntry 256 1) < 256) h.2.2)]
  have hc : (47 : USize).toNat = 47 := by word_arith
  simp only [hc, show unpackLen (packEntry 256 1) = 1 by decide,
    show unpackSym (packEntry 256 1) = 256 by decide, show (1 : UInt8).toNat = 1 by decide,
    show ((1 : Nat) == 0 || decide (1 > (47 : Nat))) = false by decide, Bool.false_eq_true,
    ↓reduceIte, show ¬ (256 : UInt16) < 256 by decide, BEq.rfl]
  change Except.ok (a,(1 : USize),(6 : USize),trimBitBufU 0 46, (46 : USize)) = _
  simp [trimBitBufU]

theorem kim (a : ByteArray) (hr : 300 ≤ a.size)
    (he : lt.entryAt 1 = packEntry 256 1) (ha : lt.entryAt 2 = packEntry 65 1) :
    goCurUW lt dt ld dd 15 src a.size 6 2 48 fits hl a 0 =
      .ok (a.uset 0 65 (by simp; omega),1,6,0,46) := by
  have hn : ¬ (6 : USize) < src.size.toUSize := by
    rw [USize.lt_iff_toNat_lt, toUSize_toNat_of_lt fits]
    word_arith
  rw [goCurUW, dite_eq_left (by simp; omega)]
  simp only [noRefill, hn, and_false, ↓reduceDIte, DecodeTable.entryAtU_native_window_eq,
    show ((2 : UInt64) &&& 2047).toNat = 2 by decide, ha]
  rw [dite_eq_left ⟨by decide, by word_arith, by decide⟩]
  · have h : (48 : USize) - (unpackLen (packEntry 65 1)).toUSize = 47 := by
      apply USize.toNat_inj.mp
      word_arith
    rw [h]
    have hs : (a.uset 0 65 (by simp; omega)).size = a.size := by rw [ByteArray.uset_eq_set!, ByteArray.size_set!]
    rw [USize.zero_add]
    have H := eob lt dt ld dd hl (a.uset 0 65 (by simp; omega)) (by rw [hs]; simp; omega) he
    rw [hs] at H
    exact H

variable (steps : Array UInt32) (hs : steps.size = 2048)

theorem fused (a : ByteArray) (hr : 300 ≤ a.size) (he : lt.entryAt 1 = packEntry 256 1) :
    fusedLoop steps #[] 2047 0x40004101 (fun _ => hs) lt dt ld dd src a.size
      6 2 48 fits hl a 0 =
      .ok (a.usetUInt32LE 0 0x400041 (by simp; omega),1,6,0,46) := by
  rw [fusedLoop.eq_1, dite_eq_left (by simp; omega)]
  simp (config := {decide := true}) only [noRefill, show ¬ (48 : USize) < 48 by word_arith,
    show (48 : USize) ≥ 12 by word_arith, decide_true, Bool.and_true, ↓reduceIte]
  have hc : (48 : USize) - ((0x40004101 : UInt32) &&& 31).toUSize = 47 := by
    apply USize.toNat_inj.mp
    word_arith
  have hb : (2 : UInt64) >>> ((0x40004101 : UInt32) &&& 31).toUSize.toUInt64 = 1 := by
    have hx : ((0x40004101 : UInt32) &&& 31).toUSize.toUInt64 = 1 := by
      apply UInt64.toNat_inj.mp
      word_arith
    rw [hx]; decide
  simp (config := {decide := true}) only [write, bind, Except.bind,
    show ¬ (48 : USize) ≥ 50 by word_arith, decide_false, Bool.or_false, Bool.and_eq_true,
    and_false, ↓reduceIte, hc, hb]
  have hs' : (a.usetUInt32LE 0 0x400041 (by simp; omega)).size = a.size := by
    simp [ByteArray.usetUInt32LE]
  rw [fusedLoop.eq_1, dite_eq_left (by rw [hs']; simp; omega)]
  simp only [noRefill, show (47 : USize) < 48 by word_arith, ↓reduceIte]
  have H := eob lt dt ld dd hl (a.usetUInt32LE 0 0x400041 (by simp; omega))
    (by rw [hs']; simp; omega) he
  rw [hs'] at H
  exact H

theorem table (w : Nat) :
    buildSteps lt dt ld w =
      ((List.range' 0 (1 <<< w)).map fun i => stepFor lt dt ld w.toUSize i.toUSize).toArray := by
  simp (config := {decide := true}) [buildSteps]

theorem table_size : (buildSteps lt dt ld 11).size = 2048 := by
  rw [table]; simp

theorem lookup_eq (b : UInt64) :
    lookup (buildSteps lt dt ld 11) 2047 b =
      stepFor lt dt ld 11 (b.toUSize &&& 2047) := by
  have h := toUSize_and_0x7FF_toNat_lt b
  unfold lookup
  rw [table, getElem!_pos _ _ (by simp only [List.size_toArray, List.length_map, List.length_range']; exact h)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add, USize.ofNat_toNat]
  rfl

theorem entry (he : lt.entryAt 1 = packEntry 256 1) (ha : lt.entryAt 2 = packEntry 65 1) :
    lookup (buildSteps lt dt ld 11) 2047 2 = 0x40004101 := by
  have h2 : (2 : UInt64).toUSize &&& 2047 = 2 := by
    apply USize.toNat_inj.mp
    rw [← and_0x7FF_toUSize_eq_toUSize_and, and_0x7FF_toUSize_toNat_eq]
    word_arith
  rw [lookup_eq, h2]
  have hr : resolve lt ld (2 : USize).toUInt64 = packEntry 65 1 := by
    rw [resolve, USize.toUInt64_ofNat (by decide), h2, USize.toNat_ofNat_of_lt
      (Nat.lt_of_lt_of_le (by decide : 2 < 2^32) USize.le_size), ha]
    rfl
  simp only [stepFor, hr]
  have hlen : (unpackLen (packEntry 65 1)).toUSize = 1 := by
    apply USize.toNat_inj.mp; word_arith
  have hsym : (unpackSym (packEntry 65 1)).toUSize = 65 := by
    apply USize.toNat_inj.mp; rw [UInt16.toNat_toUSize]; word_arith
  have hshift : ((2 : USize) >>> 1).toNat = 1 := by
    rw [USize.toNat_shiftRight]
    rcases System.Platform.numBits_eq with h | h <;> simp only [USize.toNat_ofNat, h] <;> decide
  simp only [hlen, hsym, hshift, he,
    show ¬ (1 : USize) = 0 by intro h; have := congrArg USize.toNat h; simp at this,
    show ¬ (1 : USize) > 11 by word_arith, show (65 : USize) < 256 by word_arith,
    show ¬ unpackSym (packEntry 256 1) < 256 by decide, beq_iff_eq,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_self, and_false, ↓reduceIte]
  have cast (n : Nat) (h : n < 2^32) : (OfNat.ofNat n : USize).toUInt32 = n.toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [USize.toNat_toUInt32, USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le h USize.le_size)]
    rfl
  rw [cast 65 (by decide), cast 1 (by decide)]
  rfl

end

/-- A complete one-bit code: 0 is A, 1 is EOB, with DEFLATE low-bit indexing. -/
def alphabet : DecodeTable :=
  ⟨Array.ofFn fun i : Fin 2048 => if i.val % 2 = 0 then packEntry 65 1 else packEntry 256 1⟩

theorem shape : alphabet.packed.size = 2 ^ fastBits := by
  simp [alphabet, fastBits]

theorem code (i : Nat) (hi : i < 2048) : alphabet.entryAt i =
    if i % 2 = 0 then packEntry 65 1 else packEntry 256 1 := by
  simp [DecodeTable.entryAt, alphabet, hi]

def distances : DecodeTable :=
  ⟨Array.ofFn fun i : Fin 2048 => packEntry (i.val % 2).toUInt16 1⟩

def unused : LongDecode := ⟨#[],#[],#[],#[],#[]⟩
def blank := ByteArray.presize 300
theorem room : 300 ≤ blank.size := by simp [blank, ByteArray.presize, ByteArray.size]
def slots := buildSteps alphabet distances unused 11

def fast := fusedLoop slots #[] 2047 (lookup slots 2047 2)
  (fun _ => table_size _ _ _) alphabet distances unused unused src blank.size
  6 2 48 fits shape blank 0

def original := goCurUW alphabet distances unused unused 15 src blank.size 6 2 48 fits shape blank 0

theorem fast_result :
    fast = .ok (blank.usetUInt32LE 0 0x400041 (by have := room; simp; omega),1,6,0,46) := by
  unfold fast slots
  rw [entry _ _ _ (code 1 (by decide)) (code 2 (by decide))]
  exact fused _ _ _ _ shape _ (table_size _ _ _) _ room (code 1 (by decide))

theorem original_result :
    original = .ok (blank.uset 0 65 (by have := room; simp; omega),1,6,0,46) :=
  kim _ _ _ _ shape _ room (code 1 (by decide)) (code 2 (by decide))

theorem different_buffers : fast ≠ original := by
  rw [fast_result, original_result]
  intro h
  have h2 := congrArg (fun a : ByteArray => a[2]!) (Prod.mk.inj (Except.ok.inj h)).1
  have hr := room
  simp only [ByteArray.uset_eq_set!, ByteArray.usetUInt32LE, USize.toNat_zero, Nat.zero_add] at h2
  simp at h2
  rw [ByteArray.getElem!_set! _ 2 _ _, ite_eq_left (by simp <;> omega)] at h2
  have hz : blank[2]! = 0 := by
    rw [getElem!_pos _ _ (by omega)]
    change (Array.replicate 300 (0 : UInt8))[2] = 0
    simp
  rw [hz] at h2
  contradiction

abbrev Result := Except String (ByteArray × USize × USize × UInt64 × USize)

/-- Ignore speculative bytes, uncounted bits, and the spelling of errors. -/
def observe : Result → Option (ByteArray × Nat × Nat × Nat)
  | .error _ => none
  | .ok (a,p,pos,_,cnt) => some (a.extract 0 p.toNat, p.toNat, a.size, pos.toNat * 8 - cnt.toNat)

theorem same_observation : observe fast = observe original := by
  rw [fast_result, original_result, ByteArray.uset_eq_set!]
  have hr := room
  have h := Same.one 0 (Same.refl (a := blank) (by simp)) 0x400041 (by simp; omega)
  have sz := h.size
  simp only [observe, USize.toNat_one, USize.toNat_zero] at *
  exact congrArg some (Prod.ext h.extract (Prod.ext rfl (Prod.ext sz rfl)))

end Zip.Native.Pipeline.Hot
