import Zip.Spec.PipelineCorrect
import Zip.Spec.PipelineBoundary

namespace Zip.Native.Pipeline
open InflateBuf HuffTree Hot Inflate ZipCommon
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev Block := Except String (ByteArray × Nat × BitReader)

def project : Block → Option (ByteArray × Nat × Nat × BitReader)
  | .error _ => none
  | .ok (a,p,br) => some (a.extract 0 p,p,a.size,br)

def agrees (cap : Nat) (x y : Block) : Prop :=
  project x = project y ∧
  ∀ b p br, y = .ok (b,p,br) → b.size = cap ∧ p ≤ cap

theorem finish_eq (data : ByteArray) (x y : Result) (h : observe x = observe y) :
    let finish := fun z : Result => do
      let (a,i,pos,_,cnt) ← z
      let bit := pos.toNat*8-cnt.toNat
      .ok (a,i.toNat,({data, pos := bit/8, bitOff := bit%8} : BitReader))
    project (finish x) = project (finish y) := by
  cases x <;> cases y <;> simp only [observe, Option.some.injEq, Prod.mk.injEq] at h
  · rfl
  · cases h
  · cases h
  · obtain ⟨h1,h2,h3,h4⟩ := h
    rw [h2] at h1
    simp only [bind,Except.bind,project,h1,h2,h3,h4]

theorem tables_eq (ll dl : Array UInt8) (sz : Nat) :
    makeTables (widthFor sz) (built ll).1 (built dl).1 (built ll).2 ll dl
      (countLengthsFast ll 15) (countLengthsFast dl 15) =
      ⟨buildSteps (built ll).1 (built dl).1 (built ll).2 11,#[]⟩ := by simp (config := {decide := true}) only [makeTables,widthFor,↓reduceIte]; rfl

theorem fixed_eq (sz : Nat) :
    InflateBuf.fixed[widthFor sz - 9]! =
      ⟨buildSteps fixedLitTF.1 fixedDistTF.1 fixedLitTF.2 11,#[]⟩ := by
    simp (config := {decide := true}) [InflateBuf.fixed,widthFor]
    exact tables_eq fixedLitLengths fixedDistLengths sz

theorem mask_eq_size (s : Array UInt32) (h : s.size = 2048) :
    s.size.toUSize - 1 = 2047 := by
  apply USize.toNat_inj.mp
  rw [h]
  rcases System.Platform.numBits_eq with hb|hb <;>
    simp only [USize.toNat_sub,USize.toNat_ofNat,Nat.toUSize,USize.toNat_ofNat',hb] <;> decide

theorem block (ll dl : Array UInt8)
    (vl : Huffman.Spec.ValidLengths (ll.toList.map UInt8.toNat) 15)
    (vd : Huffman.Spec.ValidLengths (dl.toList.map UInt8.toNat) 15)
    (bl : ll.size ≤ UInt16.size) (bd : dl.size ≤ UInt16.size)
    (br : BitReader) (hwf : br.bitOff < 8) (hbp : br.bitPos ≤ br.data.size * 8)
    (a b : ByteArray) (p cap : Nat) (ha : a.size = cap) (hc : cap < USize.size)
    (same : Same p a b) (hl : (built ll).1.packed.size = 2^fastBits) :
    agrees cap
      (decodeFused ⟨buildSteps (built ll).1 (built dl).1 (built ll).2 11,#[]⟩ br a p
        (built ll).1 (built dl).1 (built ll).2 (built dl).2 cap hl)
      (decodeHuffmanCurTablesU br b p (built ll).1 (built dl).1 (built ll).2 (built dl).2 cap hl) := by
  have hb := same.size
  have hp := same.room
  have ppt : p < USize.size := by omega
  by_cases hd : br.data.size.toUSize.toNat = br.data.size
  case neg =>
    simp only [decodeFused,decodeHuffmanCurTablesU,hd,↓reduceDIte]
    exact ⟨rfl,fun _ _ _ h => by cases h⟩
  have hsz : br.data.size < USize.size := by rw [← hd]; exact USize.toNat_lt_two_pow_numBits _
  constructor
  · have hposle : br.pos ≤ br.data.size := by
      have hbpe : br.bitPos = br.pos * 8 + br.bitOff := rfl
      omega
    have hbc0 : BufCorr br.data (br.pos * 8) br.pos 0 0 :=
      ⟨by omega, hposle, by omega, by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rcases hrf : refill br.data br.pos 0 0 with ⟨q, u, c⟩
    obtain ⟨hbc1,hfull⟩ := refill_corr hbc0 hrf
    have hboff : br.bitOff ≤ c := by
      have := hbc1.span
      simp only [BitReader.bitPos] at hbp
      omega
    have corr := consume_corr hbc1 hboff (by omega : br.bitOff < 64)
    have hq : q.toUSize.toNat = q := toUSize_toNat_of_lt (Nat.lt_of_le_of_lt corr.posLe hsz)
    have hcnt : (c-br.bitOff).toUSize.toNat = c-br.bitOff :=
      toUSize_toNat_of_lt (Nat.lt_of_le_of_lt corr.cntLe (Nat.lt_of_lt_of_le (by decide) USize.le_size))
    have hw : WideBufCorr br.data br.bitPos q.toUSize.toNat (u >>> br.bitOff.toUInt64)
        (c-br.bitOff).toUSize.toNat (c-br.bitOff) := by
      simpa only [BitReader.bitPos,hq,hcnt] using corr.toWide
    have he := production ll dl vl vd bl bd br.data hsz q.toUSize (u >>> br.bitOff.toUInt64)
      (c-br.bitOff).toUSize a b p.toUSize _ _ hw (by omega) (by rwa [toUSize_toNat_of_lt ppt])
    dsimp only at he
    rw [← hb,ha] at he
    have ts := table_size (built ll).1 (built dl).1 (built ll).2
    have ms := mask_eq_size _ ts
    rw [ts] at ms
    simp (config := {decide := true}) only [decodeFused,decodeHuffmanCurTablesU,hrf,hd,
      ↓reduceDIte,ms,↓reduceIte,ts]
    exact finish_eq br.data _ _ he
  · intro o i r ok
    rw [decodeHuffmanCurTablesU_eq _ _ _ _ _ _ _ _ _
      (treeFree_len_le ll vl bl) (fun _ _ _ _ _ _ he => treeFree_decode_used_le ll vl bl he)
      (fun _ _ _ _ _ _ he => treeFree_decode_used_le dl vd bd he) hwf hbp (by omega)] at ok
    exact ⟨(decodeHuffmanCurTables_size ok).trans (hb.symm.trans ha),
      decodeHuffmanCurTables_outPos_le_maxOut hsz hc ppt (by omega) ok⟩

theorem stored_block (br : BitReader) (a b : ByteArray) (p cap : Nat)
    (ha : a.size = cap) (same : Same p a b) :
    agrees cap (decodeStoredCur br a p cap) (decodeStoredCur br b p cap) := by
  have hb := same.size
  constructor
  · unfold decodeStoredCur
    cases br.readUInt16LE with
    | error => rfl
    | ok v =>
      obtain ⟨n,r⟩ := v
      simp only [bind,Except.bind]
      cases r.readUInt16LE with
      | error => rfl
      | ok v =>
        obtain ⟨m,t⟩ := v
        simp only
        split
        · rfl
        split
        · rfl
        cases t.readBytes n.toNat with
        | error => rfl
        | ok v =>
          obtain ⟨bs,r'⟩ := v
          have eq : Same (p+n.toNat) (storedCopyLoop a bs p 0 n.toNat)
              (storedCopyLoop b bs p 0 n.toNat) := by
            refine ⟨by rw [storedCopyLoop_size,storedCopyLoop_size,hb],by rw [storedCopyLoop_size]; omega,?_⟩
            intro i hi
            rw [storedCopyLoop_getElem!,storedCopyLoop_getElem!,hb]
            split
            · rfl
            · exact same.byte _ (by omega)
          simp only [pure,Except.pure,project,eq.extract,eq.size]
  · intro out q r he
    exact ⟨(decodeStoredCur_size he).trans (hb.symm.trans ha),decodeStoredCur_outPos_le_maxOut he⟩

def answer : Except String (ByteArray × Nat × Nat) → Option (ByteArray × Nat)
  | .error _ => none
  | .ok (a,p,j) => if p = a.size then some (a,j) else none

theorem bind_eq {cap : Nat} {x y : Block} (h : agrees cap x y)
    (f g : ByteArray × Nat × BitReader → Except String (ByteArray × Nat × Nat))
    (k : ∀ a b p br, a.size = cap → Same p a b → answer (f (a,p,br)) = answer (g (b,p,br))) :
    answer (x >>= f) = answer (y >>= g) := by
  obtain ⟨hp,hb⟩ := h
  cases x with
  | error =>
    cases y with
    | error => rfl
    | ok => cases hp
  | ok v =>
    obtain ⟨a,p,br⟩ := v
    cases y with
    | error => cases hp
    | ok w =>
      obtain ⟨b,q,r⟩ := w
      obtain ⟨sz,le⟩ := hb b q r rfl
      simp only [project,Option.some.injEq,Prod.mk.injEq] at hp
      obtain ⟨he,rfl,hs,rfl⟩ := hp
      apply k a b p br (by omega)
      refine ⟨hs,by omega,?_⟩
      intro i hi
      have hi' := congrArg (fun x : ByteArray => x[i]!) he
      rw [ByteArray.getElem!_extract _ _ _ _ (by omega),
        ByteArray.getElem!_extract _ _ _ _ (by omega),Nat.zero_add] at hi'
      exact hi'

def tailResult (loop : BitReader → ByteArray → Nat → Nat → Nat → Except String (ByteArray × Nat × Nat))
    (br : BitReader) (f : UInt32) (cap size : Nat) (v : ByteArray × Nat × BitReader) :
    Except String (ByteArray × Nat × Nat) :=
  let (o,p,r) := v
  if f == 1 then .ok (o,p,r.alignToByte.pos)
  else if _h₁ : r.bitPos ≤ br.bitPos then .error "Inflate: no progress in inflate loop"
  else if _h₂ : size*8 < r.bitPos then .error "Inflate: bit position out of range"
  else loop r o p cap size

set_option maxHeartbeats 850000
set_option pp.maxSteps 500
theorem blocks (br : BitReader) (a b : ByteArray) (p cap size : Nat) (ha : a.size = cap)
    (hc : cap < USize.size) (same : Same p a b) :
    answer (inflateLoopFused decodeStoredCur br a p cap size) =
      answer (inflateLoopCurU br b p cap size) := by
  induction hn : size*8-br.bitPos using Nat.strongRecOn generalizing br a b p with
  | ind n ih =>
    rw [inflateLoopFused,inflateLoopCurU]
    cases h1 : br.readBits 1 with
    | error => simp only [bind,Except.bind]
    | ok v =>
      obtain ⟨f,r⟩ := v
      cases h2 : r.readBits 2 with
      | error => simp only [bind,Except.bind,h2]
      | ok w =>
        obtain ⟨ty,t⟩ := w
        let F := tailResult (inflateLoopFused decodeStoredCur) br f cap size
        let G := tailResult inflateLoopCurU br f cap size
        have tail : ∀ (o o' : ByteArray) (q : Nat) (s : BitReader), o.size = cap → Same q o o' →
            answer (F (o,q,s)) = answer (G (o',q,s)) := by
          intro o o' q s sz eq
          simp only [F,G,tailResult]
          split
          · simp only [answer]
            by_cases he : q = o.size
            · rw [eq.finish he]
            · rw [ite_eq_right he,ite_eq_right (by rw [← eq.size]; exact he)]
          split
          · rfl
          split
          · rfl
          exact ih _ (by omega : size*8-s.bitPos < n) s o o' q sz eq rfl
        have hbo : t.bitOff < 8 := readBits_bitOff_lt_pos (by omega) h2
        have hbp : t.bitPos ≤ t.data.size*8 :=
          Deflate.Correctness.readBits_bitPos_le r 2 ty t (by omega) h2
        have hty : ty = 0 ∨ ty = 1 ∨ ty = 2 ∨ ty = 3 := by
          have hb : ty.toNat < 4 := Inflate.readBits_lt (n := 2) (by omega) h2
          simp only [← UInt32.toNat_inj,UInt32.toNat_ofNat]; omega
        simp only [bind,Except.bind,h2]
        rcases hty with rfl | rfl | rfl | rfl <;> simp only
        · exact bind_eq (stored_block t a b p cap ha same) F G tail
        · have vl : Huffman.Spec.ValidLengths (fixedLitLengths.toList.map UInt8.toNat) 15 := by
            obtain ⟨tree,hf⟩ := Zip.Spec.DeflateStoredCorrect.fromLengths_fixedLit_ok
            exact Deflate.Correctness.fromLengths_valid _ _ tree hf
          have vd : Huffman.Spec.ValidLengths (fixedDistLengths.toList.map UInt8.toNat) 15 := by
            obtain ⟨tree,hf⟩ := Zip.Spec.DeflateStoredCorrect.fromLengths_fixedDist_ok
            exact Deflate.Correctness.fromLengths_valid _ _ tree hf
          rw [fixed_eq]
          exact bind_eq (block _ _ vl vd (by decide) (by decide) t hbo hbp a b p cap ha hc same
            (by exact buildTreeFreeWithCount_size _ _ _)) F G tail
        · cases hd : decodeDynamicLengthsOnly t with
          | error => simp only
          | ok z =>
            obtain ⟨ll,dl,s⟩ := z
            obtain ⟨trees,vl,vd,bl,bd⟩ := decodeDynamicTrees_of_lengthsOnly hd
            have ht : t.pos ≤ t.data.size := by simp only [BitReader.bitPos] at hbp; omega
            have ho : t.bitOff = 0 ∨ t.pos < t.data.size := by simp only [BitReader.bitPos] at hbp; omega
            obtain ⟨_,hpos,hle⟩ := decodeDynamicTrees_inv t s _ _ trees ho ht
            have hbo' := decodeDynamicTrees_bitOff_pres hbo trees
            have hbp' : s.bitPos ≤ s.data.size*8 := by simp only [BitReader.bitPos]; omega
            simp only
            have hf := block _ _ vl vd bl bd s hbo' hbp' a b p cap ha hc same
              (by exact buildTreeFreeWithCount_size _ _ _)
            split
            · -- Both paths now use the cursor decoder, but their scratch bytes may differ.
              have self := block _ _ vl vd bl bd s hbo' hbp' a a p cap ha hc
                (Same.refl same.room) (by exact buildTreeFreeWithCount_size _ _ _)
              exact bind_eq ⟨self.1.symm.trans hf.1, hf.2⟩ F G tail
            · rw [tables_eq]
              exact bind_eq hf F G tail
        · rfl

def checkSize (r : Except String (ByteArray × Nat × Nat)) : Except String (ByteArray × Nat) := do
  let (output, outPos, endPos) ← r
  if outPos ≠ output.size then
    throw s!"Inflate: fast decode produced {outPos} bytes, sizeHint was {output.size}"
  return (output, endPos)

theorem accepted_check (r) : (checkSize r).toOption = answer r := by
  cases r with
  | error => rfl
  | ok v =>
    obtain ⟨a,p,j⟩ := v
    by_cases h : p = a.size <;> simp [checkSize,answer,h,bind,Except.bind,pure,Except.pure] <;> rfl

/-- Equality of acceptance, the complete output and the ending byte offset.
The reference limit is clamped to the allocated buffer. -/
theorem raw (data : ByteArray) (start cap hint : Nat) (hh : hint < USize.size) :
    (inflateRawPipeline data start cap hint).toOption =
      (inflateRawFastU data start (min cap hint) hint).toOption := by
  by_cases hs : hint < 16384
  · rw [small_eq data start cap hint hs]
  by_cases h : hint > cap
  · rw [Nat.min_eq_left (by omega)]
    simp only [inflateRawPipeline,inflateRawPipelineWith,inflateRawFastU,h,ite_true,bind,Except.bind]
    rfl
  rw [Nat.min_eq_right (by omega)]
  let br : BitReader := {data,pos := start,bitOff := 0}
  let buf := ByteArray.presize hint
  have sz : buf.size = hint := by simp [buf,ByteArray.presize,ByteArray.size]
  have H := blocks br buf buf 0 hint data.size sz hh (Same.refl (Nat.zero_le _))
  simp only [inflateRawPipeline,inflateRawPipelineWith,inflateRawFastU,h,hs,
    show ¬hint > hint by omega,ite_false,bind,Except.bind]
  exact (accepted_check (inflateLoopFused decodeStoredCur br buf 0 hint data.size)).trans
    (H.trans (accepted_check (inflateLoopCurU br buf 0 hint data.size)).symm)

theorem exact_size (data : ByteArray) (start hint : Nat) (hh : hint < USize.size) :
    (inflateRawPipeline data start hint hint).toOption =
      (inflateRawFastU data start hint hint).toOption := by
  simpa only [Nat.min_self] using raw data start hint hint hh

theorem raw_bulk (data : ByteArray) (start cap hint : Nat) (hh : hint < USize.size) :
    (inflateRawPipelineBulk data start cap hint).toOption =
      (inflateRawFastU data start (min cap hint) hint).toOption := by
  rw [pipeline_bulk_eq,raw data start cap hint hh]

end Zip.Native.Pipeline
