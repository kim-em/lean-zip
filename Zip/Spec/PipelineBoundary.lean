import Zip.Native.InflatePipeline
import Zip.Spec.InflateBulkCorrect

/-! Exact errors are not a valid observation for comparing the original APIs.
The original cursor implementation uses the policy limit even if the allocation
is smaller. This is a kernel reduction, not a request to execute a failing
native write. -/
namespace Zip.Native.Pipeline
open Inflate
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem pipeline_bulk_eq : @inflateRawPipelineBulk = @inflateRawPipeline := by
  funext data start cap hint
  unfold inflateRawPipelineBulk inflateRawPipeline
  rw [bulk_block]

def oneStored : ByteArray := ⟨#[1, 1, 0, 254, 255, 65]⟩

theorem pipeline_limit : inflateRawPipeline oneStored 0 1 0 =
    .error "Inflate: output exceeds maximum size" := by
  simp only [inflateRawPipeline, inflateRawPipelineWith, inflateRawFastU, show ¬ (0:Nat)>0 by decide,
    show ¬ (0 : Nat) > 1 by decide, ite_false, show (0 : Nat) < 16384 by decide,
    ite_true, bind, Except.bind]
  rw [InflateBuf.inflateLoopCurU]
  rfl

theorem cursor_limit : inflateRawFastU oneStored 0 1 0 =
    .error "Inflate: fast decode produced 1 bytes, sizeHint was 0" := by
  simp only [inflateRawFastU, show ¬ (0 : Nat) > 1 by decide, ite_false, bind, Except.bind]
  rw [InflateBuf.inflateLoopCurU]
  change (if 1 ≠ (InflateBuf.storedCopyLoop (ByteArray.presize 0) ⟨#[65]⟩ 0 0 1).size
    then _ else _) = _
  rw [storedCopyLoop_size, ite_eq_left (show 1 ≠ (ByteArray.presize 0).size by decide)]
  simp only [storedCopyLoop_size]
  rfl

theorem not_identical : @inflateRawPipeline ≠ @inflateRawFastU := by
  intro eq
  have h := pipeline_limit
  rw [eq, cursor_limit] at h
  exact (by decide : "Inflate: fast decode produced 1 bytes, sizeHint was 0" ≠
    "Inflate: output exceeds maximum size") (Except.error.inj h)

theorem small_eq (data : ByteArray) (start cap hint : Nat) (hs : hint < 16384) :
    inflateRawPipeline data start cap hint = inflateRawFastU data start (min cap hint) hint := by
  unfold inflateRawPipeline inflateRawPipelineWith
  by_cases h : hint > cap
  · rw [Nat.min_eq_left (by omega)]
    simp only [inflateRawFastU, h, ite_true, bind, Except.bind]
    rfl
  · rw [Nat.min_eq_right (by omega)]
    simp only [h, ite_false, hs, ite_true]

end Zip.Native.Pipeline

namespace Zip.Native.Pipeline
open ZipCommon (BitReader)
open InflateBuf Inflate

/-- A finite chain with only stored block headers. A failed payload check
ends the chain. No assumption on the contents of the two decoders' results. -/
inductive Stored (cap : Nat) : BitReader → ByteArray → Nat → Prop where
  | block {br r t : BitReader} {buf : ByteArray} {p : Nat} {f : UInt32}
      (hf : br.readBits 1 = .ok (f,r)) (ht : r.readBits 2 = .ok (0,t))
      (more : ∀ out q b, decodeStoredCur t buf p cap = .ok (out,q,b) →
        f ≠ 1 → Stored cap b out q) : Stored cap br buf p

theorem stored_loop {cap br buf p} (h : Stored cap br buf p) (size : Nat) :
    inflateLoopFused decodeStoredCur br buf p cap size = inflateLoopCurU br buf p cap size := by
  induction h with
  | @block br r t buf p f hf ht _ ih =>
    rw [inflateLoopFused, inflateLoopCurU]
    simp only [hf, ht, bind, Except.bind, pure, Except.pure]
    cases hc : decodeStoredCur t buf p cap with
    | error => rfl
    | ok v =>
      obtain ⟨out,q,b⟩ := v
      simp only
      by_cases he : f = 1
      · simp [he]
      · simp only [beq_iff_eq, he, ↓reduceIte, ih out q b hc he]

theorem stored_eq (data : ByteArray) (start hint : Nat)
    (h : Stored hint { data, pos := start, bitOff := 0 } (ByteArray.presize hint) 0) :
    inflateRawPipelineBulk data start hint hint = inflateRawFastU data start hint hint := by
  rw [pipeline_bulk_eq]
  by_cases hs : hint < 16384
  · simpa using small_eq data start hint hint hs
  simp only [inflateRawPipeline, inflateRawPipelineWith, inflateRawFastU,
    Nat.lt_irrefl, gt_iff_lt, hs, ↓reduceIte, stored_loop h]

end Zip.Native.Pipeline

namespace Zip.Native.InflateBuf

theorem fillBudget_eq (f : Nat → UInt32) (n i : Nat) (t : BudgetTable i)
    (hi : i ≤ n) (hprefix : t.slots = (compileBudget i f).slots) :
    (fillBudget f n i t hi).slots = (compileBudget n f).slots := by
  rw [fillBudget]
  split
  · rename_i h
    apply fillBudget_eq
    change t.slots.push (limitStep (f i)) = _
    rw [hprefix]
    simp only [compileBudget, Array.ofFn_succ, Fin.val_castSucc]
  · have : i = n := by omega
    subst i
    exact hprefix
termination_by n - i

theorem budget_builders_eq (f : Nat → UInt32) (n : Nat) :
    (fillBudget f n 0 ⟨Array.emptyWithCapacity n, by simp, by intro i; exact Fin.elim0 i⟩
      (Nat.zero_le n)).slots = (compileBudget n f).slots := by
  apply fillBudget_eq
  simp [compileBudget]

end Zip.Native.InflateBuf
