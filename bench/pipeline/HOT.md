# Comparing the fused Huffman loop with goCurUW

The fused loop uses
`partial_fixpoint` with the tail-monad monotonicity theorem to generate
`fusedLoop.eq_1`. The code does not replay the reference decoder, introduce
fuel, or post-check its own output. The equation is a reasoning principle.
It does not by itself prove termination.

## Counterexample to full return-value equality

[not_equal_on_valid_states](../../Zip/Spec/PipelineEnd.lean) refutes equality
of the internal return tuples for all states with the stated table bounds,
input reservoir invariant, addressable output and hot-loop margin.

The [witness](../../Zip/Spec/PipelineHot.lean) has a one-bit literal code
for A and a one-bit end-of-block code. The low bits of byte 0x02, in decode
order, are 0 and 1. The reservoir holds six bytes. Both decoders finish at
byte cursor 1 and bit position 2, with 46 input bits left. The fused table
is built by buildSteps. Its first cache entry comes from lookup.

| Result | Fused | Kim |
|---|---|---|
| Output bytes at offsets 0, 1, 2 | 65, 0, 64 | 65, 0, 0 |
| Committed bytes | 65 | 65 |
| Next bit | 2 | 2 |

The extra 64 comes from the tag in the wide literal store. This is an
internal loop witness, not a compressed file with a wrong public result.
Hot.same_observation proves equality after projection for this witness.

## General results

* [PipelineHot](../../Zip/Spec/PipelineHot.lean) proves the enumerating
  builder implements its slot function. [PipelineSymbol](../../Zip/Spec/PipelineSymbol.lean)
  connects the 11-bit indexed read to stepFor and proves resolve agrees with
  decodeSymCanon when enough bits are available, including subtable lookup.
* [PipelineWriter](../../Zip/Spec/PipelineWriter.lean) proves the actual
  unified writer's one-literal, two-literal and non-overlapping match cases
  under the stated bounds, and rejection of excessive distance.
  [PipelinePrefix](../../Zip/Spec/PipelinePrefix.lean) covers the split writer.
* [PipelineResume](../../Zip/Spec/PipelineResume.lean) proves cache consistency
  for matching stream prefixes, preservation of the observation across a
  refill, and both margin exits with arbitrary differing scratch suffixes.
* [PipelineEnd](../../Zip/Spec/PipelineEnd.lean) proves the root-table EOB
  case starting from the enumerated table and actual cache lookup.

## Equivalence of the actual decoder

[PipelineCorrect.production](../../Zip/Spec/PipelineCorrect.lean) compares
the real fusedLoop with goCurUW using the enumerated 11-bit table and
initial lookup. The theorem assumes valid, size-bounded code lengths,
an addressable input and output, a consistent bit reservoir and equal
committed prefixes with the same output capacity. It proves equality of
Hot.observe, including rejection, committed bytes, output cursor, buffer
length and next input bit. Scratch bytes can differ as shown above.

[PipelineSlots](../../Zip/Spec/PipelineSlots.lean) proves that unseen high
bits cannot change a short second code. [PipelineClassify](../../Zip/Spec/PipelineClassify.lean)
covers the table cases. [PipelinePacked](../../Zip/Spec/PipelinePacked.lean)
and [PipelineSlow](../../Zip/Spec/PipelineSlow.lean) handle complete and split
matches, extra bits and long codes. Decoder.loop uses induction on remaining
output space, including the unrolled second dispatch and fallback.

[PipelineBlocks](../../Zip/Spec/PipelineBlocks.lean) discharges the table
and reservoir hypotheses at the call sites and composes stored, fixed and
dynamic blocks by induction on remaining input bits. When a dynamic block
skips the fused table, both sides use the cursor decoder. Their uncommitted
bytes may still differ after a previous block. Applying the block lemma
to buffers (a, a) and (a, b) relates both cursor results to the same fused
result on a, so their projections agree independently of the cost heuristic.

The public theorem
`Zip.Native.Pipeline.exact_size` holds for every byte array, starting offset
and hint below USize.size when both limits equal the hint. Equality after
Except.toOption means both reject or both return exactly the same complete
byte array and ending byte offset. No validity assumption on the input or
accuracy assumption on the hint is needed for that comparison.

For arbitrary policy limits, `raw` and `raw_bulk` use the benchmark's
reference limit of min cap hint. Diagnostic text, resource exhaustion,
runtime primitives and compiled machine code are outside this claim.
Equivalence inherits any shared bugs in the reference decoder.

## Checks

```sh
lake build Zip.Spec.PipelineBlocks Zip.Spec.PipelineEnd Zip.Spec.PipelineWriter Zip.Spec.PipelineBoundary
lake env lean bench/pipeline/VerifiedAxioms.lean
lake env lean bench/pipeline/HotAxioms.lean
lake env lean bench/pipeline/Axioms.lean
python3 bench/cases.py > ../cases.bin
lake build pipelineBench
LEAN_ABORT_ON_PANIC=1 .lake/build/bin/pipelineBench check ../cases.bin
```

The three axiom reports cover 35 declarations. The eight additional checks
include both public wrappers and the full loop. The byte projection and blend
lemmas in InflateFastCorrect were reproved by bit extensionality to remove
native reflection from these dependencies. No decoder logic in Kim's
implementation changed.
