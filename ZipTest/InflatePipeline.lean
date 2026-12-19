import ZipTest.Helpers

/-! Regression tests for the exact-size raw DEFLATE decoders. -/

open Zip.Native.Deflate Zip.Native.Inflate

namespace ZipTest.InflatePipeline

private def check (label : String) (src : ByteArray) (start cap hint : Nat)
    (expected : Option (ByteArray × Nat)) : IO Unit := do
  let reference := (inflateRawFastU src start (min cap hint) hint).toOption
  unless reference == expected do
    throw <| IO.userError s!"{label}: unexpected reference result"
  unless (inflateRawPipeline src start cap hint).toOption == reference do
    throw <| IO.userError s!"{label}: fused decoder mismatch"
  unless (inflateRawPipelineBulk src start cap hint).toOption == reference do
    throw <| IO.userError s!"{label}: bulk decoder mismatch"

private def roundtrip (label : String) (data raw : ByteArray) : IO Unit := do
  -- The decoder must leave the trailing bytes unread.
  let framed := ByteArray.mk #[42, 43] ++ raw ++ ByteArray.mk #[44, 45, 46]
  let n := data.size
  check label framed 2 n n (some (data, 2 + raw.size))
  check s!"{label} truncated" (raw.extract 0 (raw.size - 1)) 0 n n none
  check s!"{label} oversized hint" raw 0 (n + 1) (n + 1) none
  if n > 0 then
    check s!"{label} cap exceeded" raw 0 (n - 1) n none
    check s!"{label} short allocation" raw 0 n (n - 1) none

def tests : IO Unit := do
  IO.println "  Fused raw DEFLATE tests..."
  -- Include the dispatch boundary and enough output to enter the hot loop.
  for n in [0, 1, 16383, 16384, 16385] do
    let data := mkCyclicData n
    roundtrip s!"fixed {n}" data (deflateFixedBlock data (lzMatch data 6))
  -- A tiny dynamic payload can cross the output threshold with very few symbols.
  for n in [16383, 16384, 16385] do
    let run := ByteArray.mk (Array.replicate n (97 : UInt8))
    roundtrip s!"dynamic run {n}" run (deflateDynamicBlock run (lzMatch run 6))
  let text := mkTextData 65536
  let dynamic := deflateDynamicBlock text (lzMatch text 6)
  roundtrip "dynamic" text dynamic
  -- A non-final stored block containing 'A', followed by a dynamic block.
  let mixed := ByteArray.mk #[0, 1, 0, 254, 255, 65] ++ dynamic
  roundtrip "mixed" (ByteArray.mk #[65] ++ text) mixed
  let bytes := mkPrngData 131073
  roundtrip "multiple stored blocks" bytes (deflateRaw bytes 0)
  check "reserved block type" (ByteArray.mk #[7]) 0 16384 16384 none
  check "bad stored length complement" (ByteArray.mk #[1, 1, 0, 0, 0, 65]) 0 16384 16384 none
  IO.println "  Fused raw DEFLATE tests passed."

end ZipTest.InflatePipeline
