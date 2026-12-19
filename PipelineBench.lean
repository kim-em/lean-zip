import Zip.Native.InflatePipeline
open Zip.Native.Inflate
def variants : Array String := #["base", "current", "combined"]
@[noinline] def runVariant (variant : String) (src : ByteArray) (off cap n : Nat) :
    Except String (ByteArray × Nat) :=
  match variant with
  | "base" => inflateRawFastU src off (min cap n) n
  | "current" => inflateRawPipeline src off cap n
  | "combined" => inflateRawPipelineBulk src off cap n
  | _ => .error "unknown variant"
@[noinline] def runOne (v : String) (src : ByteArray) (n : Nat) :=
  runVariant v src 0 n n
def check (v : String) (src : ByteArray) (off cap n : Nat) (id : String) : IO Unit := do
  match inflateRawFastU src off (min cap n) n, runVariant v src off cap n with
  | .error _, .error _ => pure ()
  | .ok (a,i), .ok (b,j) =>
    unless i == j && a == b do throw <| IO.userError s!"{id}: content/end mismatch"
  | _, _ => throw <| IO.userError s!"{id}: acceptance mismatch"

def word (a : ByteArray) (p : Nat) : Nat :=
  a[p]!.toNat + 256*a[p+1]!.toNat + 65536*a[p+2]!.toNat + 16777216*a[p+3]!.toNat

def validate (v : String) (args : List String) : IO Unit := do
  let a ← IO.FS.readBinFile args.head!
  let mut p := 0
  for i in [:512] do
    let n := word a p
    let m := word a (p+4)
    p := p+8
    let ref := a.extract p (p+n)
    let raw := a.extract (p+n) (p+n+m)
    p := p+n+m
    let src := (ByteArray.mk #[42,1,3]) ++ raw ++ (ByteArray.mk #[0,1,2,3,4,5,6,7])
    let (out,j) ← IO.ofExcept (runVariant v src 3 n n)
    unless out == ref && j == m+3 do throw <| IO.userError s!"{i}: zlib mismatch"
    check v raw 0 n n s!"{i}: exact"
    check v raw 0 (n+1) (n+1) s!"{i}: oversized"
    check v raw 0 n (n+1) s!"{i}: cap"
    check v raw 0 n (n-1) s!"{i}: undersized"
    for cut in [0,m/2,m-1] do
      check v (raw.extract 0 cut) 0 n n s!"{i}: truncated {cut}"
    for q in [0,m/3,m/2,m-1] do
      check v (raw.set! q (raw[q]! ^^^ 0x81)) 0 n n s!"{i}: corrupt {q}"
  unless p == a.size do throw <| IO.userError "trailing data"
  IO.println s!"{v}: 512 zlib reference checks and 5632 differential checks passed"

def timed (v : String) (src : ByteArray) (n reps : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  for _ in [:reps] do
    let (out, consumed) ← IO.ofExcept (runOne v src n)
    if out.size != n || consumed != src.size then throw <| IO.userError "size mismatch"
  return (← IO.monoNanosNow) - start

def main (args : List String) : IO Unit := do
  if args.length < 2 then
    throw <| IO.userError "Expected check CASES or ROUNDS VARIANTS PATH..."
  if args.head? == some "check" then
    for v in variants do validate v (args.drop 1)
    return
  let chosen := (args[1]!.splitOn ",").toArray
  let chosen := if args[1]! == "all" then variants else chosen
  let rounds := (args.headD "6").toNat!
  for path in args.drop 2 do
    let src ← IO.FS.readBinFile (path ++ ".def")
    let ref ← IO.FS.readBinFile path
    let n := ref.size
    let reps := max 1 (4194304 / n)
    let variants := chosen
    for v in variants do
      let (out, consumed) ← IO.ofExcept (runOne v src n)
      if out != ref || consumed != src.size then throw <| IO.userError s!"{path}: {v} mismatch"
    for i in [:rounds] do
      let order := if i % 2 == 0 then variants else variants.reverse
      for j in [:order.size] do
        let v := order[(j + i/2) % order.size]!
        let ns ← timed v src n reps
        IO.println s!"{path},{n},{v},{i},{reps},{ns}"
