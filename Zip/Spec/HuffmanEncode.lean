import Zip.Spec.Huffman
import ZipForStd.List
import ZipForStd.Array

/-!
# Huffman Code Length Computation from Symbol Frequencies

Spec-level algorithm for computing optimal Huffman code lengths from symbol
frequencies. This is the encoding direction: given how often each symbol
appears, determine the bit length of each symbol's codeword.

The algorithm:
1. Create leaf nodes for symbols with frequency > 0
2. Repeatedly merge the two lightest nodes (standard Huffman construction)
3. Extract code depths from the resulting tree
4. Limit depths to `maxBits` (15 for DEFLATE), with a Kraft inequality fixup

The key correctness property is that the computed lengths satisfy
`Huffman.Spec.ValidLengths`, ensuring the canonical construction produces
a valid prefix-free code.

Definitions and types for the canonical code construction (from given lengths)
are in `Zip.Spec.Huffman`. Kraft inequality analysis is in `Zip.Spec.HuffmanKraft`.
Property theorems are in `Zip.Spec.HuffmanTheorems`.
-/

namespace Huffman.Spec

/-! ## Binary tree for Huffman construction -/

/-- Binary tree for Huffman code construction. Leaves carry a symbol,
    internal nodes carry the combined weight of their subtrees. -/
inductive BuildTree where
  | leaf (weight : Nat) (sym : Nat)
  | node (weight : Nat) (left right : BuildTree)
deriving Repr

/-- Weight of a Huffman tree node. -/
def BuildTree.weight : BuildTree → Nat
  | .leaf w _ => w
  | .node w _ _ => w

/-! ## Tree construction -/

/-- Insert a tree into a list sorted by weight (ascending). -/
def insertByWeight (t : BuildTree) : List BuildTree → List BuildTree
  | [] => [t]
  | x :: xs =>
    if t.weight ≤ x.weight then t :: x :: xs
    else x :: insertByWeight t xs

/-- `insertByWeight` preserves list length plus one. -/
theorem insertByWeight_length (t : BuildTree) (xs : List BuildTree) :
    (insertByWeight t xs).length = xs.length + 1 := by
  induction xs with
  | nil => simp only [insertByWeight, List.length_cons, List.length_nil]
  | cons x xs ih =>
    simp only [insertByWeight]
    split <;> simp only [List.length_cons, ih] <;> omega

/-- Build a Huffman tree from a list of trees sorted by weight.
    Repeatedly merges the two lightest trees until one remains.
    Precondition: the input list should be non-empty and sorted by weight. -/
def buildHuffmanTree : List BuildTree → BuildTree
  | [] => .leaf 0 0
  | [t] => t
  | t1 :: t2 :: rest =>
    let merged := BuildTree.node (t1.weight + t2.weight) t1 t2
    buildHuffmanTree (insertByWeight merged rest)
termination_by xs => xs.length
decreasing_by simp only [insertByWeight_length, List.length_cons]; omega

/-! ## Depth extraction -/

/-- Extract the depth of each symbol in the tree, as (symbol, depth) pairs. -/
def BuildTree.depths (t : BuildTree) (depth : Nat := 0) :
    List (Nat × Nat) :=
  match t with
  | .leaf _ sym => [(sym, depth)]
  | .node _ l r => l.depths (depth + 1) ++ r.depths (depth + 1)

/-! ## Code length computation pipeline -/

/-- Assign code lengths into a list indexed by symbol number.
    Symbols not mentioned in `depths` get length 0. -/
def assignLengths (depths : List (Nat × Nat)) (numSymbols : Nat) : List Nat :=
  let init := List.replicate numSymbols 0
  depths.foldl (fun acc (sym, len) =>
    if sym < acc.length then acc.set sym len else acc) init

/-- Kraft sum of a list of depths, relative to normalization constant `D`:
    `∑ 2^(D - dᵢ)` where dᵢ are the depths. -/
def kraftSum (depths : List Nat) (D : Nat) : Nat :=
  depths.foldl (fun acc d => acc + 2 ^ (D - d)) 0

/-- Fix code lengths to satisfy the Kraft inequality. If the Kraft sum
    exceeds `2^maxBits`, set all non-zero lengths to `maxBits`.
    This produces valid (though potentially suboptimal) codes. -/
def fixKraftList (lengths : List Nat) (maxBits : Nat) : List Nat :=
  if kraftSum (lengths.filter (· != 0)) maxBits ≤ 2 ^ maxBits then lengths
  else lengths.map fun l => if l == 0 then 0 else maxBits

/-! ## Proper length-limiting (zlib `gen_bitlen`, not the flat fallback)

The naive "cap each depth at `maxBits`, and if that breaks the Kraft inequality
flatten *every* code to `maxBits`" is catastrophic: a Huffman tree whose natural
depth exceeds the limit by even one bit collapses to a uniform `maxBits`-bit
code, which is worse than fixed Huffman — so the encoder silently falls back to a
fixed block, giving up 20–30% on every large file. Instead we redistribute the
overflow the way zlib's `gen_bitlen` does: cap, then repair the small Kraft
overflow by moving leaves through the `bl_count` histogram, and assign the
resulting lengths to symbols by decreasing frequency.

These functions are *heuristics* — they decide only how many codes get each
length. `fixKraftList` still wraps the result, so validity (`ValidLengths`) is
guaranteed regardless, and they carry no proof obligation; the only properties
the proofs use are structural (every produced length is in `[1, maxBits]`, and
every symbol receives one), which the `zip`+padding shape below makes immediate. -/

/-- Histogram fold underlying `cappedBlCount`: process the remaining `(sym, depth)`
    pairs into the accumulator `bl`, incrementing the capped-depth bucket for each.
    Structural recursion (over the loop body of the original `for`) so invariants can
    be proved by induction on `depths` — see CLAUDE.md "Opaque loop functions". -/
def cappedBlCountAux (maxBits : Nat) : List (Nat × Nat) → Array Nat → Array Nat
  | [], bl => bl
  | p :: rest, bl =>
    let dc := min p.2 maxBits
    cappedBlCountAux maxBits rest (bl.set! dc ((bl.getD dc 0) + 1))

/-- Histogram of code lengths after capping each natural depth at `maxBits`. -/
def cappedBlCount (depths : List (Nat × Nat)) (maxBits : Nat) : Array Nat :=
  cappedBlCountAux maxBits depths (Array.replicate (maxBits + 2) 0)

/-- Largest length `≤ start` with a positive count in `bl` (0 if none). -/
def findBelow (bl : Array Nat) (start : Nat) : Nat :=
  if start = 0 then 0
  else if bl.getD start 0 > 0 then start
  else findBelow bl (start - 1)
termination_by start

/-- Kraft sum of a `bl_count` histogram in units of `2^-maxBits`:
    `Σ_l bl[l]·2^(maxBits−l)` over `l ∈ [1, maxBits]`. A complete code sums to
    exactly `2^maxBits`; a capped histogram exceeds it by the overflow the
    repair must remove. -/
def blKraft (bl : Array Nat) (maxBits : Nat) : Nat :=
  (List.range maxBits).foldl (fun acc i => acc + bl.getD (i + 1) 0 * 2 ^ (maxBits - (i + 1))) 0

/-- A single zlib `gen_bitlen` redistribution step (the body of `repairBl`'s
    recursive case): take the deepest depth `bits` below `maxBits` with a leaf,
    move that leaf to `bits+1` and pair it with an overflow leaf pulled up from
    `maxBits`. The updates must be sequential `set!`s on the current array: when
    `bits + 1 = maxBits` the `+2` and `−1` compose on the same entry (a chained
    read of the *original* array here used to overwrite the increment, silently
    dropping leaves and forcing the flat `fixKraftList` fallback — emitting
    incomplete codes that zlib's inflate rejects). When well-defined
    (`1 ≤ bits`, `bits+1 ≤ maxBits`, a leaf at `bits` and one at `maxBits`) it
    lowers `blKraft` by exactly 1 (see `repairStep_kraft`). Heuristic only. -/
def repairStep (bl : Array Nat) (bits maxBits : Nat) : Array Nat :=
  let bl := bl.set! bits ((bl.getD bits 0) - 1)
  let bl := bl.set! (bits + 1) ((bl.getD (bits + 1) 0) + 2)
  bl.set! maxBits ((bl.getD maxBits 0) - 1)

/-- Repair a capped `bl_count` so the code is complete (Kraft-exact) within
    `maxBits`: repeatedly apply `repairStep`. Each step lowers the Kraft sum by
    exactly 1 (in `2^-maxBits` units) and preserves the leaf count, so calling
    it with `excess = blKraft bl maxBits − 2^maxBits` lands exactly on a
    complete code. Heuristic only. -/
def repairBl (bl : Array Nat) (excess maxBits : Nat) : Array Nat :=
  match excess with
  | 0 => bl
  | e + 1 =>
    let bits := findBelow bl (maxBits - 1)
    if bits == 0 then bl  -- defensive: unreachable while over-subscribed
    else repairBl (repairStep bl bits maxBits) e maxBits

/-- The multiset of code lengths a `bl_count` histogram describes, ascending:
    `bl.getD l 0` copies of each `l ∈ [1, maxBits]`. Every element is in
    `[1, maxBits]` by construction (the only fact the proofs need). -/
def expandBl (bl : Array Nat) (maxBits : Nat) : List Nat :=
  (List.range maxBits).flatMap (fun i => List.replicate (bl.getD (i + 1) 0) (i + 1))

/-- Total number of codewords a `bl_count` histogram describes: `Σ_l bl[l]` over
    `l ∈ [1, maxBits]`. This is the length of `expandBl` (see `expandBl_length`); the
    repair preserves it, so it equals the leaf count of the source Huffman tree. -/
def blCountSum (bl : Array Nat) (maxBits : Nat) : Nat :=
  (List.range maxBits).foldl (fun acc i => acc + bl.getD (i + 1) 0) 0

/-- Proper length-limited Huffman lengths as `(symbol, length)` pairs: build the
    tree, cap+repair its depths into a complete `≤ maxBits` code, and hand the
    lengths to symbols by decreasing frequency (most frequent → shortest). The
    `maxBits` padding guarantees every symbol gets a length even if the heuristic
    repair under-produces; on the common path only the real lengths are used. -/
def limitedPairs (nonzero : List (Nat × Nat)) (maxBits : Nat) : List (Nat × Nat) :=
  let leaves := (nonzero.map fun p => BuildTree.leaf p.2 p.1).mergeSort
                  (fun a b => a.weight ≤ b.weight)
  let depths := (buildHuffmanTree leaves).depths
  let capped := cappedBlCount depths maxBits
  let bl := repairBl capped (blKraft capped maxBits - 2 ^ maxBits) maxBits
  let symsByFreq := (nonzero.mergeSort (fun a b => b.2 ≤ a.2)).map (·.1)
  symsByFreq.zip (expandBl bl maxBits ++ List.replicate symsByFreq.length maxBits)

/-- Compute Huffman code lengths from symbol frequencies.
    `freqs` is a list of (symbol, frequency) pairs.
    Returns a list of length `numSymbols` where index `i` is the code length
    for symbol `i` (0 means the symbol has no codeword).

    Multi-symbol inputs use proper length-limiting (`limitedPairs`); the result
    is wrapped in `fixKraftList`, which guarantees the Kraft inequality (and hence
    `ValidLengths`) even if the heuristic repair ever leaves a residual overflow. -/
def computeCodeLengths (freqs : List (Nat × Nat)) (numSymbols : Nat)
    (maxBits : Nat := 15) : List Nat :=
  let nonzero := freqs.filter (fun (_, f) => f > 0)
  if nonzero.isEmpty then List.replicate numSymbols 0
  else if nonzero.length == 1 then
    let (sym, _) := nonzero.head!
    assignLengths [(sym, 1)] numSymbols
  else
    fixKraftList (assignLengths (limitedPairs nonzero maxBits) numSymbols) maxBits

/-! ## Properties -/

/-- Folding `List.set` preserves list length. -/
private theorem foldl_set_length (depths : List (Nat × Nat)) (acc : List Nat) :
    (depths.foldl (fun acc (p : Nat × Nat) =>
      if p.1 < acc.length then acc.set p.1 p.2 else acc) acc).length = acc.length := by
  induction depths generalizing acc with
  | nil => simp only [List.foldl_nil]
  | cons d ds ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih, List.length_set]
    · exact ih acc

/-- `assignLengths` produces a list of the requested length. -/
theorem assignLengths_length (depths : List (Nat × Nat)) (n : Nat) :
    (assignLengths depths n).length = n := by
  simp only [assignLengths]
  rw [foldl_set_length]
  exact List.length_replicate ..

/-- `computeCodeLengths` produces a list of length `numSymbols`. -/
theorem computeCodeLengths_length (freqs : List (Nat × Nat)) (n : Nat) (maxBits : Nat) :
    (computeCodeLengths freqs n maxBits).length = n := by
  simp only [computeCodeLengths]
  split
  · exact List.length_replicate ..
  · split
    · exact assignLengths_length ..
    · simp only [fixKraftList]
      split
      · exact assignLengths_length ..
      · simp only [List.length_map]; exact assignLengths_length ..

/-! ## Tree structure properties -/

/-- Every `BuildTree` has non-empty depths. -/
theorem BuildTree.depths_ne_nil (t : BuildTree) (d : Nat) :
    t.depths d ≠ [] := by
  match t with
  | .leaf _ _ => simp only [depths, ne_eq, List.cons_ne_nil, not_false_eq_true]
  | .node _ l r =>
    simp only [depths, ne_eq]
    cases hl : l.depths (d + 1) with
    | nil => exact absurd hl (l.depths_ne_nil _)
    | cons x xs => simp only [List.append_ne_nil_of_left_ne_nil, ne_eq, List.cons_ne_nil,
        not_false_eq_true]

/-- Every tree built by `buildHuffmanTree` from a non-empty list has at least
    one leaf, so `depths` is non-empty. -/
theorem buildTree_depths_nonempty (ts : List BuildTree) :
    (buildHuffmanTree ts).depths ≠ [] :=
  (buildHuffmanTree ts).depths_ne_nil 0

/-- All depths in a `BuildTree` are ≥ the starting depth parameter. -/
theorem BuildTree.depths_ge (t : BuildTree) (d : Nat) :
    ∀ p ∈ t.depths d, p.2 ≥ d := by
  match t with
  | .leaf _ s => simp only [depths, List.mem_cons, List.mem_nil_iff, or_false, forall_eq,
      Nat.le_refl]
  | .node _ l r =>
    simp only [depths, List.mem_append]
    intro p hp
    cases hp with
    | inl h => exact Nat.le_of_succ_le (l.depths_ge (d + 1) p h)
    | inr h => exact Nat.le_of_succ_le (r.depths_ge (d + 1) p h)

/-! ## ValidLengths proof -/

/-- Elements of a list after `set` are bounded if the original and the new value are. -/
private theorem foldl_set_bounded (depths : List (Nat × Nat)) (acc : List Nat) (bound : Nat)
    (hacc : ∀ l ∈ acc, l ≤ bound)
    (hdepths : ∀ p ∈ depths, p.2 ≤ bound) :
    ∀ l ∈ depths.foldl (fun acc (p : Nat × Nat) =>
      if p.1 < acc.length then acc.set p.1 p.2 else acc) acc,
    l ≤ bound := by
  induction depths generalizing acc with
  | nil => exact hacc
  | cons d ds ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro l hl
      split at hl
      · cases List.mem_or_eq_of_mem_set hl with
        | inl hmem => exact hacc l hmem
        | inr heq => exact heq ▸ hdepths d (List.mem_cons_self ..)
      · exact hacc l hl
    · exact fun p hp => hdepths p (List.mem_cons_of_mem _ hp)

/-- `assignLengths` with all values ≤ maxBits produces lengths ≤ maxBits. -/
theorem assignLengths_bounded (depths : List (Nat × Nat)) (n maxBits : Nat)
    (h : ∀ p ∈ depths, p.2 ≤ maxBits) :
    ∀ l ∈ assignLengths depths n, l ≤ maxBits := by
  exact foldl_set_bounded depths _ maxBits
    (fun l hl => by have := List.eq_of_mem_replicate hl; omega) h

/-- Filtering nonzero elements from an all-zero list gives the empty list. -/
private theorem filter_ne_zero_replicate (n : Nat) :
    (List.replicate n (0 : Nat)).filter (· != 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, ih]

/-- Setting one position to 1 in an all-zero list, then filtering nonzero, gives `[1]`. -/
private theorem filter_ne_zero_replicate_set (n i : Nat) (hi : i < n) :
    ((List.replicate n (0 : Nat)).set i 1).filter (· != 0) = [1] := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [List.replicate_succ, List.set_cons_zero, List.filter_cons,
        filter_ne_zero_replicate]; rfl
    | succ i =>
      simp only [List.replicate_succ, List.set_cons_succ, List.filter_cons,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih i (by omega)]

/-- `ValidLengths` holds for a single symbol with length 1.

    The result has at most one nonzero entry (value 1).
    Kraft contribution: 2^(maxBits - 1) ≤ 2^maxBits. -/
private theorem validLengths_single (sym n maxBits : Nat) (hmb : maxBits > 0) :
    ValidLengths (assignLengths [(sym, 1)] n) maxBits := by
  constructor
  · exact assignLengths_bounded [(sym, 1)] n maxBits (by
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp; omega)
  · simp only [assignLengths, List.foldl_cons, List.foldl_nil, List.length_replicate]
    by_cases h : sym < n
    · simp only [h, ↓reduceIte, filter_ne_zero_replicate_set _ _ h,
        List.foldl_cons, List.foldl_nil]
      -- Goal: 0 + 2^(maxBits - 1) ≤ 2^maxBits
      simp only [Nat.zero_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp only [h, ↓reduceIte, filter_ne_zero_replicate, List.foldl_nil]
      exact Nat.zero_le _

/-- `kraftSum` with a non-zero initial accumulator. -/
private theorem kraftSum_init (depths : List Nat) (D init : Nat) :
    depths.foldl (fun acc d => acc + 2 ^ (D - d)) init =
    init + kraftSum depths D := by
  induction depths generalizing init with
  | nil => simp only [List.foldl_nil, kraftSum, Nat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, kraftSum]
    rw [ih, ih (0 + 2 ^ (D - x))]
    omega

/-- `kraftSum` distributes over append. -/
private theorem kraftSum_append (l₁ l₂ : List Nat) (D : Nat) :
    kraftSum (l₁ ++ l₂) D = kraftSum l₁ D + kraftSum l₂ D := by
  simp only [kraftSum, List.foldl_append]
  exact kraftSum_init l₂ D _

/-- `kraftSum` of a cons: pull the head's contribution out front. -/
private theorem kraftSum_cons (a : Nat) (l : List Nat) (D : Nat) :
    kraftSum (a :: l) D = 2 ^ (D - a) + kraftSum l D := by
  simp only [kraftSum, List.foldl_cons, Nat.zero_add]
  exact kraftSum_init l D _

/-- `kraftSum` of a `replicate`: `k` copies of depth `v` contribute `k · 2^(D−v)`. -/
private theorem kraftSum_replicate (k v D : Nat) :
    kraftSum (List.replicate k v) D = k * 2 ^ (D - v) := by
  induction k with
  | zero => simp only [List.replicate_zero, kraftSum, List.foldl_nil, Nat.zero_mul]
  | succ k ih => rw [List.replicate_succ, kraftSum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- The Kraft sum of the histogram-expanded length list, taken over an arbitrary
    list of bit-lengths `is`, equals the per-length `bl[l]·2^(maxBits−l)` sum. The
    `blKraft`/`expandBl` correspondence below is the `is = List.range maxBits` case. -/
private theorem kraftSum_flatMap_replicate (bl : Array Nat) (maxBits : Nat) (is : List Nat) :
    kraftSum (is.flatMap (fun i => List.replicate (bl.getD (i + 1) 0) (i + 1))) maxBits
      = is.foldl (fun acc i => acc + bl.getD (i + 1) 0 * 2 ^ (maxBits - (i + 1))) 0 := by
  induction is with
  | nil => simp only [List.flatMap_nil, kraftSum, List.foldl_nil]
  | cons x xs ih =>
    rw [List.flatMap_cons, kraftSum_append, kraftSum_replicate, ih,
      List.foldl_cons, Nat.zero_add, ← List.foldl_add_init]

/-- `kraftSum` of `expandBl` equals the histogram Kraft sum `blKraft`. The expanded
    length multiset and the `bl_count` histogram describe the same code, so they have
    the same Kraft sum — this is the bridge that lets the histogram-level completeness
    of `repairBl` transfer to the length list `limitedPairs` hands out. -/
theorem expandBl_kraft (bl : Array Nat) (maxBits : Nat) :
    kraftSum (expandBl bl maxBits) maxBits = blKraft bl maxBits :=
  kraftSum_flatMap_replicate bl maxBits (List.range maxBits)

/-- `kraftSum` depends only on the *multiset* of depths: a permutation of the depth
    list leaves the Kraft sum unchanged. The code `limitedPairs` hands to symbols is a
    permutation of `expandBl`, so this is what lets the histogram-level Kraft equality
    transfer to the per-symbol length list. -/
theorem kraftSum_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) (D : Nat) :
    kraftSum l₁ D = kraftSum l₂ D := by
  simp only [kraftSum]
  exact h.foldl_eq' (fun _ _ _ _ z => by omega) 0

/-- Length of the histogram-expanded length list over an arbitrary index list `is`,
    matching the `kraftSum_flatMap_replicate` shape. -/
private theorem length_flatMap_replicate (bl : Array Nat) (is : List Nat) :
    (is.flatMap (fun i => List.replicate (bl.getD (i + 1) 0) (i + 1))).length
      = is.foldl (fun acc i => acc + bl.getD (i + 1) 0) 0 := by
  induction is with
  | nil => simp only [List.flatMap_nil, List.length_nil, List.foldl_nil]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_replicate, ih,
      List.foldl_cons, Nat.zero_add, ← List.foldl_add_init]

/-- The number of lengths `expandBl` emits is exactly the histogram leaf count
    `blCountSum`. Together with `repairBl` preserving `blCountSum`, this pins the
    emitted code to the same number of symbols the source tree had. -/
theorem expandBl_length (bl : Array Nat) (maxBits : Nat) :
    (expandBl bl maxBits).length = blCountSum bl maxBits :=
  length_flatMap_replicate bl (List.range maxBits)

/-! ## Per-step `blKraft` accounting for `repairStep`

The histogram-level core of the completeness proof (closing #2536's hard half):
one `repairStep` lowers `blKraft` by *exactly* 1 when it is well-defined. The
recursive `blKraftFrom` mirrors `blKraft`'s range-fold but is far easier to do
`set!`/induction proofs on; it is the local analogue of `kraftSumFrom` in
`Zip/Spec/HuffmanKraft.lean` (kept separate here because `blKraft` reads cells
with `getD` rather than `getElem!`). `blKraftFrom bl b 1` is also the level-`b`
prefix Kraft sum the loop's feasibility invariant will need. -/

/-- `a.getD i 0 = a[i]!` for `Nat` arrays (`getElem!`'s default is `0`). -/
private theorem getD0_eq_getElem! (a : Array Nat) (i : Nat) : a.getD i 0 = a[i]! :=
  Array.getElem!_eq_getD.symm

/-- `set!` then `getD` at the same in-bounds index returns the new value. -/
private theorem getD0_set!_self (bl : Array Nat) (l v : Nat) (hl : l < bl.size) :
    (bl.set! l v).getD l 0 = v := by
  rw [getD0_eq_getElem!, Array.getElem!_set!_self bl l v hl]

/-- `set!` then `getD` at a different index returns the original value. -/
private theorem getD0_set!_ne (bl : Array Nat) (l b v : Nat) (h : b ≠ l) :
    (bl.set! l v).getD b 0 = bl.getD b 0 := by
  rw [getD0_eq_getElem!, Array.getElem!_set!_ne bl l b v (Ne.symm h), getD0_eq_getElem!]

/-- Recursive prefix-`blKraft`: `Σ_{i=b}^{maxBits} bl.getD i 0 · 2^(maxBits−i)`.
    Recursive analogue of `blKraft`'s range-fold, tractable for `set!`/induction
    proofs. `blKraft bl maxBits = blKraftFrom bl maxBits 1` (see `blKraft_eq_from`). -/
def blKraftFrom (bl : Array Nat) (maxBits b : Nat) : Nat :=
  if b > maxBits then 0
  else bl.getD b 0 * 2 ^ (maxBits - b) + blKraftFrom bl maxBits (b + 1)
termination_by maxBits + 1 - b
decreasing_by omega

/-- Unfolding lemma for `blKraftFrom` when `b ≤ maxBits`. -/
theorem blKraftFrom_unfold (bl : Array Nat) (maxBits b : Nat) (hb : b ≤ maxBits) :
    blKraftFrom bl maxBits b =
      bl.getD b 0 * 2 ^ (maxBits - b) + blKraftFrom bl maxBits (b + 1) := by
  rw [blKraftFrom]; exact ite_eq_right (by omega)

/-- `blKraftFrom` past `maxBits` is zero. -/
theorem blKraftFrom_gt (bl : Array Nat) (maxBits b : Nat) (hb : b > maxBits) :
    blKraftFrom bl maxBits b = 0 := by
  rw [blKraftFrom]; exact ite_eq_left hb

/-- Partial sums of `blKraft`'s range-fold telescope into `blKraftFrom`. -/
private theorem blKraftFrom_eq_aux (bl : Array Nat) (maxBits : Nat) :
    ∀ j, j ≤ maxBits →
      (List.range j).foldl (fun acc i => acc + bl.getD (i + 1) 0 * 2 ^ (maxBits - (i + 1))) 0
        + blKraftFrom bl maxBits (j + 1) = blKraftFrom bl maxBits 1 := by
  intro j
  induction j with
  | zero => intro _; simp only [List.range_zero, List.foldl_nil, Nat.zero_add]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.add_assoc, ← blKraftFrom_unfold bl maxBits (k + 1) (by omega)]
    exact ih (by omega)

/-- `blKraft` equals the recursive `blKraftFrom` started at level 1. -/
theorem blKraft_eq_from (bl : Array Nat) (maxBits : Nat) :
    blKraft bl maxBits = blKraftFrom bl maxBits 1 := by
  have h := blKraftFrom_eq_aux bl maxBits maxBits (Nat.le_refl _)
  rw [blKraftFrom_gt bl maxBits (maxBits + 1) (by omega), Nat.add_zero] at h
  rw [blKraft]; exact h

/-- A single `set!` at level `l` shifts `blKraftFrom` additively: the level-`l`
    term changes from `bl.getD l 0 · 2^(maxBits−l)` to `v · 2^(maxBits−l)`, and
    only at positions `b ≤ l`. Additive form (no `Nat` subtraction). -/
theorem blKraftFrom_set (bl : Array Nat) (maxBits l v b : Nat)
    (hl : l < bl.size) (hlM : l ≤ maxBits) :
    blKraftFrom (bl.set! l v) maxBits b + (if b ≤ l then bl.getD l 0 * 2 ^ (maxBits - l) else 0)
      = blKraftFrom bl maxBits b + (if b ≤ l then v * 2 ^ (maxBits - l) else 0) := by
  if hb : b > maxBits then
    rw [blKraftFrom_gt _ _ _ hb, blKraftFrom_gt _ _ _ hb, ite_eq_right (by omega), ite_eq_right (by omega)]
  else
    have hbM : b ≤ maxBits := by omega
    rw [blKraftFrom_unfold (bl.set! l v) maxBits b hbM, blKraftFrom_unfold bl maxBits b hbM]
    have ih := blKraftFrom_set bl maxBits l v (b + 1) hl hlM
    if hbl : b = l then
      subst hbl
      rw [ite_eq_right (show ¬ b + 1 ≤ b from by omega), ite_eq_right (show ¬ b + 1 ≤ b from by omega)] at ih
      rw [getD0_set!_self bl b v hl, ite_eq_left (Nat.le_refl b), ite_eq_left (Nat.le_refl b)]
      omega
    else
      rw [getD0_set!_ne bl l b v hbl]
      by_cases hlt : b ≤ l
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        rw [ite_eq_left (show b + 1 ≤ l from by omega), ite_eq_left (show b + 1 ≤ l from by omega)] at ih
        omega
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        rw [ite_eq_right (show ¬ b + 1 ≤ l from by omega), ite_eq_right (show ¬ b + 1 ≤ l from by omega)] at ih
        omega
termination_by maxBits + 1 - b
decreasing_by omega

/-- Decrementing the leaf count at level `l` (with a leaf present) lowers
    `blKraft` by `2^(maxBits−l)`. Additive form. -/
theorem blKraft_set_dec (bl : Array Nat) (maxBits l : Nat)
    (hl1 : 1 ≤ l) (hlM : l ≤ maxBits) (hsz : l < bl.size) (hpos : 1 ≤ bl.getD l 0) :
    blKraft (bl.set! l (bl.getD l 0 - 1)) maxBits + 2 ^ (maxBits - l) = blKraft bl maxBits := by
  rw [blKraft_eq_from, blKraft_eq_from]
  have hset := blKraftFrom_set bl maxBits l (bl.getD l 0 - 1) 1 hsz hlM
  rw [ite_eq_left hl1, ite_eq_left hl1] at hset
  have hcw : (bl.getD l 0 - 1) * 2 ^ (maxBits - l) + 2 ^ (maxBits - l)
      = bl.getD l 0 * 2 ^ (maxBits - l) := by
    obtain ⟨c, hc⟩ : ∃ c, bl.getD l 0 = c + 1 := ⟨bl.getD l 0 - 1, by omega⟩
    rw [hc, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  omega

/-- Adding two leaves at level `l` raises `blKraft` by `2·2^(maxBits−l)`. -/
theorem blKraft_set_inc2 (bl : Array Nat) (maxBits l : Nat)
    (hl1 : 1 ≤ l) (hlM : l ≤ maxBits) (hsz : l < bl.size) :
    blKraft (bl.set! l (bl.getD l 0 + 2)) maxBits = blKraft bl maxBits + 2 * 2 ^ (maxBits - l) := by
  rw [blKraft_eq_from, blKraft_eq_from]
  have hset := blKraftFrom_set bl maxBits l (bl.getD l 0 + 2) 1 hsz hlM
  rw [ite_eq_left hl1, ite_eq_left hl1] at hset
  have hcw : (bl.getD l 0 + 2) * 2 ^ (maxBits - l)
      = bl.getD l 0 * 2 ^ (maxBits - l) + 2 * 2 ^ (maxBits - l) := by rw [Nat.add_mul]
  omega

/-- **Per-step accounting (histogram core of #2536).** One well-defined
    `repairStep` lowers `blKraft` by exactly 1: the `−1` at `bits` removes
    `2^(maxBits−bits)`, the `+2` at `bits+1` adds `2·2^(maxBits−bits−1) =
    2^(maxBits−bits)` back, and the `−1` at `maxBits` removes exactly `2^0 = 1`.
    The aliasing case `bits+1 = maxBits` is handled by reading the *current*
    array at each `set!` (the value pulled up at `maxBits` is then `≥ 2`). -/
theorem repairStep_kraft (bl : Array Nat) (bits maxBits : Nat)
    (hb1 : 1 ≤ bits) (hbM : bits + 1 ≤ maxBits) (hsize : maxBits < bl.size)
    (hposb : 1 ≤ bl.getD bits 0) (hposM : 1 ≤ bl.getD maxBits 0) :
    blKraft (repairStep bl bits maxBits) maxBits + 1 = blKraft bl maxBits := by
  simp only [repairStep]
  -- decrement at `bits` on `bl`, then abstract the result as `A`
  have e1 := blKraft_set_dec bl maxBits bits hb1 (by omega) (by omega) hposb
  generalize hA : bl.set! bits (bl.getD bits 0 - 1) = A at e1 ⊢
  have hAsz : A.size = bl.size := by rw [← hA, Array.size_set!]
  -- add two at `bits+1` on `A`
  have e2 := blKraft_set_inc2 A maxBits (bits + 1) (by omega) hbM (by rw [hAsz]; omega)
  -- the leaf pulled up at `maxBits` is present (≥ 2 in the aliasing case)
  have hposM2 : 1 ≤ (A.set! (bits + 1) (A.getD (bits + 1) 0 + 2)).getD maxBits 0 := by
    by_cases halias : bits + 1 = maxBits
    · rw [halias, getD0_set!_self A maxBits _ (by rw [hAsz]; omega)]; omega
    · rw [getD0_set!_ne A (bits + 1) maxBits _ (Ne.symm halias), ← hA,
        getD0_set!_ne bl bits maxBits _ (by omega)]; exact hposM
  generalize hB : A.set! (bits + 1) (A.getD (bits + 1) 0 + 2) = B at e2 hposM2 ⊢
  have hBsz : B.size = bl.size := by rw [← hB, Array.size_set!, hAsz]
  -- decrement at `maxBits` on `B`
  have e3 := blKraft_set_dec B maxBits maxBits (by omega) (Nat.le_refl _) (by rw [hBsz]; omega) hposM2
  rw [Nat.sub_self, Nat.pow_zero] at e3
  have hpow : 2 ^ (maxBits - bits) = 2 * 2 ^ (maxBits - (bits + 1)) := by
    rw [show maxBits - bits = (maxBits - (bits + 1)) + 1 from by omega, Nat.pow_succ, Nat.mul_comm]
  omega

/-! ## `repairBl` completeness: loop core (#2536)

The histogram-level completeness theorem: starting from a capped, feasible,
over-subscribed `bl_count`, `repairBl` lands exactly on a complete (Kraft-exact)
code within `maxBits`. The proof is a loop induction on the `excess`, using
`repairStep_kraft` for conservation and re-establishing two invariants at each
step: per-prefix Kraft *feasibility* (`blKraftFrom bl b 1 ≤ 2^b` for `b < maxBits`)
and *leaf-count* (`blCountSum bl maxBits ≤ 2^maxBits`). The supporting lemmas
below mirror the `blKraftFrom` infrastructure for `blCountSum`, characterize
`findBelow`, and give the prefix-Kraft set/scale identities the invariants need. -/

/-- `findBelow` returns 0 only when every level in `[1, start]` is empty. -/
theorem findBelow_zero (bl : Array Nat) (start : Nat) (h : findBelow bl start = 0) :
    ∀ k, 1 ≤ k → k ≤ start → bl.getD k 0 = 0 := by
  induction start with
  | zero => intro k hk1 hk0; omega
  | succ s ih =>
    rw [findBelow, ite_eq_right (by omega)] at h
    split at h
    · omega
    · rename_i hnpos
      rw [Nat.add_sub_cancel] at h
      intro k hk1 hk
      rcases (by omega : k = s + 1 ∨ k ≤ s) with heq | hle
      · subst heq; omega
      · exact ih h k hk1 hle

/-- When `findBelow` is non-zero it points at an occupied level in `[1, start]`. -/
theorem findBelow_pos (bl : Array Nat) (start : Nat) (h : findBelow bl start ≠ 0) :
    1 ≤ findBelow bl start ∧ findBelow bl start ≤ start ∧ 1 ≤ bl.getD (findBelow bl start) 0 := by
  induction start with
  | zero => exact absurd (by rw [findBelow]; exact ite_eq_left rfl) h
  | succ s ih =>
    rw [findBelow, ite_eq_right (by omega)]
    rw [findBelow, ite_eq_right (by omega)] at h
    split at h
    · rename_i hpos
      rw [ite_eq_left hpos]
      exact ⟨by omega, Nat.le_refl _, hpos⟩
    · rename_i hnpos
      rw [ite_eq_right hnpos, Nat.add_sub_cancel]
      rw [Nat.add_sub_cancel] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨h1, Nat.le_succ_of_le h2, h3⟩

/-- Setting a position strictly above the normalization level `maxBits` does not
    change `blKraftFrom` (every summed cell is at a level `≤ maxBits < l`). -/
theorem blKraftFrom_set_above (bl : Array Nat) (maxBits l v b : Nat) (h : maxBits < l) :
    blKraftFrom (bl.set! l v) maxBits b = blKraftFrom bl maxBits b := by
  if hb : b > maxBits then
    rw [blKraftFrom_gt _ _ _ hb, blKraftFrom_gt _ _ _ hb]
  else
    rw [blKraftFrom_unfold _ maxBits b (by omega), blKraftFrom_unfold bl maxBits b (by omega),
      getD0_set!_ne bl l b v (by omega), blKraftFrom_set_above bl maxBits l v (b + 1) h]
termination_by maxBits + 1 - b
decreasing_by omega

/-- If every level in `[b, maxBits)` is empty, the prefix Kraft sum from `b`
    collapses to just the top term `bl.getD maxBits 0`. -/
theorem blKraftFrom_prefix_zero (bl : Array Nat) (maxBits b : Nat) (hb : b ≤ maxBits)
    (hz : ∀ k, b ≤ k → k < maxBits → bl.getD k 0 = 0) :
    blKraftFrom bl maxBits b = bl.getD maxBits 0 := by
  rw [blKraftFrom_unfold bl maxBits b hb]
  rcases (by omega : b = maxBits ∨ b < maxBits) with heq | hlt
  · rw [blKraftFrom_gt bl maxBits (b + 1) (by omega), heq, Nat.sub_self, Nat.pow_zero]
    omega
  · rw [hz b (Nat.le_refl b) hlt, Nat.zero_mul, Nat.zero_add]
    exact blKraftFrom_prefix_zero bl maxBits (b + 1) (by omega) (fun k hk hkM => hz k (by omega) hkM)
termination_by maxBits + 1 - b
decreasing_by omega

/-- Peel-top scaling: the prefix Kraft sum at normalization `m` is twice the one at
    `m−1` plus the (now unit-weight) top term `bl.getD m 0`. Uses `2·2^((m−1)−l) =
    2^(m−l)` for the levels below `m`. -/
theorem blKraftFrom_scale (bl : Array Nat) (m b : Nat) (hm : 1 ≤ m) :
    blKraftFrom bl m b = 2 * blKraftFrom bl (m - 1) b + (if b ≤ m then bl.getD m 0 else 0) := by
  if hb : b > m then
    rw [blKraftFrom_gt bl m b hb, blKraftFrom_gt bl (m - 1) b (by omega), ite_eq_right (by omega)]
  else
    have hbm : b ≤ m := by omega
    rw [blKraftFrom_unfold bl m b hbm, ite_eq_left hbm]
    have ih := blKraftFrom_scale bl m (b + 1) hm
    rcases (by omega : b = m ∨ b < m) with heq | hlt
    · subst heq
      rw [blKraftFrom_gt bl b (b + 1) (by omega), blKraftFrom_gt bl (b - 1) b (by omega),
        Nat.sub_self, Nat.pow_zero]
      omega
    · rw [ite_eq_left (show b + 1 ≤ m by omega)] at ih
      rw [blKraftFrom_unfold bl (m - 1) b (by omega)]
      have hpow : 2 ^ (m - b) = 2 * 2 ^ ((m - 1) - b) := by
        rw [show m - b = ((m - 1) - b) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [ih, hpow, Nat.mul_add, Nat.mul_left_comm]
      omega
termination_by m + 1 - b
decreasing_by omega

/-! ### `blCountSum` infrastructure (leaf-count invariant)

`blCountFrom` is to `blCountSum` what `blKraftFrom` is to `blKraft`: a recursive
prefix sum (here unit weights) that `set!`/induction proofs can reason about. -/

/-- Recursive prefix leaf-count: `Σ_{i=b}^{maxBits} bl.getD i 0`. -/
def blCountFrom (bl : Array Nat) (maxBits b : Nat) : Nat :=
  if b > maxBits then 0
  else bl.getD b 0 + blCountFrom bl maxBits (b + 1)
termination_by maxBits + 1 - b
decreasing_by omega

theorem blCountFrom_unfold (bl : Array Nat) (maxBits b : Nat) (hb : b ≤ maxBits) :
    blCountFrom bl maxBits b = bl.getD b 0 + blCountFrom bl maxBits (b + 1) := by
  rw [blCountFrom]; exact ite_eq_right (by omega)

theorem blCountFrom_gt (bl : Array Nat) (maxBits b : Nat) (hb : b > maxBits) :
    blCountFrom bl maxBits b = 0 := by
  rw [blCountFrom]; exact ite_eq_left hb

private theorem blCountFrom_eq_aux (bl : Array Nat) (maxBits : Nat) :
    ∀ j, j ≤ maxBits →
      (List.range j).foldl (fun acc i => acc + bl.getD (i + 1) 0) 0
        + blCountFrom bl maxBits (j + 1) = blCountFrom bl maxBits 1 := by
  intro j
  induction j with
  | zero => intro _; simp only [List.range_zero, List.foldl_nil, Nat.zero_add]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.add_assoc, ← blCountFrom_unfold bl maxBits (k + 1) (by omega)]
    exact ih (by omega)

/-- `blCountSum` equals the recursive `blCountFrom` started at level 1. -/
theorem blCount_eq_from (bl : Array Nat) (maxBits : Nat) :
    blCountSum bl maxBits = blCountFrom bl maxBits 1 := by
  have h := blCountFrom_eq_aux bl maxBits maxBits (Nat.le_refl _)
  rw [blCountFrom_gt bl maxBits (maxBits + 1) (by omega), Nat.add_zero] at h
  rw [blCountSum]; exact h

/-- A single `set!` at level `l` shifts `blCountFrom` additively (only at `b ≤ l`). -/
theorem blCountFrom_set (bl : Array Nat) (maxBits l v b : Nat)
    (hl : l < bl.size) (hlM : l ≤ maxBits) :
    blCountFrom (bl.set! l v) maxBits b + (if b ≤ l then bl.getD l 0 else 0)
      = blCountFrom bl maxBits b + (if b ≤ l then v else 0) := by
  if hb : b > maxBits then
    rw [blCountFrom_gt _ _ _ hb, blCountFrom_gt _ _ _ hb, ite_eq_right (by omega), ite_eq_right (by omega)]
  else
    have hbM : b ≤ maxBits := by omega
    rw [blCountFrom_unfold (bl.set! l v) maxBits b hbM, blCountFrom_unfold bl maxBits b hbM]
    have ih := blCountFrom_set bl maxBits l v (b + 1) hl hlM
    if hbl : b = l then
      subst hbl
      rw [ite_eq_right (show ¬ b + 1 ≤ b from by omega), ite_eq_right (show ¬ b + 1 ≤ b from by omega)] at ih
      rw [getD0_set!_self bl b v hl, ite_eq_left (Nat.le_refl b), ite_eq_left (Nat.le_refl b)]
      omega
    else
      rw [getD0_set!_ne bl l b v hbl]
      by_cases hlt : b ≤ l
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        rw [ite_eq_left (show b + 1 ≤ l from by omega), ite_eq_left (show b + 1 ≤ l from by omega)] at ih
        omega
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        rw [ite_eq_right (show ¬ b + 1 ≤ l from by omega), ite_eq_right (show ¬ b + 1 ≤ l from by omega)] at ih
        omega
termination_by maxBits + 1 - b
decreasing_by omega

/-- Decrementing an occupied level lowers `blCountSum` by 1. -/
theorem blCount_set_dec (bl : Array Nat) (maxBits l : Nat)
    (hl1 : 1 ≤ l) (hlM : l ≤ maxBits) (hsz : l < bl.size) (hpos : 1 ≤ bl.getD l 0) :
    blCountSum (bl.set! l (bl.getD l 0 - 1)) maxBits + 1 = blCountSum bl maxBits := by
  rw [blCount_eq_from, blCount_eq_from]
  have hset := blCountFrom_set bl maxBits l (bl.getD l 0 - 1) 1 hsz hlM
  rw [ite_eq_left hl1, ite_eq_left hl1] at hset
  omega

/-- Adding two leaves at level `l` raises `blCountSum` by 2. -/
theorem blCount_set_inc2 (bl : Array Nat) (maxBits l : Nat)
    (hl1 : 1 ≤ l) (hlM : l ≤ maxBits) (hsz : l < bl.size) :
    blCountSum (bl.set! l (bl.getD l 0 + 2)) maxBits = blCountSum bl maxBits + 2 := by
  rw [blCount_eq_from, blCount_eq_from]
  have hset := blCountFrom_set bl maxBits l (bl.getD l 0 + 2) 1 hsz hlM
  rw [ite_eq_left hl1, ite_eq_left hl1] at hset
  omega

/-- Any single level's count is bounded by the total leaf count. -/
theorem blCountFrom_ge_term (bl : Array Nat) (maxBits l b : Nat) (hbl : b ≤ l) (hlM : l ≤ maxBits) :
    bl.getD l 0 ≤ blCountFrom bl maxBits b := by
  rw [blCountFrom_unfold bl maxBits b (by omega)]
  rcases (by omega : b = l ∨ b < l) with heq | hlt
  · subst heq; exact Nat.le_add_right _ _
  · have ih := blCountFrom_ge_term bl maxBits l (b + 1) hlt hlM
    omega
termination_by maxBits + 1 - b
decreasing_by omega

/-- **Leaf-count preservation.** One well-defined `repairStep` leaves `blCountSum`
    unchanged (net `−1 + 2 − 1 = 0`). -/
theorem repairStep_count (bl : Array Nat) (bits maxBits : Nat)
    (hb1 : 1 ≤ bits) (hbM : bits + 1 ≤ maxBits) (hsize : maxBits < bl.size)
    (hposb : 1 ≤ bl.getD bits 0) (hposM : 1 ≤ bl.getD maxBits 0) :
    blCountSum (repairStep bl bits maxBits) maxBits = blCountSum bl maxBits := by
  simp only [repairStep]
  have e1 := blCount_set_dec bl maxBits bits hb1 (by omega) (by omega) hposb
  generalize hA : bl.set! bits (bl.getD bits 0 - 1) = A at e1 ⊢
  have hAsz : A.size = bl.size := by rw [← hA, Array.size_set!]
  have e2 := blCount_set_inc2 A maxBits (bits + 1) (by omega) hbM (by rw [hAsz]; omega)
  have hposM2 : 1 ≤ (A.set! (bits + 1) (A.getD (bits + 1) 0 + 2)).getD maxBits 0 := by
    by_cases halias : bits + 1 = maxBits
    · rw [halias, getD0_set!_self A maxBits _ (by rw [hAsz]; omega)]; omega
    · rw [getD0_set!_ne A (bits + 1) maxBits _ (Ne.symm halias), ← hA,
        getD0_set!_ne bl bits maxBits _ (by omega)]; exact hposM
  generalize hB : A.set! (bits + 1) (A.getD (bits + 1) 0 + 2) = B at e2 hposM2 ⊢
  have hBsz : B.size = bl.size := by rw [← hB, Array.size_set!, hAsz]
  have e3 := blCount_set_dec B maxBits maxBits (by omega) (Nat.le_refl _) (by rw [hBsz]; omega) hposM2
  omega

/-- **Feasibility preservation.** A well-defined `repairStep` never increases any
    prefix Kraft sum `blKraftFrom · b 1` for `b < maxBits`: below `bits` nothing
    moves; at `b = bits` the `−1` removes `2^(b−bits)`; for `bits+1 ≤ b < maxBits`
    the `+2` at `bits+1` exactly replaces the `−1` at `bits`; and the `−1` at
    `maxBits` lies above the prefix entirely. -/
theorem repairStep_feas (bl : Array Nat) (bits maxBits b : Nat)
    (hb1 : 1 ≤ bits) (hsize : maxBits < bl.size)
    (hposb : 1 ≤ bl.getD bits 0) (hbmax : b < maxBits) :
    blKraftFrom (repairStep bl bits maxBits) b 1 ≤ blKraftFrom bl b 1 := by
  simp only [repairStep]
  generalize hA : bl.set! bits (bl.getD bits 0 - 1) = A
  generalize hB : A.set! (bits + 1) (A.getD (bits + 1) 0 + 2) = B
  have hAsz : A.size = bl.size := by rw [← hA, Array.size_set!]
  have hBsz : B.size = bl.size := by rw [← hB, Array.size_set!, hAsz]
  -- the `−1` at `maxBits` is above the prefix level `b`
  rw [blKraftFrom_set_above B b maxBits (B.getD maxBits 0 - 1) 1 hbmax]
  by_cases hcase1 : bits ≤ b
  · -- the `−1` at `bits` lowers the prefix by `2^(b−bits)` (normalization level `b`)
    have eA := blKraft_set_dec bl b bits hb1 hcase1 (by omega) hposb
    rw [hA] at eA
    simp only [blKraft_eq_from] at eA
    by_cases hcase2 : bits + 1 ≤ b
    · -- the `+2` at `bits+1` raises it back by `2·2^(b−bits−1) = 2^(b−bits)`
      have eB := blKraft_set_inc2 A b (bits + 1) (by omega) hcase2 (by rw [hAsz]; omega)
      rw [hB] at eB
      simp only [blKraft_eq_from] at eB
      have hvw : 2 * 2 ^ (b - (bits + 1)) = 2 ^ (b - bits) := by
        rw [show b - bits = (b - (bits + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [eB, hvw]
      exact Nat.le_of_eq eA
    · -- `b = bits`: the `+2` at `bits+1` is above the prefix
      rw [← hB, blKraftFrom_set_above A b (bits + 1) (A.getD (bits + 1) 0 + 2) 1 (by omega)]
      exact Nat.le.intro eA
  · apply Nat.le_of_eq
    rw [← hB, blKraftFrom_set_above A b (bits + 1) (A.getD (bits + 1) 0 + 2) 1 (by omega),
      ← hA, blKraftFrom_set_above bl b bits (bl.getD bits 0 - 1) 1 (by omega)]

/-- **Loop core.** While `blKraft` exceeds `2^maxBits` by `excess`, `repairBl`
    drives it down to exactly `2^maxBits`. Induction on `excess`: each iteration
    is well-defined (a leaf below `maxBits` exists — else feasibility at `maxBits−1`
    and the leaf-count bound force `blKraft ≤ 2^maxBits`), and `repairStep`
    conserves `blKraft − 1` while re-establishing both invariants. -/
theorem repairBl_loop (maxBits : Nat) (hmb : 1 ≤ maxBits) :
    ∀ (excess : Nat) (bl : Array Nat),
      maxBits < bl.size →
      (∀ b, b < maxBits → blKraftFrom bl b 1 ≤ 2 ^ b) →
      blCountSum bl maxBits ≤ 2 ^ maxBits →
      blKraft bl maxBits = 2 ^ maxBits + excess →
      blKraft (repairBl bl excess maxBits) maxBits = 2 ^ maxBits := by
  intro excess
  induction excess with
  | zero =>
    intro bl _ _ _ hconserv
    simp only [repairBl]
    omega
  | succ e ih =>
    intro bl hsize hfeas hleaf hconserv
    -- Step 2a: while over-subscribed, the top level `maxBits` holds a leaf.
    have hpos_top : 1 ≤ bl.getD maxBits 0 := by
      have hscale := blKraftFrom_scale bl maxBits 1 hmb
      rw [ite_eq_left hmb] at hscale
      rw [blKraft_eq_from] at hconserv
      have hfeasm := hfeas (maxBits - 1) (by omega)
      have hpoweq : 2 * 2 ^ (maxBits - 1) = 2 ^ maxBits := by
        obtain ⟨k, rfl⟩ : ∃ k, maxBits = k + 1 := ⟨maxBits - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
      omega
    -- Step 2b: a leaf below `maxBits` exists, so `findBelow` is well-defined.
    have hbne : findBelow bl (maxBits - 1) ≠ 0 := by
      intro hzero
      have hallzero := findBelow_zero bl (maxBits - 1) hzero
      have hpz : blKraft bl maxBits = bl.getD maxBits 0 := by
        rw [blKraft_eq_from]
        exact blKraftFrom_prefix_zero bl maxBits 1 (by omega)
          (fun k hk1 hkM => hallzero k hk1 (by omega))
      have hge : bl.getD maxBits 0 ≤ blCountSum bl maxBits := by
        rw [blCount_eq_from]
        exact blCountFrom_ge_term bl maxBits maxBits 1 (by omega) (Nat.le_refl _)
      omega
    obtain ⟨hb1, hble, hposb⟩ := findBelow_pos bl (maxBits - 1) hbne
    rw [repairBl]
    dsimp only
    split
    · rename_i hh
      simp only [beq_iff_eq] at hh
      exact absurd hh hbne
    · apply ih (repairStep bl (findBelow bl (maxBits - 1)) maxBits)
      · simp only [repairStep, Array.size_set!]; exact hsize
      · exact fun b hb => Nat.le_trans
          (repairStep_feas bl (findBelow bl (maxBits - 1)) maxBits b hb1 hsize hposb hb)
          (hfeas b hb)
      · rw [repairStep_count bl (findBelow bl (maxBits - 1)) maxBits hb1 (by omega) hsize hposb
          hpos_top]
        exact hleaf
      · have hk := repairStep_kraft bl (findBelow bl (maxBits - 1)) maxBits hb1 (by omega) hsize
          hposb hpos_top
        omega

/-- **`repairBl` completeness (histogram core of #2536).** From a capped,
    per-prefix feasible, over-subscribed `bl_count` whose leaf count fits in
    `2^maxBits`, `repairBl` (run for exactly the excess) yields a complete
    (Kraft-exact) length-limited code: `blKraft = 2^maxBits`. This rules out the
    zlib-rejected-incomplete-code bug class (D-20) at the histogram level. -/
theorem repairBl_complete (bl : Array Nat) (maxBits : Nat) (hmb : 1 ≤ maxBits)
    (hsize : maxBits < bl.size)
    (hfeas : ∀ b, b < maxBits → blKraftFrom bl b 1 ≤ 2 ^ b)
    (hleaf : blCountSum bl maxBits ≤ 2 ^ maxBits)
    (hge : 2 ^ maxBits ≤ blKraft bl maxBits) :
    blKraft (repairBl bl (blKraft bl maxBits - 2 ^ maxBits) maxBits) maxBits = 2 ^ maxBits :=
  repairBl_loop maxBits hmb (blKraft bl maxBits - 2 ^ maxBits) bl hsize hfeas hleaf (by omega)

/-- **Leaf-count preservation through the repair loop.** Under the same invariants that
    make `repairBl_loop` go (per-prefix feasibility, leaf-count fit, over-subscription),
    every iteration is a well-defined `repairStep`, which preserves `blCountSum`; so the
    whole loop leaves the total leaf count unchanged. This pins the number of codewords
    `repairBl` emits to the number it started with — needed to show the `expandBl` of the
    repaired histogram has exactly as many lengths as there are symbols. -/
theorem repairBl_count_loop (maxBits : Nat) (hmb : 1 ≤ maxBits) :
    ∀ (excess : Nat) (bl : Array Nat),
      maxBits < bl.size →
      (∀ b, b < maxBits → blKraftFrom bl b 1 ≤ 2 ^ b) →
      blCountSum bl maxBits ≤ 2 ^ maxBits →
      blKraft bl maxBits = 2 ^ maxBits + excess →
      blCountSum (repairBl bl excess maxBits) maxBits = blCountSum bl maxBits := by
  intro excess
  induction excess with
  | zero =>
    intro bl _ _ _ _
    simp only [repairBl]
  | succ e ih =>
    intro bl hsize hfeas hleaf hconserv
    have hpos_top : 1 ≤ bl.getD maxBits 0 := by
      have hscale := blKraftFrom_scale bl maxBits 1 hmb
      rw [ite_eq_left hmb] at hscale
      rw [blKraft_eq_from] at hconserv
      have hfeasm := hfeas (maxBits - 1) (by omega)
      have hpoweq : 2 * 2 ^ (maxBits - 1) = 2 ^ maxBits := by
        obtain ⟨k, rfl⟩ : ∃ k, maxBits = k + 1 := ⟨maxBits - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
      omega
    have hbne : findBelow bl (maxBits - 1) ≠ 0 := by
      intro hzero
      have hallzero := findBelow_zero bl (maxBits - 1) hzero
      have hpz : blKraft bl maxBits = bl.getD maxBits 0 := by
        rw [blKraft_eq_from]
        exact blKraftFrom_prefix_zero bl maxBits 1 (by omega)
          (fun k hk1 hkM => hallzero k hk1 (by omega))
      have hge : bl.getD maxBits 0 ≤ blCountSum bl maxBits := by
        rw [blCount_eq_from]
        exact blCountFrom_ge_term bl maxBits maxBits 1 (by omega) (Nat.le_refl _)
      omega
    obtain ⟨hb1, hble, hposb⟩ := findBelow_pos bl (maxBits - 1) hbne
    rw [repairBl]
    dsimp only
    split
    · rename_i hh
      simp only [beq_iff_eq] at hh
      exact absurd hh hbne
    · have hstep := repairStep_count bl (findBelow bl (maxBits - 1)) maxBits hb1 (by omega) hsize
        hposb hpos_top
      rw [ih (repairStep bl (findBelow bl (maxBits - 1)) maxBits)
          (by simp only [repairStep, Array.size_set!]; exact hsize)
          (fun b hb => Nat.le_trans
            (repairStep_feas bl (findBelow bl (maxBits - 1)) maxBits b hb1 hsize hposb hb)
            (hfeas b hb))
          (by rw [hstep]; exact hleaf)
          (by have hk := repairStep_kraft bl (findBelow bl (maxBits - 1)) maxBits hb1 (by omega)
                hsize hposb hpos_top; omega)]
      exact hstep

/-- **`repairBl` preserves the leaf count.** Running the repair for exactly the excess
    leaves `blCountSum` unchanged. Wrapper over `repairBl_count_loop` mirroring the shape
    of `repairBl_complete`. -/
theorem repairBl_count (bl : Array Nat) (maxBits : Nat) (hmb : 1 ≤ maxBits)
    (hsize : maxBits < bl.size)
    (hfeas : ∀ b, b < maxBits → blKraftFrom bl b 1 ≤ 2 ^ b)
    (hleaf : blCountSum bl maxBits ≤ 2 ^ maxBits)
    (hge : 2 ^ maxBits ≤ blKraft bl maxBits) :
    blCountSum (repairBl bl (blKraft bl maxBits - 2 ^ maxBits) maxBits) maxBits
      = blCountSum bl maxBits :=
  repairBl_count_loop maxBits hmb (blKraft bl maxBits - 2 ^ maxBits) bl hsize hfeas hleaf (by omega)

/-- A `BuildTree` rooted at depth `d` has its Kraft sum (relative to any `D ≥ max depth`)
    equal to `2^(D - d)`. This is the fundamental property of binary trees:
    the leaves partition the code space exactly. -/
theorem BuildTree.kraft_eq (t : BuildTree) (d D : Nat)
    (hD : ∀ p ∈ t.depths d, p.2 ≤ D) :
    kraftSum (t.depths d |>.map Prod.snd) D = 2 ^ (D - d) := by
  match t with
  | .leaf _ _ =>
    simp only [depths, List.map_cons, List.map_nil, kraftSum, List.foldl_cons, List.foldl_nil,
      Nat.zero_add]
  | .node _ l r =>
    simp only [depths, List.map_append]
    rw [kraftSum_append]
    have hlD : ∀ p ∈ l.depths (d + 1), p.2 ≤ D := fun p hp =>
      hD p (List.mem_append_left _ hp)
    have hrD : ∀ p ∈ r.depths (d + 1), p.2 ≤ D := fun p hp =>
      hD p (List.mem_append_right _ hp)
    rw [l.kraft_eq (d + 1) D hlD, r.kraft_eq (d + 1) D hrD]
    have hne : l.depths (d + 1) ≠ [] := l.depths_ne_nil _
    have ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    have hpd : p.2 ≥ d + 1 := l.depths_ge (d + 1) p hp
    have hpD : p.2 ≤ D := hlD p hp
    rw [show D - d = (D - (d + 1)) + 1 from by omega, Nat.pow_succ]
    omega

/-! ## Capped histogram invariants (feasibility + leaf count from the source tree, #2565)

The three hypotheses `repairBl_complete` demands of its starting histogram —
per-prefix Kraft feasibility, leaf-count fit, and over-subscription — hold for the
*actual* histogram `cappedBlCount t.depths maxBits` of a Huffman tree `t`. The bridge
is to characterize each histogram quantity as a sum over the depth list, then bound
those list sums by induction on the binary tree (capping moves leaves *up*, which can
only lower a prefix sum and only raise the total). -/

/-- Size of the capped histogram is the accumulator's size (the fold only `set!`s). -/
theorem cappedBlCountAux_size (maxBits : Nat) (ds : List (Nat × Nat)) (bl : Array Nat) :
    (cappedBlCountAux maxBits ds bl).size = bl.size := by
  induction ds generalizing bl with
  | nil => rfl
  | cons p rest ih => rw [cappedBlCountAux]; rw [ih]; rw [Array.size_set!]

/-- The all-zero replicate reads `0` at every index (in- or out-of-bounds). -/
private theorem replicate_getD_zero (n i : Nat) : (Array.replicate n (0 : Nat)).getD i 0 = 0 := by
  rw [getD0_eq_getElem!]
  by_cases h : i < n
  · rw [getElem!_pos _ i (by rw [Array.size_replicate]; exact h), Array.getElem_replicate]
  · rw [getElem!_neg _ i (by rw [Array.size_replicate]; omega)]; rfl

/-- If every level in `[b, maxBits]` is empty, the prefix Kraft sum from `b` is `0`. -/
private theorem blKraftFrom_zero (bl : Array Nat) (M b : Nat)
    (h : ∀ i, b ≤ i → i ≤ M → bl.getD i 0 = 0) : blKraftFrom bl M b = 0 := by
  if hb : b > M then
    rw [blKraftFrom_gt _ _ _ hb]
  else
    rw [blKraftFrom_unfold bl M b (by omega), h b (Nat.le_refl _) (by omega), Nat.zero_mul,
      Nat.zero_add, blKraftFrom_zero bl M (b + 1) (fun i hi hiM => h i (by omega) hiM)]
termination_by M + 1 - b
decreasing_by omega

/-- If every level in `[b, maxBits]` is empty, the prefix leaf count from `b` is `0`. -/
private theorem blCountFrom_zero (bl : Array Nat) (M b : Nat)
    (h : ∀ i, b ≤ i → i ≤ M → bl.getD i 0 = 0) : blCountFrom bl M b = 0 := by
  if hb : b > M then
    rw [blCountFrom_gt _ _ _ hb]
  else
    rw [blCountFrom_unfold bl M b (by omega), h b (Nat.le_refl _) (by omega), Nat.zero_add,
      blCountFrom_zero bl M (b + 1) (fun i hi hiM => h i (by omega) hiM)]
termination_by M + 1 - b
decreasing_by omega

/-- `set!`ing strictly below the start level `b` leaves `blKraftFrom · b` unchanged. -/
private theorem blKraftFrom_set_below (bl : Array Nat) (M l v b : Nat) (h : l < b) :
    blKraftFrom (bl.set! l v) M b = blKraftFrom bl M b := by
  if hb : b > M then
    rw [blKraftFrom_gt _ _ _ hb, blKraftFrom_gt _ _ _ hb]
  else
    rw [blKraftFrom_unfold _ M b (by omega), blKraftFrom_unfold bl M b (by omega),
      getD0_set!_ne bl l b v (by omega), blKraftFrom_set_below bl M l v (b + 1) (by omega)]
termination_by M + 1 - b
decreasing_by omega

/-- Incrementing the leaf count at an occupied-or-empty level `l ∈ [1, ·]` raises the
    prefix Kraft sum from level 1 by `2^(M−l)` when `l ≤ M`, and not at all when `l > M`. -/
private theorem blKraftFrom_set_inc (bl : Array Nat) (M l : Nat)
    (hl1 : 1 ≤ l) (hsz : l < bl.size) :
    blKraftFrom (bl.set! l (bl.getD l 0 + 1)) M 1
      = blKraftFrom bl M 1 + (if l ≤ M then 2 ^ (M - l) else 0) := by
  by_cases hlM : l ≤ M
  · have hset := blKraftFrom_set bl M l (bl.getD l 0 + 1) 1 hsz hlM
    rw [ite_eq_left hl1, ite_eq_left hl1] at hset
    rw [ite_eq_left hlM]
    have : (bl.getD l 0 + 1) * 2 ^ (M - l) = bl.getD l 0 * 2 ^ (M - l) + 2 ^ (M - l) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [blKraftFrom_set_above bl M l (bl.getD l 0 + 1) 1 (by omega), ite_eq_right hlM, Nat.add_zero]

/-- Incrementing an in-range level's count by one raises `blCountSum` by one. -/
private theorem blCount_set_inc (bl : Array Nat) (maxBits l : Nat)
    (hl1 : 1 ≤ l) (hlM : l ≤ maxBits) (hsz : l < bl.size) :
    blCountSum (bl.set! l (bl.getD l 0 + 1)) maxBits = blCountSum bl maxBits + 1 := by
  rw [blCount_eq_from, blCount_eq_from]
  have hset := blCountFrom_set bl maxBits l (bl.getD l 0 + 1) 1 hsz hlM
  rw [ite_eq_left hl1, ite_eq_left hl1] at hset
  omega

/-- List-level Kraft sum of a depth list against normalization `M`, after capping each
    depth at `maxBits`: `Σ_p [min p.2 maxBits ≤ M] · 2^(M − min p.2 maxBits)`. This is what
    `blKraftFrom (cappedBlCount …) M 1` evaluates to (see `cappedBlCountAux_kraftFrom`). -/
def cappedKraftSum (maxBits M : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: rest =>
    (if min p.2 maxBits ≤ M then 2 ^ (M - min p.2 maxBits) else 0)
      + cappedKraftSum maxBits M rest

theorem cappedKraftSum_append (maxBits M : Nat) (xs ys : List (Nat × Nat)) :
    cappedKraftSum maxBits M (xs ++ ys)
      = cappedKraftSum maxBits M xs + cappedKraftSum maxBits M ys := by
  induction xs with
  | nil => rw [List.nil_append, cappedKraftSum, Nat.zero_add]
  | cons p rest ih => rw [List.cons_append, cappedKraftSum, cappedKraftSum, ih, Nat.add_assoc]

/-- A depth list all of whose capped depths sit strictly above `M` contributes nothing
    to the level-`M` prefix Kraft sum. -/
private theorem cappedKraftSum_zero_of_above (maxBits M : Nat) (ds : List (Nat × Nat))
    (h : ∀ p ∈ ds, M < min p.2 maxBits) : cappedKraftSum maxBits M ds = 0 := by
  induction ds with
  | nil => rfl
  | cons p rest ih =>
    rw [cappedKraftSum, ite_eq_right (by have := h p (List.mem_cons_self ..); omega),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- **Binary-tree prefix-Kraft feasibility.** For any level `b < maxBits`, the level-`b`
    prefix Kraft sum of a tree's (capped) depth list is at most `2^(b−d)`, where `d` is
    the root depth. Capping only moves leaves *up* past `maxBits`, and those leaves sit
    above any prefix `b < maxBits`, so they never contribute — the bound is the ordinary
    binary-tree prefix inequality. -/
theorem cappedKraftSum_tree_le (t : BuildTree) (maxBits b : Nat) (hbm : b < maxBits) :
    ∀ d, cappedKraftSum maxBits b (t.depths d) ≤ 2 ^ (b - d) := by
  induction t with
  | leaf w s =>
    intro d
    rw [BuildTree.depths, cappedKraftSum, cappedKraftSum]
    by_cases hc : min d maxBits ≤ b
    · rcases Nat.lt_or_ge d maxBits with hlt | hge
      · rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at hc ⊢
        rw [ite_eq_left hc, Nat.add_zero]; exact Nat.le_refl _
      · rw [Nat.min_eq_right hge] at hc; omega
    · rw [ite_eq_right hc, Nat.zero_add]; exact Nat.zero_le _
  | node w l r ihl ihr =>
    intro d
    rw [BuildTree.depths, cappedKraftSum_append]
    have hl := ihl (d + 1)
    have hr := ihr (d + 1)
    by_cases hd : d < b
    · have hpow : 2 ^ (b - (d + 1)) + 2 ^ (b - (d + 1)) = 2 ^ (b - d) := by
        rw [show b - d = (b - (d + 1)) + 1 by omega, Nat.pow_succ]; omega
      omega
    · have hz : ∀ s : BuildTree, cappedKraftSum maxBits b (s.depths (d + 1)) = 0 := fun s =>
        cappedKraftSum_zero_of_above maxBits b _ (fun p hp => by
          have hge := s.depths_ge (d + 1) p hp
          rcases Nat.le_total p.2 maxBits with hle | hle
          · rw [Nat.min_eq_left hle]; omega
          · rw [Nat.min_eq_right hle]; omega)
      rw [hz l, hz r]; exact Nat.zero_le _

/-- **Total capped Kraft mass is at least `2^maxBits`.** Capping moves leaves up, which
    can only *raise* the total Kraft sum, and a complete binary tree's uncapped mass is
    already `2^(maxBits−d)` at root depth `d`. At the root this gives `blKraft ≥ 2^maxBits`,
    i.e. the over-subscription `repairBl_complete` needs (`hge`). -/
theorem cappedKraftSum_tree_ge (t : BuildTree) (maxBits : Nat) :
    ∀ d, 2 ^ (maxBits - d) ≤ cappedKraftSum maxBits maxBits (t.depths d) := by
  induction t with
  | leaf w s =>
    intro d
    rw [BuildTree.depths, cappedKraftSum, cappedKraftSum, ite_eq_left (Nat.min_le_right d maxBits),
      Nat.add_zero]
    have := Nat.min_le_left d maxBits
    exact Nat.pow_le_pow_right (by omega) (by omega)
  | node w l r ihl ihr =>
    intro d
    rw [BuildTree.depths, cappedKraftSum_append]
    have hl := ihl (d + 1)
    have hr := ihr (d + 1)
    have hpow : 2 ^ (maxBits - d) ≤ 2 ^ (maxBits - (d + 1)) + 2 ^ (maxBits - (d + 1)) := by
      have h1 : 2 ^ (maxBits - d) ≤ 2 ^ ((maxBits - (d + 1)) + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.pow_succ] at h1; omega
    omega

/-- The capped histogram's level-`M` prefix Kraft sum equals the depth-list sum
    `cappedKraftSum` (started from the all-zero accumulator). Induction on the depth list
    via the per-step `+1` accounting (`blKraftFrom_set_inc`). Requires depths `≥ 1` so that
    every increment lands at a level `≥ 1` (a depth-0 leaf would sit in bucket 0, outside
    the Kraft sum). -/
theorem cappedBlCountAux_kraftFrom (maxBits M : Nat) (hmb : 1 ≤ maxBits) :
    ∀ (ds : List (Nat × Nat)) (bl : Array Nat),
      maxBits < bl.size → (∀ p ∈ ds, 1 ≤ p.2) →
      blKraftFrom (cappedBlCountAux maxBits ds bl) M 1
        = blKraftFrom bl M 1 + cappedKraftSum maxBits M ds := by
  intro ds
  induction ds with
  | nil => intro bl _ _; rw [cappedBlCountAux, cappedKraftSum, Nat.add_zero]
  | cons p rest ih =>
    intro bl hsz hpos
    simp only [cappedBlCountAux, cappedKraftSum]
    have hp1 : 1 ≤ p.2 := hpos p (List.mem_cons_self ..)
    have hdc1 : 1 ≤ min p.2 maxBits := Nat.le_min.mpr ⟨hp1, hmb⟩
    have hdcsz : min p.2 maxBits < bl.size := by have := Nat.min_le_right p.2 maxBits; omega
    rw [ih _ (by rw [Array.size_set!]; exact hsz) (fun q hq => hpos q (List.mem_cons_of_mem _ hq)),
      blKraftFrom_set_inc bl M (min p.2 maxBits) hdc1 hdcsz]
    omega

/-- The capped histogram's total leaf count equals the number of depths (each in-range
    increment raises `blCountSum` by one). -/
theorem cappedBlCountAux_count (maxBits : Nat) (hmb : 1 ≤ maxBits) :
    ∀ (ds : List (Nat × Nat)) (bl : Array Nat),
      maxBits < bl.size → (∀ p ∈ ds, 1 ≤ p.2) →
      blCountSum (cappedBlCountAux maxBits ds bl) maxBits
        = blCountSum bl maxBits + ds.length := by
  intro ds
  induction ds with
  | nil => intro bl _ _; rw [cappedBlCountAux, List.length_nil, Nat.add_zero]
  | cons p rest ih =>
    intro bl hsz hpos
    simp only [cappedBlCountAux]
    have hp1 : 1 ≤ p.2 := hpos p (List.mem_cons_self ..)
    have hdc1 : 1 ≤ min p.2 maxBits := Nat.le_min.mpr ⟨hp1, hmb⟩
    have hdcM : min p.2 maxBits ≤ maxBits := Nat.min_le_right p.2 maxBits
    have hdcsz : min p.2 maxBits < bl.size := by omega
    rw [ih _ (by rw [Array.size_set!]; exact hsz) (fun q hq => hpos q (List.mem_cons_of_mem _ hq)),
      blCount_set_inc bl maxBits (min p.2 maxBits) hdc1 hdcM hdcsz, List.length_cons]
    omega

/-- **Feasibility invariant (`hfeas`).** Every level-`b` prefix (`b < maxBits`) of the
    capped histogram of a Huffman tree satisfies the Kraft inequality `≤ 2^b`. -/
theorem cappedBlCount_feas (t : BuildTree) (maxBits : Nat) (hmb : 1 ≤ maxBits)
    (hpos : ∀ p ∈ t.depths 0, 1 ≤ p.2) :
    ∀ b, b < maxBits → blKraftFrom (cappedBlCount (t.depths 0) maxBits) b 1 ≤ 2 ^ b := by
  intro b hb
  rw [cappedBlCount, cappedBlCountAux_kraftFrom maxBits b hmb (t.depths 0)
      (Array.replicate (maxBits + 2) 0) (by rw [Array.size_replicate]; omega) hpos,
    blKraftFrom_zero _ b 1 (fun i _ _ => replicate_getD_zero _ i), Nat.zero_add]
  have := cappedKraftSum_tree_le t maxBits b hb 0
  rwa [Nat.sub_zero] at this

/-- **Leaf-count invariant (`hleaf`).** The capped histogram's leaf count is the symbol
    count `(t.depths 0).length`, which fits in `2^maxBits` for the DEFLATE alphabet. -/
theorem cappedBlCount_leaf (t : BuildTree) (maxBits : Nat) (hmb : 1 ≤ maxBits)
    (hpos : ∀ p ∈ t.depths 0, 1 ≤ p.2) (hn : (t.depths 0).length ≤ 2 ^ maxBits) :
    blCountSum (cappedBlCount (t.depths 0) maxBits) maxBits ≤ 2 ^ maxBits := by
  rw [cappedBlCount, cappedBlCountAux_count maxBits hmb (t.depths 0)
      (Array.replicate (maxBits + 2) 0) (by rw [Array.size_replicate]; omega) hpos]
  have hz : blCountSum (Array.replicate (maxBits + 2) 0) maxBits = 0 := by
    rw [blCount_eq_from, blCountFrom_zero _ maxBits 1 (fun i _ _ => replicate_getD_zero _ i)]
  rw [hz, Nat.zero_add]; exact hn

/-- **Over-subscription invariant (`hge`).** The capped histogram's total Kraft mass is at
    least `2^maxBits` — capping a Huffman tree never under-subscribes the code space. -/
theorem cappedBlCount_ge (t : BuildTree) (maxBits : Nat) (hmb : 1 ≤ maxBits)
    (hpos : ∀ p ∈ t.depths 0, 1 ≤ p.2) :
    2 ^ maxBits ≤ blKraft (cappedBlCount (t.depths 0) maxBits) maxBits := by
  rw [blKraft_eq_from, cappedBlCount, cappedBlCountAux_kraftFrom maxBits maxBits hmb (t.depths 0)
      (Array.replicate (maxBits + 2) 0) (by rw [Array.size_replicate]; omega) hpos,
    blKraftFrom_zero _ maxBits 1 (fun i _ _ => replicate_getD_zero _ i), Nat.zero_add]
  have := cappedKraftSum_tree_ge t maxBits 0
  rwa [Nat.sub_zero] at this

/-- **Capped histogram is repaired to a complete code (#2565 → #2536).** Discharging all
    three `repairBl_complete` hypotheses for the *actual* histogram of a Huffman tree `t`
    (depths `≥ 1`, fitting the alphabet): running `repairBl` for exactly the excess yields a
    Kraft-exact length-limited code within `maxBits`. -/
theorem cappedBlCount_repairBl_complete (t : BuildTree) (maxBits : Nat) (hmb : 1 ≤ maxBits)
    (hpos : ∀ p ∈ t.depths 0, 1 ≤ p.2) (hn : (t.depths 0).length ≤ 2 ^ maxBits) :
    blKraft (repairBl (cappedBlCount (t.depths 0) maxBits)
        (blKraft (cappedBlCount (t.depths 0) maxBits) maxBits - 2 ^ maxBits) maxBits) maxBits
      = 2 ^ maxBits :=
  repairBl_complete _ maxBits hmb
    (by rw [cappedBlCount, cappedBlCountAux_size, Array.size_replicate]; omega)
    (cappedBlCount_feas t maxBits hmb hpos)
    (cappedBlCount_leaf t maxBits hmb hpos hn)
    (cappedBlCount_ge t maxBits hmb hpos)

/-! ## Kraft fixup properties -/

/-- `fixKraftList` preserves list length. -/
theorem fixKraftList_length (lengths : List Nat) (maxBits : Nat) :
    (fixKraftList lengths maxBits).length = lengths.length := by
  simp only [fixKraftList]
  split
  · rfl
  · exact List.length_map ..

/-- When all entries of a list equal `D`, `kraftSum l D = l.length`. -/
private theorem kraftSum_self (l : List Nat) (D : Nat) (h : ∀ x ∈ l, x = D) :
    kraftSum l D = l.length := by
  induction l with
  | nil => simp only [kraftSum, List.foldl_nil, List.length_nil]
  | cons x xs ih =>
    simp only [kraftSum, List.foldl_cons]
    rw [kraftSum_init]
    have hx : x = D := h x (List.mem_cons_self ..)
    subst hx
    simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_add, List.length_cons]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    omega

/-- All non-zero entries produced by the fallback map are `maxBits`. -/
private theorem filter_map_eq_maxBits (l : List Nat) (maxBits : Nat) :
    ∀ x ∈ (l.map fun a => if a == 0 then 0 else maxBits).filter (· != 0),
    x = maxBits := by
  intro x hx
  simp only [List.mem_filter, List.mem_map] at hx
  obtain ⟨⟨a, _, rfl⟩, hne⟩ := hx
  split <;> rename_i ha
  · simp only [beq_iff_eq] at ha; subst ha
    simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true] at hne
  · rfl

/-- `fixKraftList` satisfies the Kraft inequality when the list length
    is at most `2^maxBits`. -/
theorem fixKraftList_kraft (lengths : List Nat) (maxBits : Nat)
    (hlen : lengths.length ≤ 2 ^ maxBits) :
    kraftSum ((fixKraftList lengths maxBits).filter (· != 0)) maxBits ≤ 2 ^ maxBits := by
  simp only [fixKraftList]
  split
  · assumption
  · rw [kraftSum_self _ _ (filter_map_eq_maxBits lengths maxBits)]
    have h1 := List.length_filter_le (fun (x : Nat) => x != 0)
      (lengths.map fun a => if a == 0 then 0 else maxBits)
    simp only [List.length_map] at h1
    omega

/-- All values in `fixKraftList` are bounded by `maxBits`. -/
theorem fixKraftList_bounded (lengths : List Nat) (maxBits : Nat)
    (h : ∀ l ∈ lengths, l ≤ maxBits) :
    ∀ l ∈ fixKraftList lengths maxBits, l ≤ maxBits := by
  simp only [fixKraftList]
  split
  · exact h
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨a, _, rfl⟩ := hl
    split <;> omega

/-! ## `limitedPairs` structural properties

Only two facts about `limitedPairs` reach the proofs, and both are independent of
the (heuristic) `bl_count` repair: every produced length lies in `[1, maxBits]`,
and every symbol of the (frequency-sorted) input receives a pair. They follow
from the `zip`-with-padded-`expandBl` shape. -/

/-- Every length `expandBl` produces is in `[1, maxBits]`. -/
theorem expandBl_mem_range (bl : Array Nat) (maxBits : Nat) :
    ∀ l ∈ expandBl bl maxBits, 1 ≤ l ∧ l ≤ maxBits := by
  intro l hl
  simp only [expandBl, List.mem_flatMap] at hl
  obtain ⟨i, hi, hl'⟩ := hl
  rw [List.mem_replicate] at hl'
  rw [List.mem_range] at hi
  omega

/-- Every length in a `limitedPairs` pair is in `[1, maxBits]`. -/
theorem limitedPairs_mem_range (nz : List (Nat × Nat)) (maxBits : Nat) (hmb : maxBits ≥ 1) :
    ∀ p ∈ limitedPairs nz maxBits, 1 ≤ p.2 ∧ p.2 ≤ maxBits := by
  intro p hp
  simp only [limitedPairs] at hp
  obtain ⟨_, h2⟩ := List.of_mem_zip hp
  rw [List.mem_append] at h2
  cases h2 with
  | inl h => exact expandBl_mem_range _ _ p.2 h
  | inr h => rw [List.mem_replicate] at h; omega

/-- The first components of `limitedPairs` are exactly the frequency-sorted
    symbols (the padding makes the right list long enough to cover them all). -/
theorem limitedPairs_map_fst (nz : List (Nat × Nat)) (maxBits : Nat) :
    (limitedPairs nz maxBits).map Prod.fst
      = (nz.mergeSort (fun a b => b.2 ≤ a.2)).map (·.1) := by
  simp only [limitedPairs]
  apply List.map_fst_zip
  rw [List.length_append, List.length_replicate]
  omega

/-- Every symbol with a nonzero frequency receives a pair in `limitedPairs`. -/
theorem limitedPairs_covers (nz : List (Nat × Nat)) (maxBits s : Nat)
    (hs : s ∈ nz.map (·.1)) : ∃ p ∈ limitedPairs nz maxBits, p.1 = s := by
  have hs' : s ∈ (limitedPairs nz maxBits).map Prod.fst := by
    rw [limitedPairs_map_fst]
    exact ((List.mergeSort_perm nz _).map (·.1)).mem_iff.mpr hs
  rw [List.mem_map] at hs'
  obtain ⟨p, hp, hps⟩ := hs'
  exact ⟨p, hp, hps⟩

/-! ## computeCodeLengths properties -/

/-- All computed code lengths are ≤ maxBits: single-symbol codes use length 1,
    and multi-symbol lengths come from `limitedPairs` (all in `[1, maxBits]`),
    then pass through `fixKraftList` (which preserves the ≤ `maxBits` bound). -/

theorem computeCodeLengths_bounded (freqs : List (Nat × Nat)) (n maxBits : Nat)
    (hmb : maxBits > 0) :
    ∀ l ∈ computeCodeLengths freqs n maxBits, l ≤ maxBits := by
  simp only [computeCodeLengths]
  split
  · intro l hl; have := List.eq_of_mem_replicate hl; omega
  · split
    · apply assignLengths_bounded
      intro p hp
      cases hp with
      | head => omega
      | tail _ h => contradiction
    · apply fixKraftList_bounded
      apply assignLengths_bounded
      intro p hp
      exact (limitedPairs_mem_range _ maxBits hmb p hp).2

/-- The computed code lengths satisfy `ValidLengths`.

    The precondition `n ≤ 2^maxBits` ensures there are enough code points
    to represent all symbols. For DEFLATE (maxBits=15, n ≤ 286), this holds
    since 2^15 = 32768 >> 286. The `fixKraftList` fallback guarantees the
    Kraft inequality even when naive depth capping would oversubscribe. -/
theorem computeCodeLengths_valid (freqs : List (Nat × Nat)) (n : Nat)
    (maxBits : Nat) (hmb : maxBits > 0) (hn : n ≤ 2 ^ maxBits) :
    ValidLengths (computeCodeLengths freqs n maxBits) maxBits := by
  constructor
  · exact computeCodeLengths_bounded freqs n maxBits hmb
  · simp only [computeCodeLengths]
    split
    · simp only [filter_ne_zero_replicate, List.foldl_nil, Nat.zero_le]
    · split
      · exact (validLengths_single _ n maxBits hmb).2
      · -- Multi-symbol case: fixKraftList handles the Kraft inequality
        apply fixKraftList_kraft
        rw [assignLengths_length]
        exact hn

/-! ## computeCodeLengths nonzero property -/

/-- `fixKraftList` preserves nonzero entries: if `l[i]! ≠ 0` then
    `(fixKraftList l maxBits)[i]! ≠ 0` (assuming `maxBits > 0`). -/
theorem fixKraftList_nonzero (l : List Nat) (maxBits : Nat) (hmb : maxBits > 0)
    (i : Nat) (hi : i < l.length) (hne : l[i]! ≠ 0) :
    (fixKraftList l maxBits)[i]! ≠ 0 := by
  simp only [fixKraftList]
  split
  · exact hne
  · rw [getElem!_pos (l.map _) i (by simp only [List.length_map]; exact hi)]
    simp only [List.getElem_map]
    rw [show l[i] = l[i]! from by rw [getElem!_pos l i hi]]
    split
    · rename_i heq; simp only [beq_iff_eq] at heq; omega
    · omega


/-- Generalized: foldl set over an accumulator yields positive at position `s`
    when either the accumulator already has a positive value at `s`, or some entry
    for `s` exists with positive value. All entries for `s` must be positive. -/
private theorem foldl_set_pos_or_exists (depths : List (Nat × Nat)) (acc : List Nat)
    (s : Nat) (hs : s < acc.length)
    (hpos : ∀ p ∈ depths, p.1 = s → p.2 > 0)
    (hor : acc[s]! > 0 ∨ ∃ p ∈ depths, p.1 = s) :
    (depths.foldl (fun acc (p : Nat × Nat) =>
      if p.1 < acc.length then acc.set p.1 p.2 else acc) acc)[s]! > 0 := by
  induction depths generalizing acc with
  | nil =>
    cases hor with
    | inl h => exact h
    | inr h => exact absurd h (by simp only [List.not_mem_nil, false_and, not_exists,
        not_false_eq_true, implies_true])
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have hs' : s < (if d.1 < acc.length then acc.set d.1 d.2 else acc).length := by
      split
      · rw [List.length_set]; exact hs
      · exact hs
    apply ih _ hs' (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
    by_cases hds : d.1 = s
    · left; split
      · rw [hds, getElem!_pos _ s (by simp only [List.length_set]; exact hs)]
        simp only [List.getElem_set_self]
        exact hpos d (List.mem_cons_self ..) hds
      · omega
    ·
      cases hor with
      | inl h =>
        left; split
        · have hs_set : s < (acc.set d.1 d.2).length := by simp only [List.length_set]; exact hs
          rw [getElem!_pos _ s hs_set, List.getElem_set_ne hds hs_set,
              ← getElem!_pos acc s hs]; exact h
        · exact h
      | inr h =>
        obtain ⟨p, hp, hps⟩ := h
        cases hp with
        | head => exact absurd hps hds
        | tail _ hmem => exact Or.inr ⟨p, hmem, hps⟩

/-- If `(s, d)` appears in a list of depths, `d > 0`, and `s < n`, and all
    entries for `s` are positive, then `(assignLengths depths n)[s]! > 0`. -/
theorem assignLengths_pos (depths : List (Nat × Nat)) (n : Nat)
    (s : Nat) (hs : s < n)
    (hpos : ∀ p ∈ depths, p.1 = s → p.2 > 0) (hexists : ∃ p ∈ depths, p.1 = s) :
    (assignLengths depths n)[s]! > 0 := by
  simp only [assignLengths]
  apply foldl_set_pos_or_exists
  · simp only [List.length_replicate]; exact hs
  · exact hpos
  · exact Or.inr hexists

/-- `insertByWeight` preserves membership: elements of `xs` and the inserted `t`
    are all in the result. -/
private theorem insertByWeight_mem (t : BuildTree) (xs : List BuildTree) :
    ∀ x, x ∈ insertByWeight t xs ↔ x = t ∨ x ∈ xs := by
  intro x
  induction xs with
  | nil => simp only [insertByWeight, List.mem_cons, List.mem_nil_iff, or_false]
  | cons y ys ih =>
    simp only [insertByWeight]
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]
      simp only [or_left_comm]

/-- Symbol `s` is a leaf symbol in tree `t`. -/
private inductive BuildTree.HasSym : BuildTree → Nat → Prop where
  | leaf (w s : Nat) : HasSym (.leaf w s) s
  | nodeLeft (w : Nat) (l r : BuildTree) (s : Nat) : l.HasSym s → (BuildTree.node w l r).HasSym s
  | nodeRight (w : Nat) (l r : BuildTree) (s : Nat) : r.HasSym s → (BuildTree.node w l r).HasSym s

/-- If `t.HasSym s`, then `s` appears in `t.depths d` for any `d`. -/
private theorem BuildTree.HasSym.in_depths {t : BuildTree} {s : Nat} (h : t.HasSym s) :
    ∀ d, ∃ d', (s, d') ∈ t.depths d := by
  induction h with
  | leaf w s =>
    intro d; exact ⟨d, by simp only [depths, List.mem_cons, List.mem_nil_iff, or_false]⟩
  | nodeLeft w l r s _ ih =>
    intro d
    obtain ⟨d', hd'⟩ := ih (d + 1)
    exact ⟨d', List.mem_append_left _ hd'⟩
  | nodeRight w l r s _ ih =>
    intro d
    obtain ⟨d', hd'⟩ := ih (d + 1)
    exact ⟨d', List.mem_append_right _ hd'⟩

/-- `insertByWeight` on a node preserves all symbols from that node. -/
private theorem buildHuffmanTree_HasSym_insertByWeight
    (merged : BuildTree) (rest : List BuildTree) (s : Nat)
    (h : ∃ t ∈ insertByWeight merged rest, t.HasSym s) :
    ∃ t ∈ merged :: rest, t.HasSym s := by
  obtain ⟨t, ht_mem, ht_sym⟩ := h
  rw [insertByWeight_mem] at ht_mem
  cases ht_mem with
  | inl heq =>
    refine ⟨merged, ?_, heq ▸ ht_sym⟩
    exact List.Mem.head _
  | inr hmem => exact ⟨t, List.Mem.tail _ hmem, ht_sym⟩

/-- `buildHuffmanTree` preserves all symbols from the input list:
    if some input tree has symbol `s`, then the output tree has symbol `s`. -/
private theorem buildHuffmanTree_HasSym (ts : List BuildTree) (s : Nat)
    (h : ∃ t ∈ ts, t.HasSym s) : (buildHuffmanTree ts).HasSym s := by
  match ts with
  | [] => obtain ⟨_, hmem, _⟩ := h; exact nomatch hmem
  | [t] =>
    obtain ⟨t', hmem, hsym⟩ := h
    simp only [buildHuffmanTree, List.mem_cons, List.mem_nil_iff, or_false] at hmem ⊢
    exact hmem ▸ hsym
  | t1 :: t2 :: rest =>
    simp only [buildHuffmanTree]
    have : (insertByWeight (BuildTree.node (t1.weight + t2.weight) t1 t2) rest).length < (t1 :: t2 :: rest).length := by
      simp only [insertByWeight_length, List.length_cons]; omega
    apply buildHuffmanTree_HasSym _ s
    obtain ⟨t', hmem, hsym⟩ := h
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl h =>
      exact ⟨_, (insertByWeight_mem _ _ _).mpr (Or.inl rfl), .nodeLeft _ _ _ _ (h ▸ hsym)⟩
    | inr h => cases h with
      | inl h =>
        exact ⟨_, (insertByWeight_mem _ _ _).mpr (Or.inl rfl), .nodeRight _ _ _ _ (h ▸ hsym)⟩
      | inr hmem =>
        exact ⟨t', (insertByWeight_mem _ _ _).mpr (Or.inr hmem), hsym⟩
termination_by ts.length

/-- `buildHuffmanTree` returns a node (not a leaf) when given ≥ 2 trees. -/
private theorem buildHuffmanTree_isNode (ts : List BuildTree) (h : ts.length ≥ 2) :
    ∃ w l r, buildHuffmanTree ts = BuildTree.node w l r := by
  match ts with
  | [] => simp only [List.length_nil] at h; omega
  | [_] => simp only [List.length_cons, List.length_nil] at h; omega
  | t1 :: t2 :: rest =>
    simp only [buildHuffmanTree]
    let merged := BuildTree.node (t1.weight + t2.weight) t1 t2
    by_cases hrest : rest = []
    · -- rest = [], so insertByWeight merged [] = [merged]
      subst hrest
      simp only [insertByWeight, buildHuffmanTree]
      exact ⟨_, _, _, rfl⟩
    · -- rest non-empty, insertByWeight has ≥ 2 elements, recurse
      have hge2 : (insertByWeight merged rest).length ≥ 2 := by
        rw [insertByWeight_length]
        cases rest with | nil => contradiction | cons _ _ => simp only [List.length_cons]; omega
      have : (insertByWeight merged rest).length < (t1 :: t2 :: rest).length := by
        simp only [insertByWeight_length, List.length_cons]; omega
      exact buildHuffmanTree_isNode _ hge2
termination_by ts.length

/-- All depths from `buildHuffmanTree` with ≥ 2 input trees are ≥ 1. -/
private theorem buildHuffmanTree_depths_ge_one (ts : List BuildTree) (h : ts.length ≥ 2)
    (p : Nat × Nat) (hp : p ∈ (buildHuffmanTree ts).depths 0) : p.2 ≥ 1 := by
  obtain ⟨w, l, r, htree⟩ := buildHuffmanTree_isNode ts h
  rw [htree, BuildTree.depths] at hp
  simp only [List.mem_append] at hp
  cases hp with
  | inl h => exact l.depths_ge 1 p h
  | inr h => exact r.depths_ge 1 p h

/-- If symbol `sym` appears as a leaf in any tree in `ts`, then `(sym, d)` appears
    in `(buildHuffmanTree ts).depths 0` for some `d`. -/
private theorem buildHuffmanTree_leaf_in_depths (ts : List BuildTree) (sym : Nat)
    (hmem : ∃ t ∈ ts, ∃ w, t = BuildTree.leaf w sym) :
    ∃ d, (sym, d) ∈ (buildHuffmanTree ts).depths 0 := by
  obtain ⟨t, ht_mem, w, ht_eq⟩ := hmem
  have hsym : t.HasSym sym := ht_eq ▸ .leaf w sym
  exact (buildHuffmanTree_HasSym ts sym ⟨t, ht_mem, hsym⟩).in_depths 0

/-! ## `buildHuffmanTree` leaf count

The number of `(symbol, depth)` pairs the tree emits (`depths.length`) is exactly the
number of input leaves: merging combines subtrees but never creates or drops leaves. This
is what equates `nonzero.length` with `blCountSum (repaired histogram)`, so the `expandBl`
of the repaired histogram is the same length as the symbol list `limitedPairs` zips it
with (the padding is then provably unused). -/

/-- `depths.length` (the leaf count) is independent of the starting depth. -/
private theorem BuildTree.depths_length_eq (t : BuildTree) (d d' : Nat) :
    (t.depths d).length = (t.depths d').length := by
  match t with
  | .leaf _ _ => rfl
  | .node _ l r =>
    simp only [depths, List.length_append]
    rw [l.depths_length_eq (d + 1) (d' + 1), r.depths_length_eq (d + 1) (d' + 1)]

/-- `insertByWeight` preserves the total leaf count of the list (it only moves a tree). -/
private theorem insertByWeight_depths_sum (t : BuildTree) (xs : List BuildTree) :
    ((insertByWeight t xs).map (fun u => (u.depths 0).length)).sum
      = (t.depths 0).length + (xs.map (fun u => (u.depths 0).length)).sum := by
  induction xs with
  | nil => simp only [insertByWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  | cons x xs ih =>
    simp only [insertByWeight]
    split
    · simp only [List.map_cons, List.sum_cons]
    · simp only [List.map_cons, List.sum_cons, ih]; omega

/-- `buildHuffmanTree`'s output has as many leaves as the inputs had in total. -/
private theorem buildHuffmanTree_depths_length (ts : List BuildTree) (h : ts ≠ []) :
    ((buildHuffmanTree ts).depths 0).length
      = (ts.map (fun u => (u.depths 0).length)).sum := by
  match ts with
  | [] => exact absurd rfl h
  | [t] =>
    simp only [buildHuffmanTree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  | t1 :: t2 :: rest =>
    simp only [buildHuffmanTree]
    have hne : insertByWeight (BuildTree.node (t1.weight + t2.weight) t1 t2) rest ≠ [] := by
      intro hc; have := insertByWeight_length (BuildTree.node (t1.weight + t2.weight) t1 t2) rest
      rw [hc, List.length_nil] at this; omega
    rw [buildHuffmanTree_depths_length _ hne, insertByWeight_depths_sum]
    simp only [BuildTree.depths, List.length_append, List.map_cons, List.sum_cons]
    rw [BuildTree.depths_length_eq t1 1 0, BuildTree.depths_length_eq t2 1 0]
    omega
termination_by ts.length
decreasing_by simp only [insertByWeight_length, List.length_cons]; omega

/-- Mapping `(u.depths 0).length` over a list of *leaf* trees gives all ones. -/
private theorem sum_map_one {α : Type} (L : List α) : (L.map (fun _ => 1)).sum = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- **Leaf count of the Huffman tree built from a frequency list.** Sorting the leaves
    and merging them preserves their number, so the tree emits exactly one `(symbol, depth)`
    pair per input frequency entry. -/
private theorem huffman_leaf_count (l : List (Nat × Nat))
    (cmp : BuildTree → BuildTree → Bool) (hl : l ≠ []) :
    ((buildHuffmanTree ((l.map (fun p => BuildTree.leaf p.2 p.1)).mergeSort cmp)).depths 0).length
      = l.length := by
  have hperm : ((l.map (fun p => BuildTree.leaf p.2 p.1)).mergeSort cmp).Perm
      (l.map (fun p => BuildTree.leaf p.2 p.1)) := List.mergeSort_perm _ _
  have hne : (l.map (fun p => BuildTree.leaf p.2 p.1)).mergeSort cmp ≠ [] := by
    intro hc
    have := hperm.length_eq
    rw [hc, List.length_nil, List.length_map] at this
    exact hl (List.eq_nil_of_length_eq_zero this.symm)
  rw [buildHuffmanTree_depths_length _ hne]
  have hf : ∀ u ∈ (l.map (fun p => BuildTree.leaf p.2 p.1)).mergeSort cmp,
      (u.depths 0).length = (fun _ => 1) u := by
    intro u hu
    have : u ∈ l.map (fun p => BuildTree.leaf p.2 p.1) := hperm.mem_iff.mp hu
    rw [List.mem_map] at this
    obtain ⟨p, _, rfl⟩ := this
    rfl
  rw [List.map_congr_left hf, sum_map_one, hperm.length_eq, List.length_map]

/-! ## `assignLengths` as a permutation of its lengths

The final ingredient: filtering the nonzero entries of `assignLengths (syms.zip lens) n`
yields a *permutation* of `lens`, provided the symbols are distinct, in range, and the
lengths are all positive. Each `set` lands at a fresh position (distinctness), turning a
`0` into a positive value, so the filtered multiset gains exactly one copy of each length.
This transfers the histogram-level Kraft equality to the per-symbol length list. -/

/-- `set` at a different index leaves `getElem!` unchanged (Nat lists). -/
private theorem getElem!_set_ne_nat (l : List Nat) (i j v : Nat) (h : i ≠ j) :
    (l.set i v)[j]! = l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos (l.set i v) j (by rw [List.length_set]; exact hj), getElem!_pos l j hj,
      List.getElem_set_ne h]
  · rw [getElem!_neg (l.set i v) j (by rw [List.length_set]; omega), getElem!_neg l j (by omega)]

/-- Setting a currently-zero position to a positive value adds exactly that value to the
    nonzero-filtered list (up to permutation). -/
private theorem filter_set_perm (l : List Nat) (i v : Nat)
    (hi : i < l.length) (hz : l[i]! = 0) (hv : v ≠ 0) :
    ((l.set i v).filter (· != 0)).Perm ((l.filter (· != 0)) ++ [v]) := by
  induction l generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons x xs ih =>
    cases i with
    | zero =>
      have hx : x = 0 := by simpa using hz
      subst hx
      simp only [List.set_cons_zero, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [ite_eq_left (by simpa using hv)]
      rw [← List.singleton_append]
      exact List.perm_append_comm
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have hz' : xs[j]! = 0 := by simpa using hz
      have ihj := ih j hj hz'
      rw [List.set_cons_succ]
      simp only [List.filter_cons]
      by_cases hx0 : (x != 0) = true
      · rw [ite_eq_left hx0, ite_eq_left hx0, List.cons_append]
        exact ihj.cons x
      · rw [ite_eq_right hx0, ite_eq_right hx0]
        exact ihj

/-- **Filtering `assignLengths` recovers the length multiset.** Folding `set` over distinct,
    in-range symbol positions (starting from an all-zero accumulator state at those positions)
    yields, after dropping zeros, a permutation of the assigned lengths. -/
private theorem foldl_set_filter_perm (ps : List (Nat × Nat)) (acc : List Nat)
    (hlen : ∀ p ∈ ps, p.1 < acc.length)
    (hpos : ∀ p ∈ ps, 0 < p.2)
    (hnodup : (ps.map (·.1)).Nodup)
    (hzero : ∀ p ∈ ps, acc[p.1]! = 0) :
    ((ps.foldl (fun acc (p : Nat × Nat) =>
        if p.1 < acc.length then acc.set p.1 p.2 else acc) acc).filter (· != 0)).Perm
      ((acc.filter (· != 0)) ++ ps.map (·.2)) := by
  induction ps generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.append_nil]; exact List.Perm.refl _
  | cons p ps ih =>
    simp only [List.map_cons] at hnodup
    obtain ⟨hnotin, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [List.foldl_cons]
    have hp_len : p.1 < acc.length := hlen p (List.mem_cons_self ..)
    rw [ite_eq_left hp_len]
    have hp_zero : acc[p.1]! = 0 := hzero p (List.mem_cons_self ..)
    have hp_pos : 0 < p.2 := hpos p (List.mem_cons_self ..)
    have hlen' : ∀ q ∈ ps, q.1 < (acc.set p.1 p.2).length := by
      intro q hq; rw [List.length_set]; exact hlen q (List.mem_cons_of_mem _ hq)
    have hzero' : ∀ q ∈ ps, (acc.set p.1 p.2)[q.1]! = 0 := by
      intro q hq
      have hqne : p.1 ≠ q.1 := by
        intro he; exact hnotin (he ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [getElem!_set_ne_nat acc p.1 q.1 p.2 hqne]
      exact hzero q (List.mem_cons_of_mem _ hq)
    have key := ih (acc.set p.1 p.2) hlen'
      (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hnd hzero'
    have hset := filter_set_perm acc p.1 p.2 hp_len hp_zero (by omega)
    refine key.trans ((hset.append_right _).trans ?_)
    have heq : (acc.filter (· != 0) ++ [p.2]) ++ ps.map (·.2)
        = acc.filter (· != 0) ++ (p :: ps).map (·.2) := by
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
    rw [heq]

/-- Zipping a list with a longer-than-needed second list and taking second components
    recovers the relevant prefix: extra trailing elements of the right list are dropped. -/
private theorem zip_append_map_snd {α β : Type} (l1 : List α) (l2 l3 : List β)
    (h : l1.length ≤ l2.length) :
    ((l1.zip (l2 ++ l3)).map (·.2)) = l2.take l1.length := by
  induction l1 generalizing l2 with
  | nil => simp only [List.zip_nil_left, List.map_nil, List.length_nil, List.take_zero]
  | cons x xs ih =>
    cases l2 with
    | nil => simp only [List.length_nil, List.length_cons] at h; omega
    | cons y ys =>
      simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.length_cons,
        List.take_succ_cons]
      rw [ih ys (by simp only [List.length_cons] at h; omega)]

/-- An all-zero `List.replicate` reads `0` at every index (in- or out-of-bounds). -/
private theorem replicate_zero_getElem (n i : Nat) : (List.replicate n (0 : Nat))[i]! = 0 := by
  by_cases h : i < n
  · rw [getElem!_pos _ i (by rw [List.length_replicate]; exact h)]
    simp only [List.getElem_replicate]
  · rw [getElem!_neg _ i (by rw [List.length_replicate]; omega)]; rfl

/-- **`assignLengths` of the `limitedPairs` zip recovers `expandBl` (up to permutation).**
    Folding `set` over the frequency-sorted, distinct, in-range symbols paired with the
    repaired histogram's expanded lengths (plus unused padding) and dropping zeros yields a
    permutation of `expandBl bl`. The padding is provably unused: `|syms| = |expandBl bl|`. -/
private theorem assignLengths_zip_expandBl_perm (syms : List Nat) (bl : Array Nat)
    (maxBits numSymbols : Nat)
    (hrange : ∀ s ∈ syms, s < numSymbols)
    (hnodup : syms.Nodup)
    (hlen : syms.length = blCountSum bl maxBits) :
    ((assignLengths (syms.zip (expandBl bl maxBits ++ List.replicate syms.length maxBits))
        numSymbols).filter (· != 0)).Perm (expandBl bl maxBits) := by
  have hexp_len : (expandBl bl maxBits).length = syms.length := by
    rw [expandBl_length, hlen]
  have hsnd : (syms.zip (expandBl bl maxBits ++ List.replicate syms.length maxBits)).map (·.2)
      = expandBl bl maxBits := by
    rw [zip_append_map_snd syms (expandBl bl maxBits) (List.replicate syms.length maxBits)
        (by omega), ← hexp_len, List.take_length]
  have hfst : (syms.zip (expandBl bl maxBits ++ List.replicate syms.length maxBits)).map (·.1)
      = syms := by
    apply List.map_fst_zip
    rw [List.length_append, List.length_replicate]; omega
  have hmem_fst : ∀ p ∈ syms.zip (expandBl bl maxBits ++ List.replicate syms.length maxBits),
      p.1 ∈ syms := fun p hp => hfst ▸ List.mem_map_of_mem hp
  have hmem_snd : ∀ p ∈ syms.zip (expandBl bl maxBits ++ List.replicate syms.length maxBits),
      p.2 ∈ expandBl bl maxBits := fun p hp => hsnd ▸ List.mem_map_of_mem hp
  have happly := foldl_set_filter_perm
    (syms.zip (expandBl bl maxBits ++ List.replicate syms.length maxBits))
    (List.replicate numSymbols 0)
    (fun p hp => by rw [List.length_replicate]; exact hrange p.1 (hmem_fst p hp))
    (fun p hp => (expandBl_mem_range bl maxBits p.2 (hmem_snd p hp)).1)
    (by rw [hfst]; exact hnodup)
    (fun p _ => replicate_zero_getElem numSymbols p.1)
  rw [filter_ne_zero_replicate, List.nil_append, hsnd] at happly
  exact happly

/-- **Kraft-exact length list from a Huffman tree.** For a tree whose depths are all `≥ 1`
    and fit in `2^maxBits`, capping + repairing its histogram and handing the resulting
    `expandBl` lengths to distinct in-range symbols (with unused padding) gives a length
    list whose nonzero Kraft sum is exactly `2^maxBits` — a complete code. Internalizes the
    histogram completeness (`cappedBlCount_repairBl_complete`) and leaf-count preservation
    (`repairBl_count`) so the caller need only supply the symbol-side facts. -/
private theorem assignLengths_zip_tree_kraft (syms : List Nat) (t : BuildTree)
    (maxBits numSymbols : Nat) (hmb : 1 ≤ maxBits)
    (hrange : ∀ s ∈ syms, s < numSymbols) (hnodup : syms.Nodup)
    (hpos : ∀ p ∈ t.depths 0, 1 ≤ p.2)
    (hn : (t.depths 0).length ≤ 2 ^ maxBits)
    (hsyms_len : syms.length = (t.depths 0).length) :
    kraftSum ((assignLengths (syms.zip (expandBl
        (repairBl (cappedBlCount (t.depths 0) maxBits)
          (blKraft (cappedBlCount (t.depths 0) maxBits) maxBits - 2 ^ maxBits) maxBits) maxBits
        ++ List.replicate syms.length maxBits)) numSymbols).filter (· != 0)) maxBits
      = 2 ^ maxBits := by
  have hsize : maxBits < (cappedBlCount (t.depths 0) maxBits).size := by
    rw [cappedBlCount, cappedBlCountAux_size, Array.size_replicate]; omega
  have hfeas := cappedBlCount_feas t maxBits hmb hpos
  have hleaf := cappedBlCount_leaf t maxBits hmb hpos hn
  have hge := cappedBlCount_ge t maxBits hmb hpos
  -- the repaired histogram is a complete code …
  have hbl_complete := cappedBlCount_repairBl_complete t maxBits hmb hpos hn
  -- … and it has the same leaf count as the tree
  have hcap_count : blCountSum (cappedBlCount (t.depths 0) maxBits) maxBits = (t.depths 0).length := by
    rw [cappedBlCount, cappedBlCountAux_count maxBits hmb (t.depths 0)
        (Array.replicate (maxBits + 2) 0) (by rw [Array.size_replicate]; omega) hpos]
    have hz : blCountSum (Array.replicate (maxBits + 2) 0) maxBits = 0 := by
      rw [blCount_eq_from, blCountFrom_zero _ maxBits 1 (fun i _ _ => replicate_getD_zero _ i)]
    rw [hz, Nat.zero_add]
  have hbl_count : blCountSum (repairBl (cappedBlCount (t.depths 0) maxBits)
      (blKraft (cappedBlCount (t.depths 0) maxBits) maxBits - 2 ^ maxBits) maxBits) maxBits
      = (t.depths 0).length := by
    rw [repairBl_count (cappedBlCount (t.depths 0) maxBits) maxBits hmb hsize hfeas hleaf hge,
      hcap_count]
  have hbridge_len : syms.length = blCountSum (repairBl (cappedBlCount (t.depths 0) maxBits)
      (blKraft (cappedBlCount (t.depths 0) maxBits) maxBits - 2 ^ maxBits) maxBits) maxBits :=
    hsyms_len.trans hbl_count.symm
  have hperm := assignLengths_zip_expandBl_perm syms
    (repairBl (cappedBlCount (t.depths 0) maxBits)
      (blKraft (cappedBlCount (t.depths 0) maxBits) maxBits - 2 ^ maxBits) maxBits)
    maxBits numSymbols hrange hnodup hbridge_len
  rw [kraftSum_perm hperm, expandBl_kraft, hbl_complete]

/-- If symbol `s` appears with nonzero frequency in `freqs` and `s < numSymbols`,
    then `(computeCodeLengths freqs numSymbols maxBits)[s]! ≠ 0`.
    Requires `maxBits > 0`. -/
theorem computeCodeLengths_nonzero (freqs : List (Nat × Nat)) (numSymbols maxBits : Nat)
    (hmb : maxBits > 0) (s : Nat) (hs : s < numSymbols)
    (hfreq : ∃ p ∈ freqs, p.1 = s ∧ p.2 > 0) :
    (computeCodeLengths freqs numSymbols maxBits)[s]! ≠ 0 := by
  simp only [computeCodeLengths]
  obtain ⟨p, hp, hps, hpf⟩ := hfreq
  -- p has nonzero freq, so it passes the filter
  have hs_nz : p ∈ freqs.filter (fun x => decide (x.2 > 0)) := by
    simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hp, hpf⟩
  -- Nonzero list is non-empty
  have hne : ¬(freqs.filter (fun x => decide (x.2 > 0))).isEmpty := by
    intro h; rw [List.isEmpty_iff_length_eq_zero] at h
    exact absurd (List.length_pos_of_mem hs_nz) (by omega)
  rw [ite_eq_right hne]
  -- Abbreviate the nonzero list
  let nz := freqs.filter (fun x => decide (x.2 > 0))
  split
  · -- Single nonzero freq: must be symbol s
    rename_i hlen1
    have hs_nz' : p ∈ nz := hs_nz
    have hlen1' : nz.length = 1 := by rw [beq_iff_eq] at hlen1; exact hlen1
    have hhead : nz.head! = p := by
      have ⟨hd, tl, htl⟩ : ∃ hd tl, nz = hd :: tl := by
        cases hc : nz with
        | nil => rw [hc] at hs_nz'; exact nomatch hs_nz'
        | cons x xs => exact ⟨x, xs, rfl⟩
      have htl_nil : tl = [] := by
        rw [htl] at hlen1'; simp only [List.length_cons] at hlen1'
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [htl, htl_nil] at hs_nz'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs_nz'
      rw [htl, htl_nil]; simp only [List.head!]; exact hs_nz'.symm
    have hhead_fst : nz.head!.fst = s := by rw [hhead, hps]
    rw [show (nz.head!.fst, 1) = (s, 1) from by rw [hhead_fst]]
    have := assignLengths_pos [(s, 1)] numSymbols s hs
      (fun q hq _ => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq; subst hq; omega)
      ⟨(s, 1), List.Mem.head _, rfl⟩
    omega
  · -- Multiple nonzero frequencies — proper length-limiting via `limitedPairs`.
    -- `fixKraftList` preserves nonzero, and `s` gets a pair (it is a nonzero
    -- symbol, hence in the frequency-sorted list) with a length ≥ 1 (every
    -- `limitedPairs` length is in `[1, maxBits]`).
    apply fixKraftList_nonzero _ _ hmb s
    · rw [assignLengths_length]; exact hs
    · have hpos := assignLengths_pos (limitedPairs nz maxBits) numSymbols s hs
        (fun q hq _ => by have := (limitedPairs_mem_range nz maxBits hmb q hq).1; omega)
        (limitedPairs_covers nz maxBits s (List.mem_map.mpr ⟨p, hs_nz, hps⟩))
      exact Nat.pos_iff_ne_zero.mp hpos

/-! ## computeCodeLengths completeness (gold-standard property of #2536)

The bridge half: the multi-symbol `computeCodeLengths` hot path produces a *complete*
code — its nonzero Kraft sum is exactly `2^maxBits`, the equality (not just `≤`) that
zlib's inflate requires. Combined with `computeCodeLengths_valid` (the `≤` half), this
rules out the incomplete-code regression (D-20) by construction, independent of tests. -/

/-- A `Nodup` list of naturals all `< n` has length `≤ n` (pigeonhole, by erasing `m` at
    each `n = m+1` step). -/
private theorem nodup_lt_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup →
    (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => simp
    | cons x _ => exact absurd (hlt x (List.mem_cons_self ..)) (by omega)
  | succ m ih =>
    intro l hnd hlt
    by_cases hm : m ∈ l
    · have hnd' : (l.erase m).Nodup := hnd.erase m
      have hlt' : ∀ x ∈ l.erase m, x < m := by
        intro x hx
        have hxl : x ∈ l := List.mem_of_mem_erase hx
        have hxne : x ≠ m := fun he => (hnd.not_mem_erase) (he ▸ hx)
        have := hlt x hxl; omega
      have hlen := ih (l.erase m) hnd' hlt'
      have hlenerase : (l.erase m).length = l.length - 1 := List.length_erase_of_mem hm
      have hpos : 0 < l.length := List.length_pos_of_mem hm
      omega
    · exact Nat.le_succ_of_le (ih l hnd (fun x hx => by
        have hxne : x ≠ m := fun he => hm (he ▸ hx)
        have := hlt x hx; omega))

/-- **The multi-symbol length list (pre-`fixKraftList`) is a complete code.** For `≥ 2`
    distinct in-range nonzero symbols fitting in `2^maxBits`, the lengths `limitedPairs`
    hands out have nonzero Kraft sum *exactly* `2^maxBits`. The proof transfers the
    histogram-level Kraft equality (`assignLengths_zip_tree_kraft`) through the symbol
    assignment. -/
private theorem assignLengths_limitedPairs_kraft (nz : List (Nat × Nat))
    (numSymbols maxBits : Nat) (hmb : 1 ≤ maxBits)
    (h2 : 2 ≤ nz.length) (hle : nz.length ≤ 2 ^ maxBits)
    (hnodup : (nz.map (·.1)).Nodup) (hrange : ∀ p ∈ nz, p.1 < numSymbols) :
    kraftSum ((assignLengths (limitedPairs nz maxBits) numSymbols).filter (· != 0)) maxBits
      = 2 ^ maxBits := by
  have hnz_ne : nz ≠ [] := by intro hc; rw [hc, List.length_nil] at h2; omega
  -- Frequency-sorted symbol list and its facts.
  have hsyms_perm : (((nz.mergeSort (fun a b => b.2 ≤ a.2)).map (·.1))).Perm (nz.map (·.1)) :=
    (List.mergeSort_perm nz _).map (·.1)
  have hsyms_len : ((nz.mergeSort (fun a b => b.2 ≤ a.2)).map (·.1)).length = nz.length := by
    rw [hsyms_perm.length_eq, List.length_map]
  have hsyms_nodup : ((nz.mergeSort (fun a b => b.2 ≤ a.2)).map (·.1)).Nodup :=
    hsyms_perm.nodup_iff.mpr hnodup
  have hsyms_range : ∀ s ∈ (nz.mergeSort (fun a b => b.2 ≤ a.2)).map (·.1), s < numSymbols := by
    intro s hs
    have hs' : s ∈ nz.map (·.1) := hsyms_perm.mem_iff.mp hs
    rw [List.mem_map] at hs'
    obtain ⟨p, hp, rfl⟩ := hs'
    exact hrange p hp
  -- Leaf count of the Huffman tree equals `nz.length`.
  have hleaf_count : ((buildHuffmanTree ((nz.map (fun p => BuildTree.leaf p.2 p.1)).mergeSort
      (fun a b => a.weight ≤ b.weight))).depths 0).length = nz.length :=
    huffman_leaf_count nz (fun a b => a.weight ≤ b.weight) hnz_ne
  have hleaves2 : 2 ≤ ((nz.map (fun p => BuildTree.leaf p.2 p.1)).mergeSort
      (fun a b => a.weight ≤ b.weight)).length := by
    rw [(List.mergeSort_perm _ _).length_eq, List.length_map]; omega
  -- Unfold `limitedPairs` so unification fills the symbol list and tree from the concrete zip.
  simp only [limitedPairs]
  exact assignLengths_zip_tree_kraft _ _ maxBits numSymbols hmb hsyms_range hsyms_nodup
    (fun p hp => buildHuffmanTree_depths_ge_one _ hleaves2 p hp)
    (by rw [hleaf_count]; exact hle)
    (by rw [hsyms_len, hleaf_count])

/-- **`fixKraftList` is the identity on the multi-symbol `computeCodeLengths` output.** Its
    overflow branch is *proven dead*: the length-limited histogram is already a complete code,
    so the Kraft-inequality guard always passes. Deliverable 2 of #2536's bridge half. -/
theorem fixKraftList_limitedPairs_id (nz : List (Nat × Nat)) (numSymbols maxBits : Nat)
    (hmb : 1 ≤ maxBits) (h2 : 2 ≤ nz.length) (hle : nz.length ≤ 2 ^ maxBits)
    (hnodup : (nz.map (·.1)).Nodup) (hrange : ∀ p ∈ nz, p.1 < numSymbols) :
    fixKraftList (assignLengths (limitedPairs nz maxBits) numSymbols) maxBits
      = assignLengths (limitedPairs nz maxBits) numSymbols := by
  simp only [fixKraftList]
  rw [ite_eq_left (Nat.le_of_eq
    (assignLengths_limitedPairs_kraft nz numSymbols maxBits hmb h2 hle hnodup hrange))]

/-- **`computeCodeLengths` completeness.** For frequencies with at least two distinct
    nonzero-frequency symbols, all `< numSymbols`, with `numSymbols ≤ 2^maxBits`, the
    computed code lengths have nonzero Kraft sum *exactly* `2^maxBits`: a complete code.

    The `≥ 2`-symbol hypothesis is essential and marks the RFC 1951 boundary: a single
    symbol short-circuits to length 1, giving `kraftSum = 2^(maxBits−1) ≠ 2^maxBits` (the
    known incomplete-code exception that inflate accepts only as a special case). Mirrors
    `computeCodeLengths_valid`, which proves the companion `≤` half. -/
theorem computeCodeLengths_complete (freqs : List (Nat × Nat)) (numSymbols maxBits : Nat)
    (hmb : 0 < maxBits) (hn : numSymbols ≤ 2 ^ maxBits)
    (hnodup : (freqs.map (·.1)).Nodup)
    (hrange : ∀ p ∈ freqs, p.1 < numSymbols)
    (h2 : 2 ≤ (freqs.filter (fun x => decide (x.2 > 0))).length) :
    kraftSum ((computeCodeLengths freqs numSymbols maxBits).filter (· != 0)) maxBits
      = 2 ^ maxBits := by
  -- Facts about the nonzero-frequency sublist.
  have hnz_range : ∀ p ∈ freqs.filter (fun x => decide (x.2 > 0)), p.1 < numSymbols :=
    fun p hp => hrange p (List.mem_filter.mp hp).1
  have hnz_nodup : ((freqs.filter (fun x => decide (x.2 > 0))).map (·.1)).Nodup :=
    List.Nodup.sublist ((List.filter_sublist (l := freqs)).map (·.1)) hnodup
  have hle : (freqs.filter (fun x => decide (x.2 > 0))).length ≤ 2 ^ maxBits := by
    have hbound := nodup_lt_length_le numSymbols _ hnz_nodup
      (fun s hs => by rw [List.mem_map] at hs; obtain ⟨p, hp, rfl⟩ := hs; exact hnz_range p hp)
    rw [List.length_map] at hbound; omega
  -- Take the multi-symbol branch.
  simp only [computeCodeLengths]
  have hne : ¬(freqs.filter (fun x => decide (x.2 > 0))).isEmpty := by
    intro h; rw [List.isEmpty_iff_length_eq_zero] at h; omega
  rw [ite_eq_right hne]
  split
  · rename_i hlen1; simp only [beq_iff_eq] at hlen1; omega
  · -- Abstract the nonzero list as `nz`; reduce hypotheses accordingly.
    generalize hnzdef : freqs.filter (fun x => decide (x.2 > 0)) = nz
    rw [hnzdef] at hnz_range hnz_nodup hle h2
    have hkraft := assignLengths_limitedPairs_kraft nz numSymbols maxBits hmb h2 hle hnz_nodup
      hnz_range
    -- `fixKraftList` is the identity here (its overflow branch is proven dead).
    simp only [fixKraftList]
    rw [ite_eq_left (Nat.le_of_eq hkraft)]
    exact hkraft

/-- Non-vacuity check: the completeness hypotheses are satisfiable on a concrete DEFLATE-shaped
    input (three distinct symbols `< 3`, two with nonzero frequency, `3 ≤ 2^15`), so the
    completeness conclusion `kraftSum … = 2^15` is genuinely available, not vacuous. -/
example : kraftSum ((computeCodeLengths [(0, 3), (1, 2), (2, 0)] 3 15).filter (· != 0)) 15
    = 2 ^ 15 :=
  computeCodeLengths_complete [(0, 3), (1, 2), (2, 0)] 3 15 (by decide) (by decide)
    (by decide) (by decide) (by decide)

end Huffman.Spec
