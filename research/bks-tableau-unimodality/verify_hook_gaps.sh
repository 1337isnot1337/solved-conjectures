#!/usr/bin/env bash
# From lean/ run lake env bash ../research/bks-tableau-unimodality/verify_hook_gaps.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
prior=(HookAudit HookFamilies HookSporadic HookRectangles HookRows
       HookCells HookDeterminant HookRecurrence HookProduct HookLimits HookSign)
new=(HookMoves HookScore HookLabels HookGaps HookSuffix HookSingle HookDouble
     HookRuns HookStrict HookReflect HookGrid HookCover
     HookKills HookFree HookLocal HookChoice HookVariables HookDegrees
     HookBuild HookComponent HookHilbert HookOrigin HookPrefix
     HookDepth HookSystem HookEarly
     HookAdvanceChain HookAdvanceEnd HookAdvanceParity HookAdvanceSwap
     HookAdvanceMass HookAdvanceGain HookAdvanceFrame HookAdvanceCount
     HookAdvanceLabels HookAdvanceStrict HookAdvance HookAdvanceSharp
     HookAdvanceSteps HookAdvanceDivisor HookAdvanceEquality HookAdvanceEdge
     HookAdvanceIff HookAdvanceRefined
     HookDropParts HookDropLower HookDropOne HookDropWindow HookDropSign
     HookDropMarks HookDropLists HookDropFormula HookDrops HookDropShapes)
modules=("${prior[@]}" "${new[@]}")
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import HookAdvanceSharp
import HookAdvanceIff
import HookDropShapes
open HookAudit HookAudit.Cells HookAudit.Formula HookAudit.Gaps

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (G : Finset ℕ)
    (zero : 0 ∉ G) (add : ∀ i, i ∉ G → ∀ j, j ∉ G → i+j ∉ G) :
    (G.filter (fun i => i ≤ a.sum)).card ≤
      ((hooks a).filter fun h => h ∈ G).length :=
  lower shape ⟨zero,add⟩

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum)
    (G : Finset ℕ) (zero : 0 ∉ G) (add : ∀ i, i ∉ G → ∀ j, j ∉ G → i+j ∉ G)
    (ne : G.Nonempty) (low : ∀ i ∈ G, 2*i ≤ a.sum) :
    G.card < ((hooks a).filter fun h => h ∈ G).length :=
  strict shape pos unequal ⟨zero,add⟩ ne seven low

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum) :
    (∀ j < shift a, distribution (diagram a) j = 0) ∧
    distribution (diagram a) (shift a) = 1 ∧
    ∀ j, 1 ≤ j → j ≤ a.sum/2 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) :=
  early shape pos unequal seven

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum)
    (G : Finset ℕ) (zero : 0 ∉ G) (add : ∀ i, i ∉ G → ∀ j, j ∉ G → i+j ∉ G)
    (ne : G.Nonempty) (low : ∀ i ∈ G, i+3 ≤ a.sum ∧ (a.sum%2 = 0 → i+4 ≤ a.sum)) :
    G.card < ((hooks a).filter fun h => h ∈ G).length :=
  sharp_strict shape pos unequal ⟨zero,add⟩ ne seven low

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum) :
    (∀ j < shift a, distribution (diagram a) j = 0) ∧
    distribution (diagram a) (shift a) = 1 ∧
    ∀ j, 1 ≤ j → j ≤ (if a.sum%2 = 0 then a.sum-4 else a.sum-3) →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) :=
  early_sharp shape pos unequal seven

example (n : ℕ) (seven : 7 ≤ n) :
    let a := if n%2 = 0 then [n-2,2] else [n-2,1,1]
    let k := if n%2 = 0 then n-4 else n-3
    a.sum = n ∧ a.Pairwise (· ≥ ·) ∧ (∀ i ∈ a, 0 < i) ∧
      (∃ i, 0 < width a i ∧ width a i < width a 0) ∧
      distribution (diagram a) (shift a + (k+1)) + 1 = distribution (diagram a) (shift a + k) :=
  early_witness n seven

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum)
    (G : Finset ℕ) (zero : 0 ∉ G) (add : ∀ i, i ∉ G → ∀ j, j ∉ G → i+j ∉ G)
    (ne : G.Nonempty) (low : ∀ i ∈ G, i+2 ≤ a.sum) :
    ((hooks a).filter fun h => h ∈ G).length = G.card ↔
      ∃ m, 2 ≤ m ∧
        ((a.sum+1 = width a 0+a.length ∧ m ∣ width a 0-1 ∧ m ∣ a.length-1) ∨
         (a.sum = width a 0+a.length ∧ m ∣ width a 0 ∧ m ∣ a.length)) ∧
        ∀ i ≤ a.sum, (i ∉ G ↔ m ∣ i ∨ i = width a 0+a.length-1) :=
  equality_iff shape pos unequal ⟨zero,add⟩ ne seven low

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum)
    (hook : a.sum+1 = width a 0+a.length → (width a 0-1).Coprime (a.length-1))
    (pair : a.sum = width a 0+a.length → (width a 0).Coprime a.length) :
    (∀ j < shift a, distribution (diagram a) j = 0) ∧
    distribution (diagram a) (shift a) = 1 ∧
    ∀ j, 1 ≤ j → j ≤ a.sum-2 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) :=
  early_refined shape pos unequal seven ⟨hook,pair⟩

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum)
    (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ a.sum-2) :
    let down := (a.sum%2 = 0 ∧ k = a.sum-3 ∧ a.sum = width a 0+a.length ∧
      (width a 0 = 2 ∨ a.length = 2)) ∨
      (a.sum%2 = 1 ∧ k = a.sum-2 ∧ a.sum+1 = width a 0+a.length ∧
        (width a 0 = 3 ∨ a.length = 3))
    (distribution (diagram a) (shift a+k) < distribution (diagram a) (shift a+(k-1)) ↔ down) ∧
    (down → distribution (diagram a) (shift a+k) + 1 = distribution (diagram a) (shift a+(k-1))) :=
  early_drops shape pos unequal seven lo hi

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (n : ℕ) (size : a.sum = n)
    (seven : 7 ≤ n) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ n-2) :
    let down := (n%2 = 0 ∧ k = n-3 ∧ (a = [n-2,2] ∨ a = 2 :: 2 :: List.replicate (n-4) 1)) ∨
      (n%2 = 1 ∧ k = n-2 ∧ (a = [n-2,1,1] ∨ a = 3 :: List.replicate (n-3) 1))
    (distribution (diagram a) (shift a+k) < distribution (diagram a) (shift a+(k-1)) ↔ down) ∧
    (down → distribution (diagram a) (shift a+k) + 1 = distribution (diagram a) (shift a+(k-1))) :=
  early_drops_explicit shape pos unequal size seven lo hi
LEAN

# Each file has one namespace. Audit the public theorems of the new modules.
awk '/^namespace / {ns=$2} /^theorem / {print "#print axioms " ns "." $2}' \
    "${new[@]/%/.lean}" >> Audit.lean
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 181
lean -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
# Keep replay batches small when checking the larger list of modules.
for ((offset=0; offset<${#modules[@]}; offset+=10)); do
    leanchecker -v "${modules[@]:offset:10}"
done
