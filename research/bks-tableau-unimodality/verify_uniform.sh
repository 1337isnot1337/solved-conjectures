#!/usr/bin/env bash
# From lean/ run lake env bash ../research/bks-tableau-unimodality/verify_uniform.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1
prior=(HookAudit HookFamilies HookSporadic HookRectangles HookRows HookCells
       HookDeterminant HookRecurrence HookProduct HookMoves HookScore HookLabels
       HookGaps HookSuffix HookSingle HookDouble HookRuns HookStrict HookReflect
       HookGrid HookCover HookKills HookFree HookLocal HookChoice HookVariables
       HookDegrees HookBuild HookComponent HookHilbert HookOrigin HookPrefix
       HookDepth HookSystem HookEarly)
new=(HookPathGaps HookPathCount HookPathBoard HookPathCuts HookPathBudget HookPathSize
     HookPathProfiles HookPathLine HookPathRows HookPathBottom HookPathSlab HookPathLong
     HookTwoCopies HookListSystem HookListTransfer HookPairTransfer HookConvolution
     HookLogarithm HookDivisorSum HookWindow HookLevels HookSampling HookSlices
     HookWindowKernel HookFiveDivisors HookWindowTransfer HookQuadratic
     HookLongCoprime HookLongResidue HookLongChoice HookLongMass HookLongDouble
     HookLongPower HookLongScale HookLongStep HookLongTop HookLongInitial
     HookLongSmall HookLongGain HookLongGap HookUniform)
modules=("${prior[@]}" "${new[@]}")
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M5000 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import HookUniform
open HookAudit HookAudit.Cells HookAudit.Formula HookAudit.Gaps

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0)
    (size : 501 ≤ a.sum) (p : ℕ) (off : p ≤ a.sum - max a.length (width a 0))
    (seven : 7*p ≤ a.sum) (G : Finset ℕ)
    (zero : 0 ∉ G) (add : ∀ i, i ∉ G → ∀ j, j ∉ G → i+j ∉ G)
    (bound : ∀ i ∈ G, i ≤ p) :
    2*G.card ≤ ((hooks a).filter fun h => h ∈ G).length + (if debt a ∈ G then 1 else 0) :=
  two_copies shape pos unequal size off seven ⟨zero,add⟩ bound

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (large : 500 < a.sum - max a.length (width a 0)) :
    let p := min (a.sum - max a.length (width a 0)) (a.sum/7)
    ∀ j, 1 ≤ j → j ≤ p*p/20 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) :=
  quadratic_prefix shape pos unequal large

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum)
    (m : ℕ) (defn : m = a.sum - max a.length (width a 0)) (le : a.sum ≤ 40*m) :
    ∀ j, 1 ≤ j → j ≤ m * a.sum / 1000 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  subst m
  exact short_fraction shape pos unequal seven le

example (a : List ℕ) (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (unequal : ∃ i, 0 < width a i ∧ width a i < width a 0) (seven : 7 ≤ a.sum) :
    ∀ j, 1 ≤ j → j ≤ (a.sum - max a.length (width a 0)) * a.sum / 1000 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) :=
  uniform_prefix shape pos unequal seven
LEAN

awk '/^namespace / {ns[++depth]=$2}
     /^end / {depth--}
     /^(theorem|lemma) / {
       printf "#print axioms "
       for (i=1; i<=depth; i++) printf "%s.", ns[i]
       print $2
     }' "${new[@]/%/.lean}" >> Audit.lean
n=$(grep -c '^#print axioms ' Audit.lean)
test "$n" -ge 151
lean -j1 -M5000 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$n"
leanchecker -v "${modules[@]}"
