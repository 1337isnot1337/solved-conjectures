#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_seven.sh
# Pass --eight to include the reduction on nine candidate vertices.
# The finite exclusions and the earlier six-set results are explicit inputs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

base=(WildFourDefs WildFourMass WildFourBase WildFiveCollision WildFiveAverage
      WildElevenRows WildElevenPair WildElevenActive WildElevenSplit WildElevenTriangle
      WildElevenBound WildSix WildFourStars WildFourIncidence)
modules=(WildSevenCoreRows WildSevenCoreSplit WildSevenCore WildSevenAverage WildSevenRows
         WildSevenOne WildSevenPivots WildSevenTests WildSeven)
expected=40
if [[ $# == 1 && $1 == --eight ]]; then
    modules+=(WildEightOne WildEightHeavy WildEightLight WildEightPivots WildEightCapacity WildEight)
    expected=62
elif [[ $# != 0 ]]; then
    echo "Usage: $0 [--eight]" >&2
    exit 2
fi
lean --version | grep -F 'version 4.35.0,'
for module in "${base[@]}" "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

echo "import WildSeven" > Audit.lean
if [[ $# == 1 ]]; then echo "import WildEight" >> Audit.lean; fi
cat >> Audit.lean <<'LEAN'
open WildFour.Factorization
open Finset
variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
  (F : WildFour.Factorization V C)
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (tests : F.SevenTests F.Winning) (checks : F.TenTests) :
    ∃ D : Finset V, D.card = 7 ∧ ∀ x ∈ D, F.Winning x :=
  F.seven_winning_deletions nv nc rich tests checks
#check seven_winning_deletions
#check winner_of_ten
#check tight_extensions
#check ordinary_three
#check TenTests.one6
#check TenTests.seven8
#check TenTests.nine

example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 10) :
    (∃ T ⊆ O, T.card = 6 ∧ (F.collisions T).card ≤ 3) ∨
    ∃ T ⊆ O, T.card = 6 ∧ ∃ e ∉ O, (F.collisions (insert e T)).card ≤ 6 :=
  F.ten_alternatives nv nc size

example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 10)
    (six : ∀ S ⊆ O, S.card = 6 → 3 ≤ (F.collisions S).card)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card) :
    ∃ S ⊆ O, S.card = 6 ∧ (F.collisions S).card = 3 :=
  F.three_of_ten nv nc size six one
LEAN

if [[ $# == 1 ]]; then
    cat >> Audit.lean <<'LEAN'
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (tests : F.SevenTests F.Winning)
    (one6 : F.NineOneCheck) (heavy : F.NineHeavyTest) (spokes : F.NineSpokeTest) :
    ∃ D : Finset V, D.card = 8 ∧ ∀ x ∈ D, F.Winning x :=
  F.eight_winning_deletions nv nc rich tests one6 heavy spokes
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (tests : F.SevenTests F.Winning)
    (one6 : F.NineOneCheck) (heavy : F.NineHeavyTest) (spokes : F.NineSpokeTest)
    {O : Finset V} (size : O.card = 9) : ∃ x ∈ O, F.Winning x :=
  F.winner_of_nine nv nc rich tests one6 heavy spokes size
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (heavy : F.NineHeavyTest) {O : Finset V} (size : O.card = 9) (six : F.OrdinaryThree O)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card) :
    ∃ S ⊆ O, S.card = 6 ∧ (F.collisions S).card = 3 :=
  F.nine_tight nv nc heavy size six one
#check NineOneCheck.one6
#print NineHeavyTest
#print NineSpokeTest
#check nine_pair
#check nine_triple
#check nine_spokes_loss
#check nine_light
#check nine_spokes
#check nine_filtered_spoke
#check nine_remaining_roles
#check nine_capacity
LEAN
fi

for module in "${modules[@]}"; do
    awk '
        /^namespace WildFour\./ { ns=$2; parent=$2 }
        /^namespace (Half|Tight|Seven\.Half)$/ { ns=parent "." $2 }
        /^end (Half|Tight|Seven\.Half)$/ { ns=parent }
        /^theorem / { print "#print axioms " ns "." $2 }
        /^@\[simp\] theorem / { print "#print axioms " ns "." $3 }
    ' "$module.lean" >> Audit.lean
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq "$expected"
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical\.choice, )?Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$expected"
leanchecker -v "${base[@]}" "${modules[@]}"
