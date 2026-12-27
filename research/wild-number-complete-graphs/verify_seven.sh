#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_seven.sh
# The default checks seven deletions. --eight, --nine and --ten include earlier reductions.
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
nine=()
ten=()
expected=40
if [[ $# == 1 && ($1 == --eight || $1 == --nine || $1 == --ten) ]]; then
    modules+=(WildEightOne WildEightHeavy WildEightLight WildEightPivots WildEightCapacity WildEight)
    expected=62
    if [[ $1 == --nine || $1 == --ten ]]; then
        base+=(WildTeamsCounts WildTeamsAnchor)
        nine=(WildNineAverage WildNineCover WildNineSpokes WildNineParity WildNineSix
              WildNineBounds WildNineOneSeven WildRegularDefs WildRegularRows WildRegularGraph
              WildRegularWeight WildRegularZero WildRegularOne WildRegular WildNine)
        expected=82
        if [[ $1 == --ten ]]; then
            ten=(WildTenDefs WildTenOneSeven WildTenTwoSeven WildTenCounts WildTenHigh
                 WildTenMarked WildTenRow WildTenEmpty WildTenRows WildTenForm WildTenFour
                 WildTenDummy WildTen)
            expected=118
        fi
    fi
elif [[ $# != 0 ]]; then
    echo "Usage: $0 [--eight|--nine|--ten]" >&2
    exit 2
fi
lean --version | grep -F 'version 4.35.0,'
for module in "${base[@]}" "${modules[@]}" "${nine[@]}" "${ten[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

echo "import WildSeven" > Audit.lean
if [[ $# == 1 ]]; then echo "import WildEight" >> Audit.lean; fi
if (( ${#nine[@]} )); then echo "import WildNine" >> Audit.lean; fi
if (( ${#ten[@]} )); then echo "import WildTen" >> Audit.lean; fi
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

if (( ${#nine[@]} )); then
    cat >> Audit.lean <<'LEAN'
-- Keep the two six-set inputs and each finite exclusion visible.
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : ∀ S : Finset V, S.card = 6 → (F.missing S).card ≤ 1 →
      ∃ D ⊆ S, D.card = 3 ∧ ∀ x ∈ D, F.Winning x)
    (rainbow : ∀ S : Finset V, S.card = 6 → (F.missing S).card = 0 →
      ∃ D ⊆ S, D.card = 4 ∧ ∀ x ∈ D, F.Winning x)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5) (one : F.OneSevenTest) :
    ∃ D : Finset V, D.card = 9 ∧ ∀ x ∈ D, F.Winning x :=
  F.nine_winning_deletions nv nc rich rainbow tests six one

example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5) (one : F.OneSevenTest)
    {O : Finset V} (size : O.card = 8) : ∃ x ∈ O, F.Winning x :=
  F.winner_of_eight nv nc rich rainbow tests six one size

example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (test : F.SixCandidateTest 6)
    {B G : Finset V} (sz : B.card = 7) (wt : (F.collisions B).card = 6)
    (sub : G ⊆ B) (size : G.card = 6) : ∃ x ∈ G, F.Winning x :=
  F.winner_of_six_candidates nv nc rich test sz wt sub size

example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (test : F.SixCandidateTest 5) {B : Finset V} (sz : B.card = 7)
    (wt : (F.collisions B).card = 6) :
    ∃ D ⊆ B, D.card = 3 ∧ ∀ x ∈ D, F.Winning x :=
  F.many_at_weight_six nv nc rich rainbow test sz wt

example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (test : F.OneSevenTest) {O : Finset V} (size : O.card = 8)
    (losing : ∀ x ∈ O, ¬ F.Winning x)
    (six : ∀ S : Finset V, S.card = 6 → (S \ O).card ≤ 2 →
      2 ≤ (F.missing S).card ∧ 2 ≤ (F.collisions S).card)
    (ordinary : ∀ S ⊆ O, S.card = 7 → 8 ≤ (F.collisions S).card)
    (low : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 2 → 7 ≤ (F.collisions S).card) :
    ∀ S : Finset V, S.card = 7 → (S \ O).card = 1 → 8 ≤ (F.collisions S).card :=
  F.one_seven nv nc test size losing six ordinary low

-- The remaining reductions need no external exclusions.
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 8)
    (one : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 1 → 8 ≤ (F.collisions S).card)
    (two : ∀ S : Finset V, S.card = 7 → (S \ O).card = 2 → 7 ≤ (F.collisions S).card) :
    (F.mixedTeam O).card = 0 :=
  F.nine_regular nv nc size one two

example {X Y : Type*} [DecidableEq X] [Fintype X] [Fintype Y] (L : LatinPairs X Y)
    (cols : Fintype.card X = 8) (rows : Fintype.card Y = 8) (a : X) :
    ∃ e f, e ≠ f ∧ ∃ I : Finset X, I.card = 3 ∧ a ∈ I ∧
      ∀ x ∈ I, L.P e f x ∉ I ∧ L.M e f x ∉ I :=
  L.independent_three cols rows a

example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 8) (reg : (F.mixedTeam O).card = 0)
    {a : V} (ha : a ∈ O) :
    ∃ B : Finset V, B.card = 7 ∧ (F.collisions B).card = 6 ∧ (B \ O).card = 2 ∧ a ∉ B :=
  F.regular_six nv nc size reg ha

#print SixCandidateBase
#print SixCandidateTest
#print OneSevenStage
#print OneSevenBounds
#print OneSevenTest

#print axioms WildFour.Factorization.nine_average
#print axioms WildFour.Factorization.nine_cover
#print axioms WildFour.Factorization.nine_spoke_family
#print axioms WildFour.Factorization.nine_regular
#print axioms WildFour.Factorization.six_spoke_rule
#print axioms WildFour.Factorization.winner_of_six_candidates
#print axioms WildFour.Factorization.winner_of_weight_six
#print axioms WildFour.Factorization.many_at_weight_six
#print axioms WildFour.Factorization.one_seven_rows
#print axioms WildFour.Factorization.one_seven
#print axioms WildFour.Factorization.regular_rows
#print axioms WildFour.Factorization.regular_graph
#print axioms WildFour.Factorization.regular_weight
#print axioms WildFour.Factorization.regular_zero
#print axioms WildFour.Factorization.regular_block
#print axioms WildFour.Factorization.regular_two
#print axioms WildFour.Factorization.LatinPairs.independent_three
#print axioms WildFour.Factorization.regular_six
#print axioms WildFour.Factorization.winner_of_eight
#print axioms WildFour.Factorization.nine_winning_deletions
LEAN
fi

if (( ${#ten[@]} )); then
    cat >> Audit.lean <<'LEAN'
-- Four earlier inputs and three new searches, all explicit.
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5)
    (one : F.TenOneSevenTest) (two : F.TenTwoSevenTest) (high : F.TenHighTest)
    {O : Finset V} (size : O.card = 7) : ∃ x ∈ O, F.Winning x :=
  F.winner_of_seven_prescribed nv nc rich rainbow tests six one two high size

example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichThree F.Winning) (rainbow : F.RainbowFour F.Winning)
    (tests : F.SevenTests F.Winning) (six : F.SixCandidateTest 5)
    (one : F.TenOneSevenTest) (two : F.TenTwoSevenTest) (high : F.TenHighTest) :
    ∃ D : Finset V, D.card = 10 ∧ ∀ x ∈ D, F.Winning x :=
  F.ten_winning_deletions nv nc rich rainbow tests six one two high

#print OneSevenPhase
#print OneSevenCover
#print TenOneSevenTest
#print TenTwoSevenStage
#print TenTwoSevenBounds
#print TenTwoSevenTest
#print TenQuota
#print TenHighTest

-- These three theorems are included in the earlier axiom audit.
#check WildFour.Factorization.one_seven
#check WildFour.Factorization.winner_of_eight
#check WildFour.Factorization.nine_winning_deletions
LEAN
    while read -r theorem; do
        printf '#check %s\n#print axioms %s\n' "$theorem" "$theorem"
    done >> Audit.lean <<'THEOREMS'
WildFour.Factorization.one_seven_roles
WildFour.Factorization.one_seven_base
WildFour.Factorization.one_seven_cover
WildFour.Factorization.one_seven_bounds
WildFour.Factorization.initial_weights
WildFour.Factorization.ten_one_seven
WildFour.Factorization.ten_mixed_tight
WildFour.Factorization.ten_five_sum
WildFour.Factorization.ten_pure_six
WildFour.Factorization.ten_start
WildFour.Factorization.ten_average
WildFour.Factorization.ten_full
WildFour.Factorization.ten_triples
WildFour.Factorization.ten_missing
WildFour.Factorization.ten_row_empty
WildFour.Factorization.ten_weight
WildFour.Factorization.ten_spoke_count
WildFour.Factorization.ten_weight_one
WildFour.Factorization.ten_completed
WildFour.Factorization.ten_weight_two
WildFour.Factorization.ten_row_sum
WildFour.Factorization.ten_empty_pair
WildFour.Factorization.marked_sum
WildFour.Factorization.ten_quota
WildFour.Factorization.ten_high
WildFour.Factorization.ten_heavy
WildFour.Factorization.ten_row
WildFour.Factorization.ten_row_none
WildFour.Factorization.ten_empty_mate
WildFour.Factorization.ten_empty_rows
WildFour.Factorization.ten_rows
WildFour.Factorization.regular_form
WildFour.Factorization.LatinPairs.independent_four
WildFour.Factorization.ten_rows_impossible
WildFour.Factorization.winner_of_seven_prescribed
WildFour.Factorization.ten_winning_deletions
THEOREMS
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
leanchecker -v "${base[@]}" "${modules[@]}" "${nine[@]}" "${ten[@]}"
