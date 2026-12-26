#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_teams.sh
# Add --four-mixed to include the five-inside, six-across reduction.
# The full price calculation is separate. See four-mixed.md.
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
modules=(WildTeamsPartition WildTeamsCounts WildTeamsAnchor WildTeamsTable WildTeamsPure
         WildTeamsSeven WildTeamsLabels WildTeamsChoice WildTeamsFallback WildTeamsCharge WildTeamsSix)

target=WildTeamsSix
expected=54
if [[ $# == 1 && $1 == --four-mixed ]]; then
    modules+=(WildMixedRow WildMixedData WildMixedAnchor WildMixedCode WildMixedPrice WildMixedWin)
    target=WildMixedWin
    expected=74
elif [[ $# != 0 ]]; then
    echo "Usage: $0 [--four-mixed]" >&2
    exit 2
fi

# Replay the finite search and compare the 23 row maxima to the Lean constants.
c++ -std=c++20 -O3 "$here/two-teams.cpp" -o two-teams
./two-teams | tee rows.txt
lean --version | grep -F 'version 4.35.0,'
for module in "${base[@]}" "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

printf 'import %s\n' "$target" > Audit.lean
cat >> Audit.lean <<'LEAN'
open WildFour.Factorization Finset
variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
  (F : WildFour.Factorization V C)
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15) (R : Finset V)
    (prior : F.FewMixedWins) (tables : F.TeamTables 6) (sz : R.card = 8)
    (many : 7 ≤ (F.acrossTeam R).card) (z : V) : F.Winning z :=
  seven_across nv nc prior tables sz many z
example (nv : Fintype.card V = 16) (R : Finset V) (tables : F.TeamTables 6)
    (h : F.FourMixed R 6) (z : V) :
    ∃ D : Finset (Finset (Finset V)), 44 ≤ D.card ∧ ∀ P ∈ D, F.Surviving z P :=
  seven_across_layouts nv tables h z
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15) (R : Finset V)
    (prior : F.FewMixedWins) (tables : F.TeamTables 2) (sz : R.card = 8)
    (many : 6 ≤ (F.insideTeam R).card) (z : V) : F.Winning z :=
  six_inside nv nc prior tables sz many z
example (nv : Fintype.card V = 16) (R : Finset V) (tables : F.TeamTables 2)
    (h : F.FourMixed R 2) (z : V) :
    ∃ D : Finset (Finset (Finset V)), 26 ≤ D.card ∧ ∀ P ∈ D, F.Surviving z P :=
  six_inside_layouts nv tables h z
example (nv : Fintype.card V = 16) (z : V) (P : Finset (Finset V))
    (good : F.Surviving z P) : F.Winning z :=
  F.winning_of_surviving nv good
#check team_cases
#check across_anchors
#check inside_anchor
#check TeamTable.survivors
LEAN

if [[ $target == WildMixedWin ]]; then
    cat >> Audit.lean <<'LEAN'
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15) (R : Finset V)
    (prior : F.FewMixedWins) (across : F.TeamTables 6) (inside : F.TeamTables 2)
    (test : PriceTest) (select : MixedRow.Selection V C test) (prices : F.MixedPrices test)
    (sz : R.card = 8) (many : 11 ≤ (F.insideTeam R).card + (F.acrossTeam R).card)
    (z : V) : F.Winning z := eleven_regular nv nc prior across inside select prices sz many z
example (nv : Fintype.card V = 16) (nc : Fintype.card C = 15) (R : Finset V)
    (prior : F.FewMixedWins) (across : F.TeamTables 6) (inside : F.TeamTables 2)
    (test : PriceTest) (select : MixedRow.Selection V C test) (prices : F.MixedPrices test)
    (sz : R.card = 8) (few : (F.mixedTeam R).card ≤ 4)
    (z : V) : F.Winning z := at_most_four_mixed nv nc prior across inside select prices sz few z
example (nv : Fintype.card V = 16) (R : Finset V) (h : F.MiddleTeams R)
    (test : PriceTest) (select : MixedRow.Selection V C test) (prices : F.MixedPrices test)
    (z : V) : F.Winning z := h.winning nv select prices z
example (nv : Fintype.card V = 16) (R : Finset V) (h : F.MiddleTeams R)
    (test : PriceTest) (select : MixedRow.Selection V C test) (prices : F.MixedPrices test)
    (z : V) (hz : z ∈ R) : ∃ a b c P, F.MixedAnchor R z a b c ∧ TeamLayout R z a b c P ∧
      F.Surviving z P := h.survivor nv hz select prices
LEAN
fi

awk '
    NR == 1 { if ($0 != "disjoint matchings 1190672") exit 1; next }
    NF != 5 || $4 < 1 || seen[$1,$2,$3]++ { exit 1 }
    { printf "example : teamCap %d %d %d = %d := by decide +kernel\n", $1, $2, $3, $5 }
    END { if (NR != 24) exit 1 }
' rows.txt >> Audit.lean

for module in "${modules[@]}"; do
    awk '
        /^theorem / { print "#print axioms WildFour.Factorization." $2 }
        /^@\[simp\] theorem / { print "#print axioms WildFour.Factorization." $3 }
    ' "$module.lean" >> Audit.lean
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq "$expected"
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical\.choice, )?Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq "$expected"
leanchecker -v "${base[@]}" "${modules[@]}"
