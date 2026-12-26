#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_teams.sh
# The C++ computation and three-exception theorem remain external inputs.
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

# Replay the finite search and compare the 23 row maxima to the Lean constants.
c++ -std=c++20 -O3 "$here/two-teams.cpp" -o two-teams
./two-teams | tee rows.txt
lean --version | grep -F 'version 4.35.0,'
for module in "${base[@]}" "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildTeamsSix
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
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 54
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical\.choice, )?Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 54
leanchecker -v "${base[@]}" "${modules[@]}"
