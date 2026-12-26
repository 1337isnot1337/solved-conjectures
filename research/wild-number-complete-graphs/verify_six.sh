#!/usr/bin/env bash
# From lean/ run lake env bash ../research/wild-number-complete-graphs/verify_six.sh
# The finite exclusions and the earlier six-set results are explicit inputs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1

base=(WildFourDefs WildFourMass WildFourBase WildFourLink WildFourBlocks
      WildFourDeficit WildFourRainbow WildFourTen)
modules=(WildFiveCollision WildFiveAverage WildElevenRows WildElevenPair
         WildElevenActive WildElevenSplit WildElevenTriangle WildElevenBound
         WildSix WildSixTen)
lean --version | grep -F 'version 4.35.0,'
for module in "${base[@]}" "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
done

cat > Audit.lean <<'LEAN'
import WildSix
import WildSixTen
open Finset WildFour.Factorization

example {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (F : WildFour.Factorization V C) (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (O : Finset V) (size : O.card = 11) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card ≤ 7 ∧ (F.missing B).card ≤ 1 :=
  F.fourteen_of_eleven nv nc size

example {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (F : WildFour.Factorization V C) (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichSix F.Winning) (tests : F.SevenTests F.Winning) :
    ∃ D : Finset V, D.card = 6 ∧ ∀ x ∈ D, F.Winning x :=
  F.six_winning_deletions nv nc rich tests

example :
    ∃ (F : WildFour.Factorization (Fin 16) (Fin 15)) (O : Finset (Fin 16)),
      O.card = 10 ∧ ∀ B ⊆ O, B.card = 7 → 8 ≤ (F.collisions B).card :=
  ⟨tenExample, tenVertices, ten_card, ten_many_collisions⟩
LEAN

for module in "${modules[@]}"; do
    awk '
        /^namespace WildFour\./ { ns=$2; parent=$2 }
        /^namespace Dense$/ { ns=parent ".Dense" }
        /^end Dense$/ { ns=parent }
        /^theorem / { print "#print axioms " ns "." $2 }
        /^@\[simp\] theorem / { print "#print axioms " ns "." $3 }
    ' "$module.lean" >> Audit.lean
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 78
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical\.choice, )?Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 78
leanchecker -v "${base[@]}" "${modules[@]}"
