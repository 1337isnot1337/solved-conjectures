#!/usr/bin/env bash
# From lean/ run lake env bash ../research/letac-unfair-dice/verify_gap.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
export LEAN_NUM_THREADS=1
check=(lean -j1 -M3000 -s64000 -DwarningAsError=true)
lean --version | grep -F 'version 4.35.0,'

modules=(GapExcess GapSetup GapMatrix GapAdvance GapConclusion GapDice)
for name in "${modules[@]}"; do
    echo "Checking $name"
    cp "$here/$name.lean" .
    "${check[@]}" -o "$name.olean" "$name.lean"
done

cat > Audit.lean <<'LEAN'
import GapDice
open LetacGapExcess
variable (S : Setup)

example (j : ℕ) (hj : S.W j) : S.b j = 1 := S.forced j hj

example (x y i j : ℕ) (hx : S.Label x) (hy : S.Label y)
    (hi : S.W i) (hj : S.W j) (hxy : x < y) : x + i ≠ y + j :=
  S.difference x y i j hx hy hi hj hxy

example (w v g z : ℕ) (hw : S.W w) (hv : S.W v)
    (hg : S.Gap g) (hz : S.Nonconsecutive z) : w + g ≠ v + z :=
  S.translated_disjoint w v g z hw hv hg hz

example (e : ℕ) (he : e ∈ S.D) (he' : 0 < e) :
    S.p < e / Nat.gcd e S.r :=
  S.gcd_bound e he he'

example : ¬ S.Gap (S.r + 1) := S.no_successor_gap

example (hg : S.Gap (S.r + 2)) (x y : ℕ)
    (hx : S.Label x) (hy : S.Label y) (hxt : x < S.t) (hty : S.t < y) :
    (S.p + 1) * S.r ≤ y - x :=
  S.excess_two hg x y hx hy hxt hty

variable (R : Dice)

example (h : R.Uniform) (s : R.Shape) (j : ℕ)
    (hj : j < (R.run s + 1) * R.u 1)
    (hg : Generated {e | ∃ i < R.m, R.u (i + 1) = R.u i + R.u 1 + e} j) :
    R.v + j ∈ R.V ∧ ∀ y ∈ R.V, R.q y ≤ R.q (R.v + j) :=
  R.forced_partner h s j hj hg

example (h : R.Uniform) (s : R.Shape) (i : ℕ) (hi : i < R.m) :
    R.u (i + 1) ≠ R.u i + R.u 1 + 1 :=
  R.no_successor h s i hi

#print axioms LetacGapExcess.no_rational_weight
#print axioms LetacGapExcess.Dice.normalized
LEAN

for name in "${modules[@]}"; do
    ns=LetacGapExcess.Setup
    if [[ $name == GapExcess ]]; then ns=LetacGapExcess; fi
    if [[ $name == GapDice ]]; then ns=LetacGapExcess.Dice; fi
    awk -v ns="$ns" '/^theorem / && $2 != "no_rational_weight" { print "#print axioms " ns "." $2 }
        /^@\[simp\] theorem / { print "#print axioms " ns "." $3 }' \
        "$name.lean" >> Audit.lean
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 47
"${check[@]}" Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical.choice, )?Quot.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 47
echo 'Checked eight conclusions and 47 axiom reports.'
leanchecker -v "${modules[@]}"
