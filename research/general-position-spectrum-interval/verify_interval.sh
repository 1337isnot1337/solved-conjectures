#!/usr/bin/env bash
# From the repository's lean directory, run
# lake env bash ../research/general-position-spectrum-interval/verify_interval.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1

modules=(GPProfiles GPPaths GPClones GPJoins GPGeodesics GPShortJoins GPLongJoins GPValueTwo GPTraceable GPBipartite GPWeightedOrder GPTop GPBridges)
cat > Audit.lean <<'LEAN'
import GPGeodesics
import GPValueTwo
import GPTraceable
import GPBipartite
import GPTop
import GPBridges

open GPInterval Finset
variable {V : Type*} [Fintype V]

example {ι : Type*} (p : V → ι) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k,
      (∃ D, Orients (fun u v => p u ≠ p v) D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b :=
  multipartite_spectrum p

variable [DecidableEq V] (U : Arcs V) (X : Finset V)
  (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
  (adj : ∀ u ∈ X, ∀ v, U u v ↔ v ∉ X)
include sym loopless adj

example (size : 2 ≤ X.card)
    (cases : HasPath U univ ∨ (univ \ X).card + 1 < X.card) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k, (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b :=
  join_spectrum U X sym loopless adj size cases

example (size : (univ \ X).card ≤ X.card + 1) :
    ∃ a b : ℕ, a ≤ b ∧ ∀ k, (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ b :=
  large_join_spectrum U X sym loopless adj size

example (size : 2 ≤ X.card) (path : HasPath U univ) (k : ℕ) :
    (∃ D, Orients U D ∧ score D = k) ↔ 2 ≤ k ∧ k ≤ X.card + cap U (univ \ X) :=
  traceable_spectrum U X ⟨sym,adj⟩ loopless size path k

omit adj in
example (P : Finset V) (path : HasPath U P) (t : ℕ)
    (lo : cap U (univ \ P) < t) (hi : t + 1 ≤ cap U univ) :
    ∃ H, Orients U H ∧ (score H = t ∨ score H = t + 1) :=
  Track.path_no_consecutive U sym loopless P path t lo hi

omit adj in
example (path : HasPath U univ) (size : 2 ≤ Fintype.card V) :
    (∀ D, Orients U D → 2 ≤ score D ∧ score D ≤ cap U univ) ∧
    (∃ D, Orients U D ∧ score D = 2) ∧
    (∃ D, Orients U D ∧ score D = cap U univ) ∧
    ∀ t : ℕ, 2 ≤ t → t + 1 ≤ cap U univ →
      ∃ D, Orients U D ∧ (score D = t ∨ score D = t + 1) :=
  Track.traceable_no_consecutive U sym loopless path size

omit adj in
example (path : HasPath U univ) (size : 3 ≤ Fintype.card V) :
    ∃ D, Orients U D ∧ score D = 3 :=
  Bip.three U sym loopless path size

omit adj loopless in
example (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v)
    (path : HasPath U univ) (size : 2 ≤ Fintype.card V) (k : ℕ) :
    (∃ D, Orients U D ∧ score D = k) ↔ 2 ≤ k ∧ k ≤ Fintype.card V :=
  Bip.traceable_bipartite_spectrum U sym part bip path size k

omit adj loopless in
example (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v)
    (path : HasPath U univ) : Interval U :=
  Bip.traceable_bipartite_interval U sym part bip path

omit loopless in
example (pos : 1 ≤ (univ \ X).card) (big : (univ \ X).card + 1 < X.card) :
    (∃ D, Orients U D ∧ score D = 2) ↔
      X.card = 4 ∧ (univ \ X).card = 2 ∧ ∀ a ∉ X, ∀ b ∉ X, ¬ U a b :=
  Two.large_join_two U X ⟨sym,adj⟩ pos big

omit sym loopless adj in
example {ι : Type*} [DecidableEq ι] (p : V → ι) (i : ι)
    (part : ∀ v, v ∈ X ↔ p v = i)
    (largest : ∀ j, (univ.filter (fun v => p v = j)).card ≤ X.card)
    (pos : 1 ≤ (univ \ X).card) :
    (∀ k, 2 ≤ k → k ≤ Fintype.card V → ∃ D, Orients (fun a b => p a ≠ p b) D ∧ score D = k) ↔
      X.card ≤ (univ \ X).card + 1 ∨
        (X.card = 4 ∧ (univ \ X).card = 2 ∧ ∀ a ∉ X, ∀ b ∉ X, p a = p b) :=
  Two.multipartite_full p i X part largest pos
omit adj in
example [Nonempty V] :
    (∃ D, Orients U D ∧ score D = cap U univ - 1) ↔
      ∃ x y z : V, y ≠ z ∧ U x y ∧ U x z :=
  Rank.penultimate_iff U sym loopless

omit adj in
example (path : HasPath U univ)
    (cut : ∃ A : Set V, ∃ a ∈ A, ∃ b ∉ A, U a b ∧
      ∀ x ∈ A, ∀ y ∉ A, U x y → x = a ∧ y = b) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  Rank.traceable_bridge_spectrum U sym loopless path cut t

omit adj in
example (path : HasPath U univ) (leaf : ∃ q p, ∀ v, U q v ↔ v = p) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  Rank.traceable_leaf_spectrum U sym loopless path leaf t
LEAN
lean --version | grep -F 'version 4.35.0,'
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
    case "$module" in
        GPShortJoins|GPLongJoins|GPValueTwo) prefix=GPInterval.Two ;;
        *) prefix=GPInterval ;;
    esac
    awk -v ns="$prefix" '/^namespace GPInterval\./ {ns=$2} /^theorem / {print "#print axioms " ns "." $2}' "$module.lean" >> Audit.lean
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 127
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical\.choice, )?Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 127
echo 'Checked fourteen conclusions and 127 axiom reports.'
leanchecker -v "${modules[@]}"
