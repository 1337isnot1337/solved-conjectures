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

modules=(GPProfiles GPPaths GPClones GPJoins GPGeodesics GPShortJoins GPLongJoins GPValueTwo GPTraceable GPBipartite GPWeightedOrder GPTop GPBridges GPSuffixScores GPPathOrder GPTwoCliques GPComparability
         GPBounded GPShortChords GPDoubleStar GPNoOdd GPTriangleBand GPAnticomplete GPAnticompleteSmall GPAnticompleteCuts
         GPExtraClique GPSinkGlueDefs GPInducedSide GPSinkGlue GPExtraCliqueCut GPCliqueCut GPCutVertex)
cat > Audit.lean <<'LEAN'
import GPGeodesics
import GPValueTwo
import GPTraceable
import GPBipartite
import GPTop
import GPBridges
import GPComparability
import GPBounded
import GPNoOdd
import GPTriangleBand
import GPAnticompleteCuts
import GPCutVertex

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
omit adj in
example (H : Finset V) (path : HasPath U (univ \ H))
    {a b c d e f : V} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c)
    (hd : d ∈ H) (he : e ∈ H) (hf : f ∈ H)
    (de : U d e) (ef : U e f) (df : d ≠ f) (gap : ¬ U d f)
    (sep : ∀ u ∈ H, (u = a ∨ u = b ∨ u = c ∨ U u a ∨ U u b ∨ U u c) →
      ¬ (u = d ∨ u = e ∨ u = f ∨ U u d ∨ U u e ∨ U u f)) :
    ∃ D, Orients U D ∧ score D = cap U H :=
  Rank.separated_score U sym loopless H path ha hb hc ab bc ac no hd he hf de ef df gap sep rfl

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (H : Finset V)
    (suffix : ∀ x, x ∈ H ↔ Fintype.card V - H.card ≤ r x)
    (comparable : ∃ D, Orients U D ∧ TransitiveOn D H)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ H.card) :
    ∃ E, Orients U E ∧ score E = t :=
  Rank.suffix_comparability_band U sym loopless ord H suffix comparable t lo hi

omit adj in
example (path : HasPath U univ)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ min 4 (Fintype.card V)) :
    ∃ D, Orients U D ∧ score D = t :=
  Rank.traceable_through_four U sym loopless path t lo hi

omit adj in
example (path : HasPath U univ) (comparable : ∃ D, Orients U D ∧ TransitiveOn D univ)
    (size : 2 ≤ Fintype.card V) (t : ℕ) :
    (∃ E, Orients U E ∧ score E = t) ↔ 2 ≤ t ∧ t ≤ Fintype.card V :=
  Rank.traceable_comparability_spectrum U sym loopless path comparable size t
open scoped Classical in
omit adj in
example (path : HasPath U univ) (Δ : ℕ)
    (low : 2 ≤ Δ) (deg : ∀ x, (univ.filter (U x)).card ≤ Δ)
    (t : ℕ) (large : 3 * Δ^3 - 4 * Δ^2 + 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ E, Orients U E ∧ score E = t :=
  Rank.bounded_degree U sym loopless path Δ low deg t large hi

omit adj in
example (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (path : HasPath U univ) (size : 2 ≤ Fintype.card V) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  Rank.traceable_odd_girth_spectrum U sym loopless tri five path size t

omit adj in
example (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (path : HasPath U univ) : Interval U :=
  Rank.traceable_odd_girth_interval U sym loopless tri five path

omit adj in
example (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (path : HasPath U univ) (t : ℕ) (lo : 2 * (Fintype.card V - cap U univ) + 6 ≤ t)
    (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t :=
  Rank.triangle_high_band U sym loopless tri path t lo hi

open GPInterval.Rank

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (i j : ℕ)
    (li : 3 ≤ i) (lj : 3 ≤ j) (span : i + j ≤ Fintype.card V)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (left : ContainsP3 U (front r 3)) (right : ContainsP3 U (front (reverseRank r) 3))
    (t : ℕ) (lo : 2 ≤ t)
    (hi : t ≤ cap U (front r i) + cap U (front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = t :=
  anticomplete_scores U sym loopless ord i j li lj span sep left right t lo hi

omit adj in
example {r : V → ℕ} (ord : PathOrder U univ r) (i j : ℕ)
    (li : 3 ≤ i) (lj : 3 ≤ j) (span : i + j ≤ Fintype.card V)
    (short : Fintype.card V ≤ i + j + 2)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (left : ContainsP3 U (front r 3)) (right : ContainsP3 U (front (reverseRank r) 3))
    (t : ℕ) : (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  anticomplete_spectrum U sym loopless ord i j li lj span short sep left right t

omit adj in
example (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (path : HasPath U univ) (cut : ∃ z, DisconnectedOn U (univ.erase z)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  triangle_cut_vertex_spectrum U sym loopless tri path cut t

omit adj in
example {r : V → ℕ} (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U univ r) (z w : V) (next : r z + 1 = r w)
    (cut : DisconnectedOn U ((univ.erase z).erase w)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  triangle_cut_pair_spectrum U sym loopless tri ord z w next cut t

omit adj in
example (path : HasPath U univ)
    (cut : ∃ z, DisconnectedOn U (univ.erase z)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ :=
  cut_vertex_spectrum U sym loopless path cut t

omit adj in
example (path : HasPath U univ)
    (cut : ∃ z, DisconnectedOn U (univ.erase z)) : Interval U :=
  cut_vertex_interval U sym loopless path cut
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
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 178
lean -j1 -M2200 -DwarningAsError=true Audit.lean | tee audit.txt
allowed='does not depend on any axioms$|depends on axioms: \[propext(, (Classical\.choice, )?Quot\.sound)?\]$'
test "$(grep -Ec "$allowed" audit.txt)" -eq 178
echo 'Checked twenty-eight conclusions and 178 axiom reports.'
leanchecker -v "${modules[@]}"
