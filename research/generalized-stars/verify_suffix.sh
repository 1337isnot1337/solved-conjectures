#!/usr/bin/env bash
# From lean/ with the repository's pinned dependencies available, run
# lake env bash ../research/generalized-stars/verify_suffix.sh
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
modules=(SuffixLoss SuffixEntropy SuffixChain SuffixFibers SuffixSubmodular SuffixSupport SuffixBridge
         SuffixPowers SuffixObstruction SuffixGrowth SuffixLower SuffixCode SuffixScale SuffixBounds)
cd "$work"
export LEAN_PATH="$PWD:${LEAN_PATH:?Run under lake env from lean/}"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.35.0,'
for module in "${modules[@]}"; do
    cp "$here/$module.lean" .
    lean -j1 -M2200 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
lean -j1 -M2200 -DwarningAsError=true --stdin <<'LEAN'
import SuffixBounds
open Finset

-- This check spells out both numerical bounds and every support witness.
-- No separate assumptions on entropy or on a set selection lemma are used.
example {V A : Type*} [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
    (R : Finset (V → A)) (ne : R.Nonempty) (n : ℕ) (size : Fintype.card A ≤ n)
    (q : ℕ × ℕ) (tail : List (ℕ × ℕ)) (hm : q.1 ≤ Fintype.card V)
    (large : let p := min (Fintype.card V - q.1 + 1) q.1
             ((Fintype.card V : ℝ) - p) * Real.log n + p * Real.log q.2 < Real.log R.card)
    (steps : (q :: tail).IsChain fun (a b : ℕ × ℕ) =>
      0 < b.1 ∧ b.1 < a.1 ∧ 0 < b.2 ∧ b.2 ≤ a.2 ∧ a.2 ≤ n ∧
        max (((Fintype.card V : ℝ) - a.1) * Real.log n + a.1 * Real.log a.2)
          (((Fintype.card V : ℝ) - 1) * Real.log n + Real.log a.2 -
            ((a.1 : ℝ) - 1) * (Real.log a.2 - Real.log b.2) / ((a.1 - b.1 : ℕ) : ℝ)) < Real.log R.card) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = univ ∧ ∀ v ∈ q :: tail,
      (l.drop (Fintype.card V - v.1)).length = v.1 ∧
      ∀ i ∈ l.drop (Fintype.card V - v.1), ∃ x ∈ R,
        v.2 < ((R.filter (fun y =>
          ∀ j ∈ (l.take (Fintype.card V - v.1)).toFinset, x j = y j)).image (fun y => y i)).card := by
  have expand (P : Finset V) (x : V → A) :
      Stars.fiber R P x = R.filter (fun y => ∀ j ∈ P, x j = y j) := by
    ext y
    rw [Stars.mem_fiber, mem_filter]
    rfl
  simpa only [expand] using Stars.relation_order R ne n size q tail hm large steps

-- Restate the obstruction in reduction.md using one-based positions.
section
variable (r n : ℕ) (d : ℕ → ℕ)

def obstructs (R : Finset (Fin r → Fin n)) : Prop :=
  ∀ l : List (Fin r), l.Nodup → l.toFinset = univ →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧
    ∃ y, l[j-1]? = some y ∧ ∀ x ∈ R,
      ((R.filter fun z => ∀ w ∈ (l.take i).toFinset, x w = z w).image
        fun z => z y).card ≤ ∏ k ∈ Ico i j, d k

example (R : Finset (Fin r → Fin n)) :
    Stars.Obstructing R d ↔ obstructs r n d R := by
  have expand (P : Finset (Fin r)) (x : Fin r → Fin n) :
      Stars.fiber R P x = R.filter (fun y => ∀ j ∈ P, x j = y j) := by
    ext y
    rw [Stars.mem_fiber, mem_filter]
    rfl
  simp only [Stars.Obstructing, obstructs, Fintype.card_fin, expand, Stars.blockProduct]

variable (a : ℕ) (tail : List ℕ)
  (pos : ∀ k ∈ Ico 1 r, 0 < d k)
  (sorted : (a :: tail).Pairwise (· < ·))
  (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
include pos sorted active

example (R : Finset (Fin r → Fin n)) (small : (∏ k ∈ Ico a r, d k) ≤ n)
    (obs : Stars.Obstructing R d) :
    let p := min (a + 1) (r - a)
    R.card ≤ n ^ (r - p) * (∏ k ∈ Ico a r, d k) ^ p ∨
    (∃ i ∈ a :: tail, R.card ≤ n ^ i * (∏ k ∈ Ico i r, d k) ^ (r - i)) ∨
    ∃ i j, List.IsInfix [i,j] (a :: tail) ∧
      R.card ^ (j - i) * d i ^ (r - i - 1) ≤ (n ^ (r - 1) * ∏ k ∈ Ico i r, d k) ^ (j - i) :=
  Stars.obstruction_bound R r n d a tail (Fintype.card_fin r) (Fintype.card_fin n).le
    pos sorted active small obs

variable (late : r - a ≤ a + 1)
  (growth : ∀ i j, List.IsInfix [i,j] (a :: tail) →
    n ^ (j - i) ≤ d i * (∏ k ∈ Ico i r, d k) ^ (j - i))
include late growth

example (small : (∏ k ∈ Ico a r, d k) ≤ n) :
    (∃ R : Finset (Fin r → Fin n), Stars.Obstructing R d ∧
      n ^ a * (∏ k ∈ Ico a r, d k) ^ (r - a) ≤ (2 * r) ^ a * R.card) ∧
    (∀ S : Finset (Fin r → Fin n), Stars.Obstructing S d →
      S.card ≤ n ^ a * (∏ k ∈ Ico a r, d k) ^ (r - a)) :=
  Stars.relation_bounds r n d a tail pos sorted active late growth small

example (B : Type*) [Field B] [Fintype B] (enough : r ≤ Fintype.card B)
    (eq : n = Fintype.card B * ∏ k ∈ Ico a r, d k) :
    IsGreatest {m : ℕ | ∃ R : Finset (Fin r → Fin n), Stars.Obstructing R d ∧ R.card = m}
      (n ^ a * (∏ k ∈ Ico a r, d k) ^ (r - a)) :=
  Stars.relation_exact r n d a tail pos sorted active late growth B enough eq
end


-- A nontrivial exact example with two consecutive splits.
def degrees (i : ℕ) : ℕ := if i = 3 then 7 else if i = 4 then 2 else 1

example : IsGreatest {m : ℕ | ∃ R : Finset (Fin 7 → Fin 98),
    Stars.Obstructing R degrees ∧ R.card = m} 36156831872 := by
  have q : Stars.blockProduct degrees 3 7 = 14 := by decide +kernel
  have pos (k : ℕ) (_ : k ∈ Ico 1 7) : 0 < degrees k := by
    unfold degrees
    split_ifs <;> decide
  have active (k : ℕ) : k ∈ [3,4] ↔ 1 ≤ k ∧ k < 7 ∧ 1 < degrees k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, degrees]
    split_ifs <;> omega
  have gap (i j : ℕ) (adj : List.IsInfix [i,j] [3,4]) :
      98 ^ (j - i) ≤ degrees i * Stars.blockProduct degrees i 7 ^ (j - i) := by
    have eq := adj.sublist.eq_of_length rfl
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨rfl, rfl⟩ := eq
    rw [q]
    decide
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have th := Stars.relation_exact 7 98 degrees 3 [4] pos (by decide) active (by decide)
    gap (ZMod 7) (by rw [ZMod.card]) (by rw [ZMod.card, q])
  rw [q] at th
  exact th

open Lean
run_cmd do
  for name in [
      ``Stars.suffix_loss, ``Stars.Polymatroid.bound, ``Stars.suffix_bound,
      ``Stars.suffix_step, ``Stars.safe_union, ``Stars.peel,
      ``Stars.safe_piece, ``Stars.frankl_katona, ``Stars.select_exact,
      ``Stars.initial_suffix, ``Stars.suffix_chain, ``Stars.Agree.refl,
      ``Stars.Agree.symm, ``Stars.Agree.trans, ``Stars.Agree.mono,
      ``Stars.mem_fiber, ``Stars.fiber_eq, ``Stars.mass_eq,
      ``Stars.mass_pos, ``Stars.entropy_empty, ``Stars.entropy_submod,
      ``Stars.entropy_support, ``Stars.entropy_single_le, ``Stars.entropy_single,
      ``Stars.entropy_mono, ``Stars.entropy_full, ``Stars.support_of_entropy,
      ``Stars.entropy_polymatroid_le, ``Stars.entropy_polymatroid, ``Stars.relation_order,
      ``Stars.blockProduct_pos, ``Stars.adjacent_product, ``Stars.volume_log_lt,
      ``Stars.power_step, ``Stars.obstruction_bound, ``Stars.first_suffix_bound,
      ``Stars.lower_from_code, ``Stars.polynomial_code, ``Stars.suffix_scale,
      ``Stars.suffix_scale_small, ``Stars.suffix_scale_field, ``Stars.suffix_scale_prime,
      ``Stars.field_relation, ``Stars.suffix_lower_bound, ``Stars.relation_bounds,
      ``Stars.relation_exact] do
    let axs ← collectAxioms name
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"Unexpected axiom {ax} in {name}"
    logInfo m!"{name} uses {axs}"
LEAN
leanchecker -v "${modules[@]}"
