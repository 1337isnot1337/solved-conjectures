import Conjectures.LogBasisChain
import Conjectures.Erdos66Limit
import Mathlib.Algebra.BigOperators.Intervals

/-!
Chengyi Fang's experiments can all use the same digit library and timing.
Delay the k-th accuracy schedule past k, so its failure budget is geometric
in k as well as in the stage index.
-/

namespace LogBasis
open Finset Erdos66 Erdos66.Grid Erdos66.Experiment Filter Real
open scoped Classical Topology
noncomputable section

variable {B : ℕ → ℕ} {A : Library}

theorem slower {c d : ℝ} (h : c ≤ d) (ht : Timing d B) : Timing c B := by
  intro k L hL
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ht k L hL
  refine ⟨h₁, h₂, le_trans ?_ h₃, h₄⟩
  unfold Digit.threshold
  exact max_le_max (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show Digit.Scale.rate c ≤ Digit.Scale.rate d by unfold Digit.Scale.rate; linarith)
    (by norm_num)) (sq_nonneg _)) le_rfl

theorem parameter {c d : ℝ} (h : c ≤ d) (v : V) : p c B A v ≤ p d B A v := by
  unfold p Digit.sample Digit.rate weight
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) ?_
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h ?_) (by positivity)
    exact Real.log_nonneg ((show (1:ℝ) ≤ 2 by norm_num).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  · unfold Digit.Tile.density
    positivity

private theorem budget {J N k : ℕ} (hk : k < J) :
    (∑ j ∈ Ico J N, (1/4:ℝ) * (1/2)^j) ≤ (1/4:ℝ) * (1/2)^k := by
  rw [← mul_sum, Finset.sum_Ico_eq_sum_range]
  simp only [pow_add, ← mul_sum]
  have hb := sum_geometric_two_le (N-J)
  have hp : (1/2:ℝ)^J ≤ (1/2:ℝ)^(k+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  rw [pow_succ] at hp
  linarith

private theorem schedules {c : ℝ} (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (k : ℕ) :
    ∃ e : ℕ → ℝ, ∃ J : ℕ, Tendsto e atTop (𝓝 0) ∧
      ∀ N, eventMass (S B (N+1)).powerset (bernoulliWeight (S B (N+1)) (p c B A))
        (fun C => ∃ j ∈ Ico J N, ¬StageGood c (X B) (selected B A C) j (e j)) ≤
        (1/4:ℝ) * (1/2)^k := by
  have hf := far hc ht hA
  obtain ⟨a, ha, hh⟩ := choose_slow (fun i : ℕ =>
    all_errors hc ht hA hf (show 0 < (1:ℝ) / (i+1:ℝ) by positivity))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hh
  refine ⟨fun j => (1:ℝ) / (a j + 1:ℝ), max J (k+1),
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ha, ?_⟩
  intro N
  have hw := (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg
  refine (eventMass_union_bound hw (Ico (max J (k+1)) N) (fun j C =>
    ¬ StageGood c (X B) (selected B A C) j (1/((a j:ℝ)+1)))).trans ?_
  refine (sum_le_sum ?_).trans (budget (le_max_right _ (k+1)))
  intro j hj
  exact hJ j ((le_max_left _ _).trans (mem_Ico.mp hj).1) N (mem_Ico.mp hj).2

theorem finite {up : Bool} (c : ℕ → ℝ) (hpos : ∀ k, 0 < c k)
    (hdir : ∀ k, Along up (c k) (c (k+1)))
    (ht : ∀ k, Timing (c k) B) (hA : Prepared B A) :
    ∃ (e : ℕ → ℕ → ℝ) (J : ℕ → ℕ), (∀ k, Tendsto (e k) atTop (𝓝 0)) ∧
      ∀ N : ℕ, ∃ T : ℕ → Set ℕ, (∀ k, ∀ x ∈ T k, 0 < x) ∧
        (∀ k ≤ N, ∀ j ∈ Ico (J k) N, StageGood (c k) (X B) (T k) j (e k j)) ∧
        ∀ k < N, Along up (T k) (T (k+1)) := by
  choose e J he hj using fun k => schedules (hpos k) (ht k) hA k
  refine ⟨e, J, he, ?_⟩
  intro N
  have hd : ∀ k, ∀ v ∈ S B (N+1), Along up (p (c k) B A v) (p (c (k+1)) B A v) := by
    intro k v _
    cases up <;> exact parameter (hdir k) v
  obtain ⟨z, hz, hs⟩ := chain (S B (N+1)) (fun k => p (c k) B A)
    (fun k => prob (hpos k) (ht k) hA (N+1)) hd
    (fun k C => ∃ j ∈ Ico (J k) N, ¬StageGood (c k) (X B) (selected B A C) j (e k j))
    (fun k => hj k N) N
  refine ⟨fun k => selected B A (z k), ?_, ?_, ?_⟩
  · rintro k x ⟨i, hi, _⟩
    exact (X_pos B i).trans_le hi
  · intro k hk j hmem
    exact Classical.byContradiction fun hn => hz k hk ⟨j, hmem, hn⟩
  intro k hk
  have hm : Monotone (selected B A) := by
    rintro C D h x ⟨i, h₁, h₂, h₃, h₄⟩
    exact ⟨i, h₁, h₂, h₃, h h₄⟩
  cases up <;> exact hm (hs k hk)

end
end LogBasis
