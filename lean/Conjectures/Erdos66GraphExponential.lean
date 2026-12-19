module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GraphExponential.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GraphBlocks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exponential bounds for the exceptional events in §§6–7. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω I : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {J : Finset I} {S : I → Finset V}

/-- Discarding the factorial is sufficient at the scales used here. -/
theorem power_factorial_le_exp {m R : ℝ} (hm : 0 ≤ m) (hr : m ≤ exp (-R)) (k : ℕ) :
    m ^ k / (k.factorial : ℝ) ≤ exp (-(k : ℝ) * R) := by
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos k)
  rw [neg_mul, ← mul_neg, exp_nat_mul]
  exact (div_le_self (pow_nonneg hm _) hfac).trans (pow_le_pow_left₀ hm hr k)

theorem graph_tail_le_exp {m Δ R : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ Δ)
    (hm' : m ≤ exp (-R)) (hd' : Δ ≤ exp (-R)) (t : ℕ) :
    (m ^ (t+1) + 2 * m * Δ ^ t) / ((t+1).factorial : ℝ) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) := by
  have hfac : (1 : ℝ) ≤ ((t+1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (t+1))
  rw [neg_mul, ← mul_neg, exp_nat_mul]
  refine (div_le_self (by positivity) hfac).trans ?_
  calc
    _ ≤ exp (-R) ^ (t+1) + 2 * exp (-R) * exp (-R) ^ t :=
      add_le_add (pow_le_pow_left₀ hm hm' _)
        (mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num))
          (pow_le_pow_left₀ hd hd' _) (pow_nonneg hd _) (by positivity))
    _ = _ := by rw [pow_succ]; ring

theorem SelectionLaw.many_edges_exp (law : SelectionLaw s w chosen U p)
    {G : Finset (Finset V)} (h : TwoGraph G U) {R : ℝ}
    (hm : graphMean G p ≤ exp (-R)) (hd : ∀ v ∈ U, neighborMass G p v ≤ exp (-R)) (t : ℕ) :
    eventMass s w (fun ω ↦ 2 * (t+1)^2 ≤ (presentEdges G (chosen ω)).card) ≤
      3 * exp (-(↑(t+1 : ℕ) : ℝ) * R) :=
  (law.many_edges_le h hd t).trans
    (graph_tail_le_exp (law.graphMean_nonneg h) (exp_pos _).le hm le_rfl t)

theorem SelectionLaw.many_selected_exp (law : SelectionLaw s w chosen U p)
    {T : Finset V} (hT : T ⊆ U) {R : ℝ} (hm : (∑ v ∈ T, p v) ≤ exp (-R)) (t : ℕ) :
    eventMass s w (fun ω ↦ t ≤ (T ∩ chosen ω).card) ≤ exp (-(t : ℝ) * R) :=
  (law.many_selected hT t).trans
    (power_factorial_le_exp (sum_nonneg fun v hv ↦ law.prob_nonneg v (hT hv)) hm t)

/-- The only independence between columns is that their vertex sets are disjoint.
No independence is required between different targets or carries. -/
theorem column_truncation_tail (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {G : I → Finset (Finset V)} (hg : ∀ i ∈ J, TwoGraph (G i) (S i))
    {b : I → Finset V → ℝ} {B R R' : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i ∈ J, ∀ e ∈ G i, b i e ≤ B)
    (hμ : ∀ i ∈ J, graphMean (G i) p ≤ exp (-R))
    (hΔ : ∀ i ∈ J, ∀ v ∈ U, neighborMass (G i) p v ≤ exp (-R))
    (hm : (∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * exp (-R))) ≤ exp (-R'))
    (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) <
        (∑ i ∈ J, graphWeight (G i) C (b i)) - ∑ i ∈ J, singleHit (G i) (b i) C) ≤
      exp (-(k : ℝ) * R') + (J.card : ℝ) * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) := by
  let E := fun C ↦ k ≤ (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)).card
  let F := fun i C ↦ 2 * (t+1)^2 ≤ (presentEdges (G i) C).card
  have law := bernoulli_law U p hp
  have hm0 : 0 ≤ ∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * exp (-R)) := by
    refine sum_nonneg fun i hi ↦ ?_
    have h' := law.graphMean_nonneg ((hg i hi).enlarge (hs i hi))
    positivity
  calc
    _ ≤ eventMass U.powerset (bernoulliWeight U p) (fun C ↦ E C ∨ ∃ i ∈ J, F i C) := by
      refine eventMass_mono law.nonneg fun C _ h ↦ ?_
      by_contra! hno
      exact not_lt_of_ge (column_truncation_cost hB hb C (lt_of_not_ge hno.1).le
        (fun i hi ↦ (lt_of_not_ge (hno.2 i hi)).le)) h
    _ ≤ _ := eventMass_or law.nonneg E _
    _ ≤ _ := by
      apply add_le_add
      · exact (many_multiple_columns_le hp hs hd hg hΔ k).trans
          (power_factorial_le_exp hm0 hm k)
      · refine (eventMass_union_bound law.nonneg J F).trans ?_
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun i hi ↦ law.many_edges_exp
          ((hg i hi).enlarge (hs i hi)) (hμ i hi) (hΔ i hi) t

end Erdos66
