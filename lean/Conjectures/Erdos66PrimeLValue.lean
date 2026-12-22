module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/PrimeLValue.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66PrimeDirichlet

/-! Partial summation at real part one, using continuity from the right. -/

@[expose] public section
noncomputable section
open Finset Filter Real DirichletCharacter
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem weighted_log_bound (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / n‖ ≤ 2 * (q:ℝ) := by
  let f := fun n : ℕ ↦ (1 + log n) / (n:ℝ)
  have hm : ∀ n > 0, f (n+1) ≤ f n := by
    intro n hn
    have hp : 0 < (n : ℝ) := by positivity
    have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [log_div (by positivity) hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h
    simp only [f, Nat.cast_add, Nat.cast_one]
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith [log_nonneg h1]
  have h₁ := dirichlet_bound (f := f) hχ (Nat.zero_le N)
    (fun n hn ↦ div_nonneg (add_nonneg zero_le_one
      (log_nonneg (by exact_mod_cast hn : 1 ≤ (n:ℝ)))) (Nat.cast_nonneg _)) hm
  have h₂ := dirichlet_bound hχ (Nat.zero_le N) (f := fun n ↦ (n:ℝ)⁻¹)
    (fun n _ ↦ by positivity) (fun n hn ↦ by
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ n))
  refine le_trans ?_ ((norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_)))
  · refine le_of_eq (congrArg norm ?_)
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    simp only [f, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_mul_inv]
    ring
  · simp [f, two_mul]

def partialL (χ : DirichletCharacter ℂ q) (a : ℕ) (σ : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 a, χ n * (((n:ℝ)^σ)⁻¹ : ℝ)

omit [NeZero q] in
theorem partialL_continuous (χ : DirichletCharacter ℂ q) (a : ℕ) :
    Continuous (partialL χ a) := by
  unfold partialL
  refine continuous_finsetSum _ fun n hn ↦ ?_
  have h := (mem_Ioc.mp hn).1
  apply continuous_const.mul
  apply Complex.continuous_ofReal.comp
  exact ((continuous_const (y := (n:ℝ))).rpow continuous_id
    (fun _ ↦ Or.inl (by positivity))).inv₀ (fun _ ↦ by positivity)

theorem partialL_tendsto (χ : DirichletCharacter ℂ q) {σ : ℝ} (hs : 1 < σ) :
    Tendsto (fun a ↦ partialL χ a σ) atTop (𝓝 (LFunction χ σ)) := by
  have h : 1 < (σ : ℂ).re := by simpa
  rw [LFunction_eq_LSeries χ h]
  have hsum := (χ.LSeriesSummable_of_one_lt_re h).LSeriesHasSum
  have ht := (show HasSum _ _ from hsum).tendsto_sum_nat
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr fun a ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons,
    LSeries.term_zero, zero_add]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [LSeries.term_of_ne_zero (mem_Ioc.mp hn).1.ne', Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, div_eq_mul_inv]

theorem partialL_tail (hχ : χ ≠ 1) (a : ℕ) {σ : ℝ} (hs : 1 < σ) :
    ‖LFunction χ σ - partialL χ a σ‖ ≤ (q:ℝ) / (↑a + 1) := by
  apply le_of_tendsto ((partialL_tendsto χ hs).sub_const (partialL χ a σ)).norm
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [partialL, partialL, ← sum_Ioc_consecutive _ (Nat.zero_le a) hb, add_sub_cancel_left]
  have hm : ∀ n > a, (((n+1:ℕ):ℝ)^σ)⁻¹ ≤ ((n:ℝ)^σ)⁻¹ := by
    intro n hn
    have hn' : 0 < n := by omega
    exact inv_anti₀ (by positivity) (rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_succ n) (zero_le_one.trans hs.le))
  apply (dirichlet_bound hχ hb (f := fun n ↦ ((n:ℝ)^σ)⁻¹) (fun n _ ↦ by positivity) hm).trans
  rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply inv_anti₀ (by positivity)
  simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ (a:ℝ)+1 by simp) hs.le

theorem L_one_tail (hχ : χ ≠ 1) (a : ℕ) :
    ‖LFunction χ 1 - ∑ n ∈ Ioc 0 a, χ n / (n:ℂ)‖ ≤ (q:ℝ) / (↑a + 1) := by
  have h : Continuous (fun σ : ℝ ↦ ‖LFunction χ σ - partialL χ a σ‖) :=
    (((differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal).sub
      (partialL_continuous χ a)).norm
  have he := le_of_tendsto (h.continuousAt (x := (1:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ))))
    (eventually_mem_nhdsWithin.mono fun _ hu ↦ partialL_tail hχ a (Set.mem_Ioi.mp hu))
  simpa only [partialL, rpow_one, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_one, div_eq_mul_inv] using he

end Erdos66.Progression
