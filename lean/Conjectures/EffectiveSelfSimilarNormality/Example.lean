import Conjectures.EffectiveSelfSimilarNormality.Consequences
import Conjectures.PisotRajchmanNormality.Homogeneous

/-!
# The overlapping example `x ↦ 2x/3`, `x ↦ 1 - x/2`

The probabilities are `9/10` and `1/10`. The pairs `(2 ^ n x, 4 ^ n x)` equidistribute with a power
rate for almost every `x`.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

/-- A polynomial lower bound for the distances to the integers implies condition (3). -/
lemma powerCondition_of_polynomial {m : ℕ} {r : Fin m → ℝ} {B : ℕ} {c D : ℝ} (hc : 0 < c)
    (h : ∀ᶠ q : ℕ in atTop, ∃ i, c * (q : ℝ) ^ (-D) ≤ nrm (q * lens B r i)) : PowerCondition r B := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [h, eventually_pow_mul_exp_le D (c := 1) (s := 1) one_pos one_pos hc,
    eventually_ge_atTop 1] with q ⟨i, hi⟩ h1 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨i, le_trans ?_ hi⟩
  rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  simpa using h1

/-- The probabilities. -/
noncomputable def exP : Fin 2 → ℝ := ![9 / 10, 1 / 10]

/-- The slopes. -/
noncomputable def exR : Fin 2 → ℝ := ![2 / 3, -(1 / 2)]

/-- The translations. -/
def exT : Fin 2 → ℝ := ![0, 1]

lemma exWeights : Weights exP :=
  ⟨fun j => by fin_cases j <;> norm_num [exP], by norm_num [exP, Fin.sum_univ_two]⟩

/-- The invariant probability of the example exists. -/
theorem exists_example : ∃ μ, IsSelfSimilar μ exP exR exT :=
  ⟨_, isSelfSimilar_map_pt exT exWeights (fun j => by fin_cases j <;> norm_num [exR])
    fun j => by fin_cases j <;> norm_num [exR, abs_lt]⟩

lemma example_null {μ : Measure ℝ} (h : IsSelfSimilar μ exP exR exT) : NullSingletonClass μ := by
  refine nullSingletonClass_of_ne h ⟨fun _ => 0, fun _ => 1, fun e => ?_⟩
  have h0 := pt_eq (t := exT) h.contracting (fun _ => 0) 1
  have h1 := pt_eq (t := exT) h.contracting (fun _ => 1) 1
  rw [← e] at h1
  simp only [PisotRajchmanNormality.trans, scale, range_one, sum_singleton, range_zero, prod_empty,
    prod_singleton] at h0 h1
  norm_num [exR, exT] at h0 h1
  linarith

/-- The distance of `q log_2 (3/2)` to the integers is at least `3 ^ (-q) / 4`. -/
lemma le_nrm_example {q : ℕ} (hq : 1 ≤ q) : 1 / (4 * 3 ^ q) ≤ nrm (q * lens (2 : ℕ) exR 0) := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ha : lens (2 : ℕ) exR 0 = Real.log (3 / 2) / Real.log 2 := by
    simp only [lens, exR, Matrix.cons_val_zero, Real.logb]
    rw [abs_of_pos (by norm_num), show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
    push_cast; ring
  rw [ha]
  set a := Real.log (3 / 2) / Real.log 2 with hadef
  have ha0 : 0 < a := div_pos (Real.log_pos (by norm_num)) h2
  set n := round ((q : ℝ) * a) with hn
  set u := (q : ℝ) * a - n with hu
  have hu1 : |u| ≤ 1 / 2 := abs_sub_round _
  have hn0 : 0 ≤ n := by
    by_contra hneg
    have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have h4 : 0 ≤ (q : ℝ) * a := by positivity
    have := (abs_le.1 hu1).2
    linarith
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn0
  -- the exponential form
  have h3 : (3 : ℝ) ^ q = 2 ^ (q + k) * Real.exp (u * Real.log 2) := by
    have e1 : u * Real.log 2 = q * Real.log (3 / 2) - k * Real.log 2 := by
      rw [hu, hadef, hk]; push_cast; field_simp
    rw [e1, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num), pow_add, div_pow]
    field_simp
  have hne : (3 : ℤ) ^ q ≠ 2 ^ (q + k) := by
    intro h
    have h5 : Odd ((3 : ℤ) ^ q) := Odd.pow (by decide)
    rw [h] at h5
    exact (Int.not_odd_iff_even.2 ((even_two).pow_of_ne_zero (by omega))) h5
  have h1 : (1 : ℝ) ≤ |(3 : ℝ) ^ q - 2 ^ (q + k)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
  have hl1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hw : |u * Real.log 2| ≤ |u| := by
    rw [abs_mul, abs_of_pos h2]; exact mul_le_of_le_one_right (abs_nonneg _) hl1
  have h4 := Real.abs_exp_sub_one_le (hw.trans (hu1.trans (by norm_num)))
  have h5 : (2 : ℝ) ^ (q + k) ≤ 2 * 3 ^ q := by
    have h6 : (1 : ℝ) / 2 ≤ Real.exp (u * Real.log 2) := by
      have := Real.add_one_le_exp (u * Real.log 2)
      have := (abs_le.1 (hw.trans hu1)).1
      linarith
    have h7 : (0 : ℝ) < 2 ^ (q + k) := by positivity
    rw [h3]; nlinarith
  have h6 : (1 : ℝ) ≤ 2 ^ (q + k) * (2 * |u|) := by
    calc (1 : ℝ) ≤ |(3 : ℝ) ^ q - 2 ^ (q + k)| := h1
      _ = 2 ^ (q + k) * |Real.exp (u * Real.log 2) - 1| := by
          rw [h3, ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (q + k)), ← abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (q + k))]
          congr 1; ring
      _ ≤ _ := by gcongr; linarith
  change _ ≤ |u|
  rw [div_le_iff₀ (by positivity)]
  have h7 : (2 : ℝ) ^ (q + k) * (2 * |u|) ≤ 2 * 3 ^ q * (2 * |u|) := by gcongr
  linarith

lemma example_irrational : Irrational (lens (2 : ℕ) exR 0) := by
  rintro ⟨x, hx⟩
  have h1 := le_nrm_example (q := x.den) x.pos
  have h2 : ((x.den : ℕ) : ℝ) * lens (2 : ℕ) exR 0 = (x.num : ℝ) := by
    rw [← hx, mul_comm]; exact_mod_cast Rat.mul_den_eq_num x
  rw [h2, nrm, round_intCast, sub_self, abs_zero] at h1
  have : (0 : ℝ) < 1 / (4 * 3 ^ x.den) := by positivity
  linarith

lemma example_powerCondition : PowerCondition exR 2 := by
  refine ⟨2, two_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with q hq
  refine ⟨0, le_trans ?_ (le_nrm_example (by omega : 1 ≤ q))⟩
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (4 * 3 ^ q : ℝ) ≤ Real.exp ((q : ℝ) ^ (2 : ℝ)) := by
    have h2 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
    have h3 : (3 : ℝ) ≤ Real.exp 1 ^ 2 := by linarith
    calc (4 * 3 ^ q : ℝ) ≤ Real.exp 1 ^ 2 * (Real.exp 1 ^ 2) ^ q := by gcongr
      _ = Real.exp ((2 + 2 * q : ℕ) : ℝ) := by
          rw [← pow_mul, ← pow_add, ← Real.exp_nat_mul, mul_one]
      _ ≤ _ := by
          rw [Real.exp_le_exp, Real.rpow_two]; push_cast; nlinarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h1

lemma notPower_two : NotPower 2 := by
  intro c k hk h
  have h1 : 2 ≤ c := by
    rcases c with _ | _ | c
    · rw [zero_pow (by omega)] at h; omega
    · rw [zero_add, one_pow] at h; omega
    · omega
  have h2 : 2 ^ 2 ≤ c ^ k := (Nat.pow_le_pow_left h1 2).trans (Nat.pow_le_pow_right (by omega) hk)
  omega

/-- **The example.** Choose `x ↦ 2x/3` with probability `9/10` and `x ↦ 1 - x/2` with probability
`1/10`. For some `δ > 0` and almost every `x` the discrepancy of the pairs `(2 ^ n x, 4 ^ n x)`
modulo one over axis-parallel rectangles is `O(N ^ (-δ))`. -/
theorem example_power_rate {μ : Measure ℝ} (h : IsSelfSimilar μ exP exR exT) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc (fun n => ![(2 : ℝ) ^ n * x, (4 : ℝ) ^ n * x]) N ≤ C * (N : ℝ) ^ (-δ) := by
  have h0 := example_null h
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hir : ∀ v : ℕ, 1 ≤ v → Incommensurable exR (2 ^ v) := by
    intro v hv
    refine ⟨0, fun ⟨x, hx⟩ => example_irrational ⟨-(v * x), ?_⟩⟩
    have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
    push_cast at hx ⊢
    rw [hx, Real.log_pow, lens, Real.logb]
    field_simp
  have hid : ∀ S : Set ℝ, HolderC1 1 (fun x : ℝ => x) S := fun S =>
    ⟨Set.univ, isOpen_univ, Set.subset_univ S, fun _ _ => differentiableAt_id, 0, fun x _ y _ => by
      simp⟩
  obtain ⟨δ, hδ, H⟩ := joint_discrepancy_power h (ι := Fin 2) (b := ![2, 4]) (B := fun _ => 2)
    (v := ![1, 2]) (by decide) (fun _ => le_rfl) (fun _ => notPower_two) (by decide) (by decide)
    (fun i => by fin_cases i; exacts [hir 1 le_rfl, hir 2 (by norm_num)])
    (fun _ => example_powerCondition) (f := fun _ x => x) (α := fun _ => 1) (fun _ => one_pos)
    (fun _ => hid _) (fun _ => ae_of_all _ fun x => by simp)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [H] with x ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with N hN
  refine le_trans (le_of_eq ?_) hN
  congr 1
  funext n i
  fin_cases i <;> simp

end EffectiveSelfSimilarNormality
