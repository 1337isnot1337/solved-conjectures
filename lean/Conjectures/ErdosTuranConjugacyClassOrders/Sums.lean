import Conjectures.ErdosTuranConjugacyClassOrders.Factor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Mean, variance and characteristic function of a weighted sum of geometric variables

Bounds for `J = ∑_{k ∈ I} k G_k` over a finite set `I` of positive sizes that contains most sizes
up to `2/t`.
-/

open Real Filter Topology

namespace ErdosTuranConjugacyClassOrders

/-- The mean `∑_{k ∈ I} k e^{-tk} / (1 - e^{-tk})`. -/
noncomputable def meanS (t : ℝ) (I : Finset ℕ) : ℝ :=
  ∑ k ∈ I, k * (exp (-(t * k)) / (1 - exp (-(t * k))))

/-- The variance `k² e^{-tk} / (1 - e^{-tk})²` of `k G_k`. -/
noncomputable def varW (t : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 * (exp (-(t * k)) / (1 - exp (-(t * k))) ^ 2)

/-- The variance of `∑_{k ∈ I} k G_k`. -/
noncomputable def varS (t : ℝ) (I : Finset ℕ) : ℝ := ∑ k ∈ I, varW t k

/-- The characteristic function of `∑_{k ∈ I} k G_k`. -/
noncomputable def charS (t : ℝ) (I : Finset ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (∑ k ∈ I, logFactor (exp (-(t * k))) (k * θ))

section decay
variable {t : ℝ} (ht : 0 < t)
include ht

lemma inv_one_sub_exp_le {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) / (1 - exp (-(t * k))) ≤ (1 + t * k) / t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hu : 0 < t * k := mul_pos ht hk'
  have h1 := Real.add_one_le_exp (t * k)
  have h2 : exp (-(t * k)) * exp (t * k) = 1 := by rw [← Real.exp_add]; simp
  have h3 := (exp_mem ht hk)
  rw [div_le_div_iff₀ (by linarith) ht]
  have : exp (-(t * k)) * (1 + t * k) ≤ 1 := by nlinarith
  nlinarith

omit ht in
lemma sq_le_exp_half {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ 2 * exp (-u) ≤ 16 * exp (-(u / 2)) := by
  have h := Real.pow_div_factorial_le_exp ((1 + u) / 2) (by positivity) 2
  have h2 : exp ((1 + u) / 2) = exp (1 / 2) * exp (u / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h5 : exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) = exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have h4 : exp (-(u / 2)) = exp (u / 2) * exp (-u) := by rw [← Real.exp_add]; congr 1; ring
  rw [h4, ← mul_assoc]
  gcongr
  rw [h2] at h
  norm_num [Nat.factorial] at h
  nlinarith [exp_pos (u / 2)]

omit ht in
lemma cube_le_exp_half {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ 3 * exp (-u) ≤ 96 * exp (-(u / 2)) := by
  have h := Real.pow_div_factorial_le_exp ((1 + u) / 2) (by positivity) 3
  have h2 : exp ((1 + u) / 2) = exp (1 / 2) * exp (u / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h5 : exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) = exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have h4 : exp (-(u / 2)) = exp (u / 2) * exp (-u) := by rw [← Real.exp_add]; congr 1; ring
  rw [h4, ← mul_assoc]
  gcongr
  rw [h2] at h
  norm_num [Nat.factorial] at h
  nlinarith [exp_pos (u / 2)]

lemma varW_le {k : ℕ} (hk : k ≠ 0) : varW t k ≤ 16 / t ^ 2 * exp (-(t * k / 2)) := by
  have h1 := inv_one_sub_exp_le ht hk
  have h0 := exp_mem ht hk
  have hu : 0 ≤ t * k := by positivity
  have hd : 0 < 1 - exp (-(t * k)) := by linarith
  calc varW t k = (k / (1 - exp (-(t * k)))) ^ 2 * exp (-(t * k)) := by
        rw [varW]; field_simp
    _ ≤ ((1 + t * k) / t) ^ 2 * exp (-(t * k)) := by gcongr
    _ = 1 / t ^ 2 * ((1 + t * k) ^ 2 * exp (-(t * k))) := by field_simp
    _ ≤ 1 / t ^ 2 * (16 * exp (-(t * k / 2))) := by gcongr ?_ * ?_; exact sq_le_exp_half hu
    _ = _ := by ring

omit ht in
lemma varW_nonneg (k : ℕ) : 0 ≤ varW t k := by
  unfold varW; positivity

lemma cubeW_le {k : ℕ} (hk : k ≠ 0) :
    (k : ℝ) ^ 3 * (exp (-(t * k)) / (1 - exp (-(t * k))) ^ 3) ≤
      96 / t ^ 3 * exp (-(t * k / 2)) := by
  have h1 := inv_one_sub_exp_le ht hk
  have h0 := exp_mem ht hk
  have hu : 0 ≤ t * k := by positivity
  have hd : 0 < 1 - exp (-(t * k)) := by linarith
  calc _ = (k / (1 - exp (-(t * k)))) ^ 3 * exp (-(t * k)) := by field_simp
    _ ≤ ((1 + t * k) / t) ^ 3 * exp (-(t * k)) := by gcongr
    _ = 1 / t ^ 3 * ((1 + t * k) ^ 3 * exp (-(t * k))) := by field_simp
    _ ≤ 1 / t ^ 3 * (96 * exp (-(t * k / 2))) := by gcongr ?_ * ?_; exact cube_le_exp_half hu
    _ = _ := by ring

/-- `∑_{k ∈ I} e^{-zk} ≤ 1/z`. -/
lemma sum_exp_le {I : Finset ℕ} (h0 : 0 ∉ I) : ∑ k ∈ I, exp (-(t * k)) ≤ 1 / t := by
  have h1 : ∑ k ∈ I, exp (-(t * k)) ≤ ∑' j : ℕ, exp (-((j + 1 : ℕ) * t)) := by
    have hinj : ∑ k ∈ I, exp (-(t * k)) =
        ∑ j ∈ I.image (· - 1), exp (-((j + 1 : ℕ) * t)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 fun h => h0 (h ▸ hk)), mul_comm]
      · intro a ha b hb hab
        have ha' : a ≠ 0 := fun h => h0 (h ▸ ha)
        have hb' : b ≠ 0 := fun h => h0 (h ▸ hb)
        simp only at hab; omega
    rw [hinj]
    exact (summable_exp_mul ht).sum_le_tsum _ fun _ _ => (exp_pos _).le
  refine h1.trans ?_
  rw [tsum_exp_mul ht]
  have h2 := Real.add_one_le_exp t
  have h3 : exp (-t) * exp t = 1 := by rw [← Real.exp_add]; simp
  have h4 : exp (-t) < 1 := exp_lt_one' (by linarith)
  rw [div_le_div_iff₀ (by linarith) ht]
  nlinarith [exp_pos (-t)]

lemma sum_exp_half_le {I : Finset ℕ} (h0 : 0 ∉ I) : ∑ k ∈ I, exp (-(t * k / 2)) ≤ 2 / t := by
  have := sum_exp_le (t := t / 2) (by positivity) h0
  rw [one_div_div] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
  congr 1; ring

lemma varS_le {I : Finset ℕ} (h0 : 0 ∉ I) : varS t I ≤ 32 / t ^ 3 := by
  calc varS t I ≤ ∑ k ∈ I, 16 / t ^ 2 * exp (-(t * k / 2)) :=
        Finset.sum_le_sum fun k hk => varW_le ht fun h => h0 (h ▸ hk)
    _ = 16 / t ^ 2 * ∑ k ∈ I, exp (-(t * k / 2)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 16 / t ^ 2 * (2 / t) := by gcongr; exact sum_exp_half_le ht h0
    _ = _ := by field_simp; norm_num

/-- Taylor expansion of the logarithm of the characteristic function. -/
lemma sum_logFactor_taylor {I : Finset ℕ} (h0 : 0 ∉ I) (θ : ℝ) :
    ‖(∑ k ∈ I, logFactor (exp (-(t * k))) (k * θ)) - Complex.I * ((meanS t I * θ : ℝ) : ℂ) +
      ((varS t I * θ ^ 2 / 2 : ℝ) : ℂ)‖ ≤ 1536 / t ^ 4 * |θ| ^ 3 := by
  have e : (∑ k ∈ I, logFactor (exp (-(t * k))) (k * θ)) - Complex.I * ((meanS t I * θ : ℝ) : ℂ) +
      ((varS t I * θ ^ 2 / 2 : ℝ) : ℂ) = ∑ k ∈ I, (logFactor (exp (-(t * k))) (k * θ) -
        Complex.I * ((k * θ) * (exp (-(t * k)) / (1 - exp (-(t * k)))) : ℝ) +
        (((k * θ) ^ 2 * (exp (-(t * k)) / (1 - exp (-(t * k))) ^ 2) / 2 : ℝ) : ℂ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
      ← Complex.ofReal_sum, meanS, varS, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    congr 4
    · exact Finset.sum_congr rfl fun k _ => by ring
    · funext k; rw [varW]; ring
  rw [e]
  calc _ ≤ ∑ k ∈ I, 8 * |θ| ^ 3 * (96 / t ^ 3 * exp (-(t * k / 2))) := by
        refine norm_sum_le_of_le _ fun k hk => ?_
        have hk0 : k ≠ 0 := fun h => h0 (h ▸ hk)
        have hx := exp_mem ht hk0
        refine (logFactor_taylor hx.1 hx.2 (k * θ)).trans ?_
        rw [abs_mul, Nat.abs_cast, mul_pow]
        have := cubeW_le ht hk0
        calc _ = 8 * |θ| ^ 3 * ((k : ℝ) ^ 3 * (exp (-(t * k)) / (1 - exp (-(t * k))) ^ 3)) := by
              ring
          _ ≤ _ := by gcongr
    _ = 768 / t ^ 3 * |θ| ^ 3 * ∑ k ∈ I, exp (-(t * k / 2)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 768 / t ^ 3 * |θ| ^ 3 * (2 / t) := by gcongr; exact sum_exp_half_le ht h0
    _ = _ := by field_simp; ring

lemma re_sum_logFactor_le {I : Finset ℕ} (h0 : 0 ∉ I) {K : Finset ℕ} (hK : K ⊆ I) (θ : ℝ) :
    (∑ k ∈ I, logFactor (exp (-(t * k))) (k * θ)).re ≤
      -∑ k ∈ K, exp (-(t * k)) * (1 - Real.cos (k * θ)) := by
  rw [Complex.re_sum]
  calc _ ≤ ∑ k ∈ I, -(exp (-(t * k)) * (1 - Real.cos (k * θ))) :=
        Finset.sum_le_sum fun k hk => by
          have hx := exp_mem ht (k := k) fun h => h0 (h ▸ hk)
          exact re_logFactor_le hx.1 hx.2 _
    _ ≤ _ := by
        rw [Finset.sum_neg_distrib, neg_le_neg_iff]
        exact Finset.sum_le_sum_of_subset_of_nonneg hK fun k _ _ =>
          mul_nonneg (exp_pos _).le (by linarith [Real.cos_le_one (k * θ)])

end decay

end ErdosTuranConjugacyClassOrders
