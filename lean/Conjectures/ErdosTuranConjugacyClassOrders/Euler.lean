import Conjectures.ErdosTuranConjugacyClassOrders.Defs
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The product `D(z)` and its transformation formula
-/

open Real Filter Topology

namespace ErdosTuranConjugacyClassOrders

lemma exp_lt_one' {x : ℝ} (hx : x < 0) : exp x < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hx

lemma bc_pos : 0 < bc := by unfold bc; positivity

lemma bc_sq : bc ^ 2 = π ^ 2 / 6 := by
  unfold bc; rw [div_pow, Real.sq_sqrt (by norm_num)]

lemma summable_exp_mul {z : ℝ} (hz : 0 < z) :
    Summable fun j : ℕ => exp (-((j + 1 : ℕ) * z)) := by
  have h : Summable fun j : ℕ => exp (-z) ^ j :=
    summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one' (by linarith))
  refine ((summable_nat_add_iff 1).2 h).congr fun j => ?_
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma multipliable_eulerD {z : ℝ} (hz : 0 < z) :
    Multipliable fun j : ℕ => (1 - exp (-((j + 1 : ℕ) * z))) := by
  have := multipliable_one_add_of_summable (R := ℝ)
    (f := fun j : ℕ => -exp (-((j + 1 : ℕ) * z))) (by simpa using summable_exp_mul hz)
  simpa [sub_eq_add_neg] using this

lemma tendsto_eulerD {z : ℝ} (hz : 0 < z) :
    Tendsto (fun N => ∏ j ∈ Finset.range N, (1 - exp (-((j + 1 : ℕ) * z)))) atTop
      (𝓝 (eulerD z)) :=
  (multipliable_eulerD hz).hasProd.tendsto_prod_nat

lemma factor_mem {z : ℝ} (hz : 0 < z) (j : ℕ) :
    0 < 1 - exp (-((j + 1 : ℕ) * z)) ∧ 1 - exp (-((j + 1 : ℕ) * z)) ≤ 1 := by
  have : exp (-((j + 1 : ℕ) * z)) < 1 := exp_lt_one' (by
    have : (0 : ℝ) < (j + 1 : ℕ) * z := by positivity
    linarith)
  exact ⟨by linarith, by linarith [exp_pos (-((j + 1 : ℕ) * z))]⟩

lemma eulerD_antitone_prod {z : ℝ} (hz : 0 < z) :
    Antitone fun N => ∏ j ∈ Finset.range N, (1 - exp (-((j + 1 : ℕ) * z))) := by
  refine antitone_nat_of_succ_le fun N => ?_
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => (factor_mem hz j).1.le)
    (factor_mem hz N).2

lemma eulerD_le_prod {z : ℝ} (hz : 0 < z) (N : ℕ) :
    eulerD z ≤ ∏ j ∈ Finset.range N, (1 - exp (-((j + 1 : ℕ) * z))) :=
  (eulerD_antitone_prod hz).le_of_tendsto (tendsto_eulerD hz) N

lemma eulerD_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ eulerD z :=
  ge_of_tendsto' (tendsto_eulerD hz) fun _ => Finset.prod_nonneg fun j _ => (factor_mem hz j).1.le

lemma eulerD_le_one {z : ℝ} (hz : 0 < z) : eulerD z ≤ 1 := by
  simpa using eulerD_le_prod hz 0

lemma eulerD_le_one_sub {z : ℝ} (hz : 0 < z) : eulerD z ≤ 1 - exp (-z) := by
  simpa using eulerD_le_prod hz 1

lemma prod_one_sub_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h2 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have h3 := h0 a (Finset.mem_insert_self a s)
    have h4 := h1 a (Finset.mem_insert_self a s)
    have h5 : ∏ i ∈ s, (1 - f i) ≤ 1 := Finset.prod_le_one₀
      (fun i hi => by linarith [h1 i (Finset.mem_insert_of_mem hi)])
      (fun i hi => by linarith [h0 i (Finset.mem_insert_of_mem hi)])
    nlinarith

/-- `1 - D(z) ≤ ∑_{j ≥ 1} e^{-jz}`. -/
lemma one_sub_eulerD_le {z : ℝ} (hz : 0 < z) :
    1 - eulerD z ≤ ∑' j : ℕ, exp (-((j + 1 : ℕ) * z)) := by
  have h : ∀ N, 1 - ∑' j : ℕ, exp (-((j + 1 : ℕ) * z)) ≤
      ∏ j ∈ Finset.range N, (1 - exp (-((j + 1 : ℕ) * z))) := fun N => by
    refine le_trans ?_ (prod_one_sub_ge _ _ (fun i _ => (exp_pos _).le)
      fun i _ => by linarith [(factor_mem hz i).1])
    have := (summable_exp_mul hz).sum_le_tsum (Finset.range N) (fun i _ => (exp_pos _).le)
    linarith
  linarith [ge_of_tendsto' (tendsto_eulerD hz) h]

lemma tsum_exp_mul {z : ℝ} (hz : 0 < z) :
    ∑' j : ℕ, exp (-((j + 1 : ℕ) * z)) = exp (-z) / (1 - exp (-z)) := by
  have h1 : exp (-z) < 1 := exp_lt_one' (by linarith)
  rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one (exp_pos _).le h1, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

lemma eulerD_mono {z w : ℝ} (hz : 0 < z) (h : z ≤ w) : eulerD z ≤ eulerD w := by
  refine le_of_tendsto_of_tendsto' (tendsto_eulerD hz) (tendsto_eulerD (hz.trans_le h)) fun N => ?_
  refine Finset.prod_le_prod₀ (fun j _ => (factor_mem hz j).1.le) fun j _ => ?_
  gcongr

section Eta
open Complex UpperHalfPlane ModularForm

lemma eta_I_mul {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (Complex.I * y) =
      ((rexp (-(2 * π * y) / 24) * eulerD (2 * π * y) : ℝ) : ℂ) := by
  rw [ModularForm.eta, Complex.ofReal_mul]
  congr 1
  · rw [Function.Periodic.qParam, Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · have hp := (((multipliable_eulerD (z := 2 * π * y) (by positivity)).hasProd).map
      Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
    rw [eulerD]
    refine Eq.trans ?_ hp
    refine tprod_congr fun j => ?_
    rw [eta_q_eq_cexp]
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    push_cast
    congr 2; ring_nf; rw [Complex.I_sq]; ring

lemma sqrt_I_mul {y : ℝ} (hy : 0 < y) :
    (Complex.sqrt Complex.I)⁻¹ * Complex.sqrt (Complex.I * y) = ((√y : ℝ) : ℂ) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [_root_.sqrt_eq_exp Complex.I_ne_zero, _root_.sqrt_eq_exp (mul_ne_zero Complex.I_ne_zero hy'),
    mul_comm Complex.I, Complex.log_ofReal_mul hy Complex.I_ne_zero, ← Complex.exp_neg,
    ← Complex.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, Complex.ofReal_exp]
  congr 1; push_cast; ring

end Eta

/-- The transformation formula (3) for the partition product. -/
theorem eulerD_transform {z : ℝ} (hz : 0 < z) :
    eulerD z = √(2 * π / z) * exp (-(bc ^ 2 / z) + z / 24) * eulerD (4 * π ^ 2 / z) := by
  set y : ℝ := z / (2 * π) with hydef
  have hy : 0 < y := by positivity
  have h1 := ModularForm.eta_comp_eq_csqrt_I_inv (x := Complex.I * y) (by simpa using hy)
  have h2 : (-1 / (Complex.I * y) : ℂ) = Complex.I * ((1 / y : ℝ) : ℂ) := by
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast; field_simp; rw [Complex.I_sq]
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h1
  rw [h2, eta_I_mul (by positivity), eta_I_mul hy, ← mul_assoc, sqrt_I_mul hy] at h1
  have h3 : rexp (-(2 * π * (1 / y)) / 24) * eulerD (2 * π * (1 / y)) =
      √y * (rexp (-(2 * π * y) / 24) * eulerD (2 * π * y)) := by exact_mod_cast h1
  have e1 : 2 * π * y = z := by rw [hydef]; field_simp
  have e2 : 2 * π * (1 / y) = 4 * π ^ 2 / z := by rw [hydef]; field_simp; ring
  rw [e1, e2] at h3
  have hs : √(2 * π / z) * √y = 1 := by
    rw [← Real.sqrt_mul (by positivity), hydef]
    rw [show 2 * π / z * (z / (2 * π)) = 1 by field_simp, Real.sqrt_one]
  have e3 : exp (-(bc ^ 2 / z) + z / 24) = exp (z / 24) * exp (-(4 * π ^ 2 / z) / 24) := by
    rw [← Real.exp_add, bc_sq]; congr 1; ring
  have e4 : exp (z / 24) * exp (-z / 24) = 1 := by rw [← Real.exp_add]; simp [neg_div]
  calc eulerD z = (√(2 * π / z) * √y) * (exp (z / 24) * exp (-z / 24)) * eulerD z := by
        rw [hs, e4]; ring
    _ = √(2 * π / z) * exp (z / 24) * (√y * (exp (-z / 24) * eulerD z)) := by ring
    _ = _ := by rw [← h3, e3]; ring

lemma eulerD_pos {z : ℝ} (hz : 0 < z) : 0 < eulerD z := by
  refine (eulerD_nonneg hz).lt_of_ne fun h => ?_
  have hy : 0 < z / (2 * π) := by positivity
  have := ModularForm.eta_ne_zero (z := Complex.I * ((z / (2 * π) : ℝ) : ℂ))
    (by change 0 < (Complex.I * ((z / (2 * π) : ℝ) : ℂ)).im; rw [Complex.I_mul_im, Complex.ofReal_re]; exact hy)
  rw [eta_I_mul hy, show 2 * π * (z / (2 * π)) = z by field_simp, ← h] at this
  simp at this

/-- The elementary main term `√(2π/z) e^{-b²/z}` of `D(z)` as `z → 0`. -/
noncomputable def mainD (z : ℝ) : ℝ := √(2 * π / z) * exp (-(bc ^ 2 / z))

lemma mainD_pos {z : ℝ} (hz : 0 < z) : 0 < mainD z := by unfold mainD; positivity

/-- `D(z) = √(2π/z) e^{-b²/z} (1 + O(z))` for `0 < z ≤ 1`. -/
theorem eulerD_near {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    |eulerD z - mainD z| ≤ z * mainD z := by
  have hw : 0 < 4 * π ^ 2 / z := by positivity
  have hpi := Real.pi_gt_three
  have hw1 : 36 / z ≤ 4 * π ^ 2 / z := by gcongr; nlinarith
  have hw36 : 36 ≤ 36 / z := by rw [le_div_iff₀ hz]; nlinarith
  -- exponential tail
  have he : exp (-(4 * π ^ 2 / z)) ≤ z / 36 := by
    have h1 : 36 / z ≤ exp (4 * π ^ 2 / z) := by
      linarith [Real.add_one_le_exp (4 * π ^ 2 / z)]
    rw [Real.exp_neg, show z / 36 = (36 / z)⁻¹ from (inv_div _ _).symm]
    exact inv_anti₀ (by positivity) h1
  have hlow : 1 - z / 18 ≤ eulerD (4 * π ^ 2 / z) := by
    have h1 := one_sub_eulerD_le hw
    rw [tsum_exp_mul hw] at h1
    have h2 : exp (-(4 * π ^ 2 / z)) / (1 - exp (-(4 * π ^ 2 / z))) ≤ (z / 36) / (1 / 2) := by
      gcongr
      linarith
    linarith
  have hup := eulerD_le_one hw
  have hpos := eulerD_nonneg hw
  have h24 : exp (z / 24) ≤ 1 + z / 12 := by
    have h := Real.add_one_le_exp (-(z / 24))
    have h' : exp (z / 24) * exp (-(z / 24)) = 1 := by rw [← Real.exp_add]; simp
    have := exp_pos (z / 24)
    nlinarith
  have h24' : 1 ≤ exp (z / 24) := Real.one_le_exp (by positivity)
  have hfac : eulerD z = mainD z * (exp (z / 24) * eulerD (4 * π ^ 2 / z)) := by
    rw [eulerD_transform hz, mainD, Real.exp_add]; ring
  have hm := mainD_pos hz
  rw [hfac, show mainD z * (exp (z / 24) * eulerD (4 * π ^ 2 / z)) - mainD z =
    mainD z * (exp (z / 24) * eulerD (4 * π ^ 2 / z) - 1) by ring, abs_mul, abs_of_pos hm, mul_comm]
  gcongr
  rw [abs_le]
  constructor <;> nlinarith

lemma eulerD_le_mainD {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : eulerD z ≤ 2 * mainD z := by
  have := (abs_le.1 (eulerD_near hz hz1)).2
  nlinarith [mainD_pos hz]

/-- `1 - D(z) = e^{-z} + O(e^{-2z})` for `z ≥ 1`. -/
theorem one_sub_eulerD_near {z : ℝ} (hz : 1 ≤ z) :
    exp (-z) ≤ 1 - eulerD z ∧ 1 - eulerD z ≤ exp (-z) + 2 * exp (-z) ^ 2 := by
  have hz0 : 0 < z := by linarith
  refine ⟨by linarith [eulerD_le_one_sub hz0], (one_sub_eulerD_le hz0).trans ?_⟩
  rw [tsum_exp_mul hz0]
  have h1 : exp (-z) ≤ 1 / 2 := by
    have := Real.add_one_le_exp z
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h0 := exp_pos (-z)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_pos h0 h0, mul_nonneg (mul_pos h0 h0).le (by linarith : 0 ≤ 1 - 2 * exp (-z))]

end ErdosTuranConjugacyClassOrders
