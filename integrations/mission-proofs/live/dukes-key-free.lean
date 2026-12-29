import Mathlib
import Definitions.Def_Prove2MeDukesRevstack

set_option autoImplicit false
open Prove2MeDukesRevstack

namespace Duk
open Polynomial
noncomputable def E : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => X*(1-X)*derivative (E n) + C ((n:ℝ)+1) * X * E n

noncomputable def W (n : ℕ) : ℝ[X] := E n - E ((n-1)/2) * E (n/2)

def KEY (n : ℕ) : Prop := ∀ x : ℝ, x < 0 → (W n).eval x = 0 →
  |(E ((n-1)/2) * E (n/2+1)).eval x| <
  |(E (n+1) - E ((n-1)/2+1) * E (n/2) - E ((n-1)/2) * E (n/2+1)).eval x|

/-! analysis: series -/

noncomputable def ss (n : ℕ) (q : ℝ) : ℝ := (E n).eval (-q) / (1+q)^(n+1)

theorem ser_summable (n : ℕ) (x : ℝ) (hx : |x| < 1) : Summable (fun k : ℕ => (k:ℝ)^n * x^k) :=
  summable_pow_mul_geometric_of_norm_lt_one n (by simpa using hx)

theorem ser_deriv (n : ℕ) (x : ℝ) (hx : |x| < 1) :
    HasDerivAt (fun y => ∑' k : ℕ, (k:ℝ)^n * y^k) (∑' k : ℕ, (k:ℝ)^n * ((k:ℝ) * x^(k-1))) x := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hx
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg x) h1
  have hu : Summable (fun k : ℕ => ((k:ℝ)^(n+1) * ρ^k) * ρ⁻¹) :=
    (ser_summable (n+1) ρ (by rwa [abs_of_pos hρ])).mul_right _
  have hpc : IsPreconnected (Metric.ball (0:ℝ) ρ) := (convex_ball (0:ℝ) ρ).isPreconnected
  refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ) (t := Metric.ball (0:ℝ) ρ) (y₀ := 0)
    (g := fun (k : ℕ) (y : ℝ) => (k:ℝ)^n * y^k)
    (g' := fun (k : ℕ) (y : ℝ) => (k:ℝ)^n * ((k:ℝ) * y^(k-1))) hu
    Metric.isOpen_ball hpc ?_ ?_ (by simp [hρ]) ?_ (by simpa using h1)
  · intro k y _
    exact (hasDerivAt_pow k y).const_mul _
  · intro k y hy
    have hy' : |y| < ρ := by simpa using hy
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
    cases k with
    | zero => simp
    | succ j =>
      have : |y|^j ≤ ρ^j := pow_le_pow_left₀ (abs_nonneg y) hy'.le j
      have e : (((j+1:ℕ):ℝ)^(n+1) * ρ^(j+1)) * ρ⁻¹ = ((j+1:ℕ):ℝ)^n * (((j+1:ℕ):ℝ) * ρ^j) := by
        rw [pow_succ ((j+1:ℕ):ℝ) n, pow_succ ρ j, mul_assoc, mul_assoc (ρ^j), mul_inv_cancel₀ hρ.ne']
        ring
      rw [e]
      simp only [Nat.add_sub_cancel]
      gcongr
  · exact ser_summable n 0 (by simp)

theorem ser_val (n : ℕ) : ∀ x : ℝ, |x| < 1 →
    ∑' k : ℕ, (k:ℝ)^n * x^k = (E n).eval x / (1-x)^(n+1) := by
  induction n with
  | zero =>
    intro x hx
    simp only [pow_zero, one_mul, E, eval_one, zero_add, pow_one, one_div]
    exact tsum_geometric_of_abs_lt_one hx
  | succ n ih =>
    intro x hx
    have h1 := ser_deriv n x hx
    have hx1 : 0 < 1 - x := by have := (abs_lt.1 hx).2; linarith
    have h2 : HasDerivAt (fun y => (E n).eval y / (1-y)^(n+1))
        (((derivative (E n)).eval x * (1-x)^(n+1) - (E n).eval x * (((n+1:ℕ):ℝ) * (1-x)^n * (-1)))
          / ((1-x)^(n+1))^2) x := by
      have h3 : HasDerivAt (fun y : ℝ => (1-y)^(n+1)) (((n+1:ℕ):ℝ) * (1-x)^n * (-1)) x := by
        exact (((hasDerivAt_id x).const_sub 1).fun_pow (n+1)).congr_deriv (by simp)
      exact ((E n).hasDerivAt x).div h3 (pow_ne_zero _ hx1.ne')
    have h4 : (fun y => ∑' k : ℕ, (k:ℝ)^n * y^k) =ᶠ[nhds x] (fun y => (E n).eval y / (1-y)^(n+1)) := by
      have : {y : ℝ | |y| < 1} ∈ nhds x := (isOpen_lt continuous_abs continuous_const).mem_nhds hx
      filter_upwards [this] with y hy using ih y hy
    have h5 := (h1.congr_of_eventuallyEq h4.symm).unique h2
    have h6 : ∑' k : ℕ, (k:ℝ)^(n+1) * x^k = x * ∑' k : ℕ, (k:ℝ)^n * ((k:ℝ) * x^(k-1)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      cases k with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; ring
    rw [h6, h5, E]
    simp only [eval_add, eval_mul, eval_X, eval_sub, eval_one, eval_C]
    push_cast
    field_simp
    ring

theorem ss_hasSum (n : ℕ) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    HasSum (fun k : ℕ => (k:ℝ)^n * (-q)^k) (ss n q) := by
  have hx : |(-q)| < 1 := by rwa [abs_neg, abs_of_pos h0]
  have := (ser_summable n _ hx).hasSum
  rw [ser_val n _ hx, sub_neg_eq_add] at this
  exact this

/-! poles -/

theorem exp_lt1 {x : ℝ} (hx : x < 0) : Real.exp x < 1 := by
  have := Real.exp_lt_exp.2 hx
  rwa [Real.exp_zero] at this

noncomputable def U (t : ℝ) (m : ℕ) : ℂ := ((t:ℂ) - (((2*(m:ℝ)+1)*Real.pi : ℝ):ℂ) * Complex.I)⁻¹

theorem U_normSq (t : ℝ) (m : ℕ) : ‖U t m‖^2 = (t^2 + ((2*(m:ℝ)+1)*Real.pi)^2)⁻¹ := by
  rw [U, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
  refine congrArg Inv.inv ?_
  simp [Complex.normSq_apply]; ring

theorem U_le (t : ℝ) (m : ℕ) : ‖U t m‖ ≤ ((2*(m:ℝ)+1)*Real.pi)⁻¹ := by
  have hp : 0 < (2*(m:ℝ)+1)*Real.pi := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [U_normSq, inv_pow]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg t]

theorem U_le_third (t : ℝ) (m : ℕ) : ‖U t m‖ ≤ 1/3 := by
  refine (U_le t m).trans ?_
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  have := Real.pi_gt_three
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem U_pow_le (t : ℝ) (m j : ℕ) (hj : 2 ≤ j) : ‖U t m‖^j ≤ 1/((m:ℝ)+1)^2 := by
  have h1 := U_le_third t m
  have h2 : ‖U t m‖^j ≤ ‖U t m‖^2 := pow_le_pow_of_le_one (norm_nonneg _) (by linarith) hj
  refine h2.trans ?_
  rw [U_normSq, one_div]
  apply inv_anti₀ (by positivity)
  have := Real.pi_gt_three
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have : ((m:ℝ)+1) ≤ (2*(m:ℝ)+1)*Real.pi := by nlinarith
  have := pow_le_pow_left₀ (by positivity) this 2
  nlinarith [sq_nonneg t]

theorem sum_sq : Summable (fun m : ℕ => 1/((m:ℝ)+1)^2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa using this

theorem U_summable (t : ℝ) (j : ℕ) (hj : 2 ≤ j) : Summable (fun m => U t m ^ j) := by
  refine Summable.of_norm_bounded sum_sq (fun m => ?_)
  rw [norm_pow]; exact U_pow_le t m j hj

theorem pole_pos (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) :
    ((ss n (Real.exp (-t)) : ℝ) : ℂ) =
      (n.factorial:ℂ) * ∑' m : ℕ, (U t m ^ (n+1) + (starRingEnd ℂ) (U t m ^ (n+1))) := by
  have hpi := Real.pi_pos
  have hpiC : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  let z : UpperHalfPlane := ⟨1/2 + ((t/(2*Real.pi) : ℝ):ℂ) * Complex.I, by
    have h12 : (1/2:ℂ).im = 0 := by norm_num
    show 0 < (1/2 + ((t/(2*Real.pi) : ℝ):ℂ) * Complex.I).im
    rw [Complex.add_im, h12, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    positivity⟩
  have hz : (z:ℂ) = 1/2 + ((t/(2*Real.pi) : ℝ):ℂ) * Complex.I := rfl
  have key := EisensteinSeries.qExpansion_identity hn z
  have hexp : Complex.exp (2 * Real.pi * Complex.I * z) = ((-(Real.exp (-t)) : ℝ):ℂ) := by
    have : 2 * Real.pi * Complex.I * (z:ℂ) = Real.pi * Complex.I + ((-t:ℝ):ℂ) := by
      rw [hz]; push_cast; field_simp
      ring_nf
      simp only [Complex.I_sq]; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast; ring
  have hsum := ss_hasSum n (Real.exp (-t)) (Real.exp_pos _) (exp_lt1 (by linarith))
  have hs2 : ∑' k : ℕ, (k:ℂ)^n * Complex.exp (2 * Real.pi * Complex.I * z)^k =
      ((ss n (Real.exp (-t)) : ℝ):ℂ) := by
    rw [hexp, ← hsum.tsum_eq, Complex.ofReal_tsum]
    apply tsum_congr; intro k; push_cast; ring
  rw [hs2] at key
  have hP : ((-2 * Real.pi * Complex.I)^(n+1) : ℂ) ≠ 0 := by
    apply pow_ne_zero; simp [hpiC]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have e1 : ((ss n (Real.exp (-t)) : ℝ):ℂ) = (n.factorial:ℂ) *
      ∑' d : ℤ, (1/((-2 * Real.pi * Complex.I) * ((z:ℂ) + d)))^(n+1) := by
    have : ∀ d : ℤ, (1/((-2 * Real.pi * Complex.I) * ((z:ℂ) + d)))^(n+1) =
        ((-2 * Real.pi * Complex.I)^(n+1))⁻¹ * (1/((z:ℂ)+d)^(n+1)) := by
      intro d
      rw [one_div, mul_inv, mul_pow, inv_pow, inv_pow, one_div]
    simp_rw [this]
    rw [tsum_mul_left, key]
    field_simp
  rw [e1]
  refine congrArg (fun w : ℂ => (n.factorial:ℂ) * w) ?_
  have g1 : ∀ m : ℕ, (1/((-2 * Real.pi * Complex.I) * ((z:ℂ) + ((m:ℤ):ℂ)))) = U t m := by
    intro m
    rw [U, one_div, hz]
    refine congrArg Inv.inv ?_
    push_cast; field_simp
    ring_nf
    simp only [Complex.I_sq]; ring
  have g2 : ∀ m : ℕ, (1/((-2 * Real.pi * Complex.I) * ((z:ℂ) + ((-((m:ℤ)+1) : ℤ):ℂ)))) =
      (starRingEnd ℂ) (U t m) := by
    intro m
    rw [U, one_div, hz, map_inv₀]
    refine congrArg Inv.inv ?_
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; field_simp
    ring_nf
    simp only [Complex.I_sq]; ring
  have s1 := U_summable t (n+1) (by omega)
  have s2 : Summable (fun m => (starRingEnd ℂ) (U t m ^ (n+1))) := by
    refine Summable.of_norm_bounded sum_sq (fun m => ?_)
    rw [RCLike.norm_conj, norm_pow]; exact U_pow_le t m _ (by omega)
  have hh := HasSum.of_nat_of_neg_add_one
    (f := fun d : ℤ => (1/((-2 * Real.pi * Complex.I) * ((z:ℂ) + d)))^(n+1))
    (by simp only [g1]; exact s1.hasSum)
    (by simp only [g2, ← map_pow]; exact s2.hasSum)
  rw [hh.tsum_eq, s1.tsum_add s2]

theorem ss_cont (n : ℕ) : Continuous (fun t : ℝ => ss n (Real.exp (-t))) := by
  unfold ss
  refine Continuous.div ?_ ?_ ?_
  · exact (E n).continuous.comp (by fun_prop)
  · fun_prop
  · intro t; have := Real.exp_pos (-t); positivity

theorem pole (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun m : ℕ => 2 * (U t m ^ (n+1)).re) (ss n (Real.exp (-t)) / n.factorial) := by
  have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hs : ∀ t : ℝ, Summable (fun m : ℕ => 2 * (U t m ^ (n+1)).re) := fun t =>
    Summable.of_norm_bounded (sum_sq.mul_left 2) (fun m => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have := (Complex.abs_re_le_norm (U t m ^ (n+1))).trans
        ((norm_pow _ _).le.trans (U_pow_le t m (n+1) (by omega)))
      linarith)
  have hpos : Set.EqOn (fun t : ℝ => ss n (Real.exp (-t)))
      (fun t => (n.factorial:ℝ) * ∑' m : ℕ, 2 * (U t m ^ (n+1)).re) (Set.Ioi 0) := by
    intro t ht
    have h := pole_pos n hn t ht
    have e : ∀ m : ℕ, U t m ^ (n+1) + (starRingEnd ℂ) (U t m ^ (n+1)) =
        ((2 * (U t m ^ (n+1)).re : ℝ):ℂ) := fun m => by rw [Complex.add_conj]
    simp_rw [e] at h
    rw [← Complex.ofReal_tsum] at h
    exact_mod_cast h
  have hUc : ∀ m : ℕ, Continuous (fun t : ℝ => U t m) := by
    intro m
    unfold U
    refine Continuous.inv₀ (by fun_prop) (fun t h => ?_)
    have hpi := Real.pi_pos
    have h3 : (2*(m:ℝ)+1) = 0 := by simpa [hpi.ne'] using congrArg Complex.im h
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hc : Continuous (fun t : ℝ => (n.factorial:ℝ) * ∑' m : ℕ, 2 * (U t m ^ (n+1)).re) := by
    refine continuous_const.mul (continuous_tsum (u := fun m : ℕ => 2 * (1/((m:ℝ)+1)^2)) ?_
      (sum_sq.mul_left 2) ?_)
    · intro m
      exact continuous_const.mul (Complex.continuous_re.comp ((hUc m).pow _))
    · intro m t
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have := (Complex.abs_re_le_norm (U t m ^ (n+1))).trans
        ((norm_pow _ _).le.trans (U_pow_le t m (n+1) (by omega)))
      linarith
  have hcl := hpos.closure (ss_cont n) hc
  rw [closure_Ioi] at hcl
  have h := hcl ht
  simp only at h
  rw [h, mul_div_cancel_left₀ _ hf]
  exact (hs t).hasSum

/-! large t -/

theorem two_pow_succ (i : ℕ) : ((i:ℝ)+1) ≤ 2^i := by
  have : i + 1 ≤ 2^i := Nat.lt_two_pow_self
  exact_mod_cast this

theorem tail (a c : ℕ → ℝ) (S : ℝ) (J : ℕ) (ha : ∀ k, 0 ≤ a k)
    (hup : ∀ i, a (J+3+i) ≤ a (J+2+i)/10) (hdn : ∀ k, k+1 ≤ J → a k ≤ a (k+1)/10)
    (hc1 : ∀ i, |c (J+2+i)| ≤ 2^i) (hc2 : ∀ i ≤ J, |c (J-i)| ≤ 2^i)
    (h : HasSum (fun k => c k * a k) S) :
    |S - (c (J+1) * a (J+1) + c (J+2) * a (J+2) + c J * a J)| ≤ (a (J+2) + a J)/4 := by
  have up : ∀ i, a (J+2+i) ≤ a (J+2) * (1/10)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hup i
      have e : J+2+(i+1) = J+3+i := by omega
      rw [e, pow_succ]; linarith
  have dn : ∀ i ≤ J, a (J-i) ≤ a J * (1/10)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hdn (J-(i+1)) (by omega)
      have e : J-(i+1)+1 = J-i := by omega
      rw [e] at h2
      rw [pow_succ]; linarith
  have geo : HasSum (fun i : ℕ => (1/5:ℝ)^(i+1)) (1/4) := by
    have := (hasSum_geometric_of_lt_one (r := (1/5:ℝ)) (by norm_num) (by norm_num)).mul_left (1/5)
    have e : (fun i : ℕ => (1/5:ℝ)^(i+1)) = fun i : ℕ => (1/5:ℝ) * (1/5)^i :=
      funext fun i => pow_succ' _ _
    have e2 : (1/4:ℝ) = 1/5*(1-1/5)⁻¹ := by norm_num
    rw [e, e2]; exact this
  have comb : ∀ (i : ℕ) (x y Z : ℝ), 0 ≤ y → |x| ≤ 2^i → y ≤ Z * (1/10)^i →
      |x * y| ≤ Z * (1/5)^i := by
    intro i x y Z hy hx hyZ
    rw [abs_mul, abs_of_nonneg hy]
    calc |x| * y ≤ 2^i * (Z * (1/10)^i) := mul_le_mul hx hyZ hy (by positivity)
      _ = Z * (2*(1/10))^i := by rw [mul_pow]; ring
      _ = Z * (1/5)^i := by norm_num
  have hR := (hasSum_nat_add_iff' (J+3)).2 h
  have hR' := hR.norm_le_of_bounded (geo.mul_left (a (J+2))) (fun i => by
    have e : i+(J+3) = J+2+(i+1) := by omega
    rw [e, Real.norm_eq_abs]
    exact comb _ _ _ _ (ha _) (hc1 (i+1)) (up (i+1)))
  have hL : |∑ i ∈ Finset.range J, c i * a i| ≤ a J * (1/4) := by
    rw [← Finset.sum_range_reflect]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun i => a J * (1/5)^(i+1)) (fun i hi => ?_))
      (sum_le_hasSum _ (fun i _ => mul_nonneg (ha _) (by positivity)) (geo.mul_left (a J)))
    have hi' := Finset.mem_range.1 hi
    have e : J-1-i = J-(i+1) := by omega
    rw [e]
    exact comb _ _ _ _ (ha _) (hc2 _ (by omega)) (dn _ (by omega))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Real.norm_eq_abs] at hR'
  rw [abs_le] at hR' hL ⊢
  constructor <;> linarith [hR'.1, hR'.2, hL.1, hL.2]

noncomputable def aa (n : ℕ) (t : ℝ) (k : ℕ) : ℝ := (k:ℝ)^n * (Real.exp (-t))^k

theorem aa_nonneg (n : ℕ) (t : ℝ) (k : ℕ) : 0 ≤ aa n t k := by unfold aa; positivity

theorem aa_pos (n : ℕ) (t : ℝ) (k : ℕ) : 0 < aa n t (k+1) := by unfold aa; positivity

theorem aa_step (n : ℕ) (t : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    aa n t (k+1) ≤ aa n t k * Real.exp (n/k - t) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : ((k:ℝ)+1)^n ≤ (k:ℝ)^n * Real.exp (n/k) := by
    have h2 : (k:ℝ)+1 ≤ k * Real.exp (1/k) := by
      have := Real.add_one_le_exp (1/(k:ℝ))
      calc (k:ℝ)+1 = k * (1/k+1) := by rw [mul_add, mul_one_div_cancel hk'.ne']; ring
        _ ≤ _ := by gcongr
    calc ((k:ℝ)+1)^n ≤ (k * Real.exp (1/k))^n := by gcongr
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]
                  rw [show (n:ℝ)*(1/(k:ℝ)) = n/k by ring]
  unfold aa
  rw [sub_eq_add_neg, Real.exp_add, pow_succ]
  push_cast
  calc ((k:ℝ)+1)^n * (Real.exp (-t)^k * Real.exp (-t))
      ≤ ((k:ℝ)^n * Real.exp (n/k)) * (Real.exp (-t)^k * Real.exp (-t)) := by gcongr
    _ = _ := by ring

theorem aa_lc (n : ℕ) (t : ℝ) (j : ℕ) :
    aa n t j * aa n t (j+2) ≤ Real.exp (-(n/((j:ℝ)+1)^2)) * aa n t (j+1)^2 := by
  have h1 : (j:ℝ)*(j+2) ≤ (j+1)^2 * Real.exp (-(1/((j:ℝ)+1)^2)) := by
    have := Real.add_one_le_exp (-(1/((j:ℝ)+1)^2))
    calc (j:ℝ)*(j+2) = (j+1)^2 * (-(1/((j:ℝ)+1)^2)+1) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h2 : ((j:ℝ)*(j+2))^n ≤ ((j:ℝ)+1)^(2*n) * Real.exp (-(n/((j:ℝ)+1)^2)) := by
    calc ((j:ℝ)*(j+2))^n ≤ ((j+1)^2 * Real.exp (-(1/((j:ℝ)+1)^2)))^n := by gcongr
      _ = _ := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        rw [show (n:ℝ)*(-(1/((j:ℝ)+1)^2)) = -(n/((j:ℝ)+1)^2) by ring]
  unfold aa
  push_cast
  calc (j:ℝ)^n * Real.exp (-t)^j * (((j:ℝ)+2)^n * Real.exp (-t)^(j+2))
      = ((j:ℝ)*(j+2))^n * (Real.exp (-t)^(j+1))^2 := by rw [mul_pow]; ring
    _ ≤ (((j:ℝ)+1)^(2*n) * Real.exp (-(n/((j:ℝ)+1)^2))) * (Real.exp (-t)^(j+1))^2 := by gcongr
    _ = _ := by rw [mul_comm 2 n, pow_mul]; ring

theorem exp_small (x : ℝ) (hx : 5/2 ≤ x) : Real.exp (-x) ≤ 1/10 := by
  have h1 : (10:ℝ) ≤ Real.exp (5/2) := by
    have h2 := Real.exp_one_gt_d9
    have h3 : Real.exp (5/2) ^ 2 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h4 : (2.7:ℝ)^5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have h5 : (10:ℝ)^2 ≤ Real.exp (5/2) ^ 2 := by rw [h3]; exact le_trans (by norm_num) h4
    exact le_of_sq_le_sq h5 (Real.exp_pos _).le
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (h1.trans (Real.exp_le_exp.2 hx))

theorem peak (n : ℕ) (hn : 64 ≤ n) (t : ℝ) (ht : 0 < t) (ht2 : 7*(n:ℝ) ≤ t^2) :
    ∃ J : ℕ, 5*(J+2)^2 ≤ 2*n ∧ aa n t (J+2) ≤ aa n t (J+1) ∧
      (∀ k, k+1 ≤ J → aa n t k ≤ aa n t (k+1)/10) ∧ aa n t J ≤ aa n t (J+1) ∧
      (∀ i, aa n t (J+3+i) ≤ aa n t (J+2+i)/10) ∧
      aa n t J * aa n t (J+2) ≤ aa n t (J+1)^2/10 := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hex : ∃ J : ℕ, aa n t (J+2) ≤ aa n t (J+1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((n:ℝ)/t)
    refine ⟨k, ?_⟩
    have h1 := aa_step n t (k+1) (by omega)
    have h2 : Real.exp ((n:ℝ)/((k+1:ℕ):ℝ) - t) ≤ 1 := by
      rw [Real.exp_le_one_iff, sub_nonpos, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ ht] at hk
      push_cast; nlinarith
    exact h1.trans (mul_le_of_le_one_right (aa_nonneg _ _ _) h2)
  let J := Nat.find hex
  have hJ : aa n t (J+2) ≤ aa n t (J+1) := Nat.find_spec hex
  have hmin : ∀ k, k < J → aa n t (k+1) < aa n t (k+2) := fun k hk =>
    not_le.1 (Nat.find_min hex hk)
  have hmono : ∀ k, k < J → aa n t k ≤ aa n t (k+1) := by
    intro k hk
    cases k with
    | zero => have : aa n t 0 = 0 := by unfold aa; simp; omega
              rw [this]; exact aa_nonneg _ _ _
    | succ k => exact (hmin k (by omega)).le
  have hJJ : aa n t J ≤ aa n t (J+1) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h]; have : aa n t 0 = 0 := by unfold aa; simp; omega
      rw [this]; exact aa_nonneg _ _ _
    · have := hmin (J-1) (by omega)
      have e1 : J-1+1 = J := by omega
      have e2 : J-1+2 = J+1 := by omega
      rw [e1, e2] at this; exact this.le
  have hJt : (J:ℝ)*t ≤ n := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h]; simp
    · have h1 := hmin (J-1) (by omega)
      have e1 : J-1+1 = J := by omega
      have e2 : J-1+2 = J+1 := by omega
      rw [e1, e2] at h1
      have h2 := h1.trans_le (aa_step n t J h)
      have h3 : 0 < aa n t J := by have := aa_pos n t (J-1); rwa [e1] at this
      have h4 : 1 < Real.exp ((n:ℝ)/J - t) := by
        by_contra hc
        have := mul_le_of_le_one_right h3.le (not_lt.1 hc)
        linarith
      rw [Real.one_lt_exp_iff, sub_pos, lt_div_iff₀ (by exact_mod_cast h)] at h4
      linarith
  have h7 : 7*J^2 ≤ n := by
    have h1 : ((J:ℝ)*t)^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ (by positivity) hJt 2
    have h2 : (J:ℝ)^2*(7*n) ≤ n^2 := by
      calc (J:ℝ)^2*(7*n) ≤ (J:ℝ)^2*t^2 := by gcongr
        _ ≤ _ := by rw [← mul_pow]; exact h1
    have h3 : 7*(J:ℝ)^2 ≤ n := by
      by_contra hc
      rw [not_le] at hc
      linarith [mul_lt_mul_of_pos_right hc hn0]
    exact_mod_cast h3
  have h5 : 5*(J+2)^2 ≤ 2*n := by
    rcases Nat.lt_or_ge J 4 with h | h
    · have : (J+2)^2 ≤ 5^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · have z1 : 4*J ≤ J^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h
      have z2 : (J+2)^2 = J^2+4*J+4 := by ring
      rw [z2]; linarith
  have lc10 : ∀ j, j ≤ J+1 → aa n t j * aa n t (j+2) ≤ aa n t (j+1)^2/10 := by
    intro j hj
    have h1 := aa_lc n t j
    have h2 : Real.exp (-(n/((j:ℝ)+1)^2)) ≤ 1/10 := by
      apply exp_small
      rw [le_div_iff₀ (by positivity)]
      have h3 : 5*((j:ℝ)+1)^2 ≤ 2*n := by
        have : 5*(j+1)^2 ≤ 2*n := le_trans (by
          have : (j+1)^2 ≤ (J+2)^2 := Nat.pow_le_pow_left (by omega) 2
          omega) h5
        exact_mod_cast this
      linarith
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (aa n t (j+1)))
    linarith
  have lc : ∀ j, aa n t j * aa n t (j+2) ≤ aa n t (j+1)^2 := by
    intro j
    have h1 := aa_lc n t j
    have h2 : Real.exp (-(n/((j:ℝ)+1)^2)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (aa n t (j+1)))
    linarith
  refine ⟨J, h5, hJ, ?_, hJJ, ?_, lc10 J (by omega)⟩
  · intro k hk
    have h1 := lc10 k (by omega)
    have h2 := hmin k (by omega)
    have h3 := aa_pos n t k
    by_contra hc
    rw [not_le] at hc
    have h4 := aa_nonneg n t k
    linarith [mul_le_mul_of_nonneg_left h2.le h4, mul_lt_mul_of_pos_right hc h3]
  · intro i
    induction i with
    | zero =>
      have h1 := lc10 (J+1) le_rfl
      have h2 := aa_pos n t J
      have h3 := aa_pos n t (J+1)
      have h4 := aa_nonneg n t (J+3)
      show aa n t (J+3) ≤ aa n t (J+2)/10
      have h1' : aa n t (J+1) * aa n t (J+3) ≤ aa n t (J+2)^2/10 := h1
      have h3' : 0 < aa n t (J+2) := h3
      by_contra hc
      rw [not_le] at hc
      linarith [mul_le_mul_of_nonneg_right hJ h4, mul_lt_mul_of_pos_left hc h3']
    | succ i ih =>
      have h1 := lc (J+2+i)
      have e1 : J+2+i+2 = J+3+(i+1) := by omega
      have e2 : J+2+i+1 = J+3+i := by omega
      have e3 : J+2+(i+1) = J+3+i := by omega
      rw [e1, e2] at h1
      rw [e3]
      have h3 : 0 < aa n t (J+3+i) := by
        have := aa_pos n t (J+2+i); rwa [e2] at this
      have h4 := aa_nonneg n t (J+3+(i+1))
      by_contra hc
      rw [not_le] at hc
      linarith [mul_le_mul_of_nonneg_right ih h4, mul_lt_mul_of_pos_left hc h3]

theorem reg2 (n : ℕ) (hn : 64 ≤ n) (t : ℝ) (ht : 0 < t) (ht2 : 7*(n:ℝ) ≤ t^2) :
    ∃ A : ℝ, 0 < A ∧ (∀ k : ℕ, (k:ℝ)^4 * aa n t k ≤ (n:ℝ)^2 * A) ∧
      (|ss n (Real.exp (-t))| ≤ A/(100*n) → A/10 ≤ |ss (n+1) (Real.exp (-t))|) := by
  obtain ⟨J, h5, hB, hdn, hC, hup, hBC⟩ := peak n hn t ht ht2
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA := aa_pos n t J
  have h5' : 5*((J:ℝ)+2)^2 ≤ 2*n := by exact_mod_cast h5
  refine ⟨aa n t (J+1), hA, ?_, ?_⟩
  · intro k
    have hJ4 : ((J:ℝ)+2)^4 ≤ (n:ℝ)^2 := by
      have h1 : ((J:ℝ)+2)^2 ≤ n := by linarith
      calc ((J:ℝ)+2)^4 = (((J:ℝ)+2)^2)^2 := by ring
        _ ≤ _ := by gcongr
    have hmain : (k:ℝ)^4 * aa n t k ≤ ((J:ℝ)+2)^4 * aa n t (J+1) := by
      rcases Nat.lt_or_ge (J+2) k with h | h
      · obtain ⟨i, rfl⟩ : ∃ i, k = J+2+i := ⟨k-(J+2), by omega⟩
        have up : ∀ i, aa n t (J+2+i) ≤ aa n t (J+2) * (1/10)^i := by
          intro i
          induction i with
          | zero => simp
          | succ i ih =>
            have := hup i
            have e : J+2+(i+1) = J+3+i := by omega
            rw [e, pow_succ]; linarith
        have h1 : (((J+2+i:ℕ):ℝ))^4 ≤ ((J:ℝ)+2)^4 * 10^i := by
          have h2 : 1 + (i:ℝ)*(1/2) ≤ (1+1/2)^i := one_add_mul_le_pow (by norm_num) i
          have h3 : ((J+2+i:ℕ):ℝ) ≤ ((J:ℝ)+2) * (1+1/2)^i := by
            push_cast
            have : (0:ℝ) ≤ J := Nat.cast_nonneg J
            have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
            linarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ (J:ℝ)+2), mul_nonneg this hi]
          calc (((J+2+i:ℕ):ℝ))^4 ≤ (((J:ℝ)+2) * (1+1/2)^i)^4 := by gcongr
            _ = ((J:ℝ)+2)^4 * (((1+1/2)^4)^i) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 4]
            _ ≤ _ := by gcongr; norm_num
        calc (((J+2+i:ℕ):ℝ))^4 * aa n t (J+2+i)
            ≤ (((J:ℝ)+2)^4 * 10^i) * (aa n t (J+2) * (1/10)^i) :=
              mul_le_mul h1 (up i) (aa_nonneg _ _ _) (by positivity)
          _ = ((J:ℝ)+2)^4 * aa n t (J+2) * (10*(1/10))^i := by rw [mul_pow]; ring
          _ = ((J:ℝ)+2)^4 * aa n t (J+2) := by norm_num
          _ ≤ _ := by gcongr
      · have hk : (k:ℝ) ≤ (J:ℝ)+2 := by exact_mod_cast h
        have dn : ∀ i ≤ J, aa n t (J-i) ≤ aa n t (J+1) := by
          intro i
          induction i with
          | zero => intro _; simpa using hC
          | succ i ih =>
            intro hi
            have h1 := ih (by omega)
            have h2 := hdn (J-(i+1)) (by omega)
            have e : J-(i+1)+1 = J-i := by omega
            rw [e] at h2
            have := aa_nonneg n t (J-i)
            linarith
        have h1 : aa n t k ≤ aa n t (J+1) := by
          rcases Nat.lt_or_ge k (J+1) with h2 | h2
          · have := dn (J-k) (by omega)
            have e : J-(J-k) = k := by omega
            rwa [e] at this
          · rcases (by omega : k = J+1 ∨ k = J+2) with h3 | h3
            · rw [h3]
            · rw [h3]; exact hB
        exact mul_le_mul (by gcongr) h1 (aa_nonneg _ _ _) (by positivity)
    exact hmain.trans (by gcongr)
  · intro hs
    have q0 := Real.exp_pos (-t)
    have q1 : Real.exp (-t) < 1 := exp_lt1 (by linarith)
    have H0 : HasSum (fun k : ℕ => (-1:ℝ)^k * aa n t k) (ss n (Real.exp (-t))) := by
      have := ss_hasSum n _ q0 q1
      have e : (fun k : ℕ => (-1:ℝ)^k * aa n t k) = fun k : ℕ => (k:ℝ)^n * (-Real.exp (-t))^k := by
        funext k; unfold aa; rw [neg_pow (Real.exp (-t))]; ring
      rw [e]; exact this
    have H1 : HasSum (fun k : ℕ => ((-1:ℝ)^k * ((k:ℝ)-(J+1))) * aa n t k)
        (ss (n+1) (Real.exp (-t)) - (J+1) * ss n (Real.exp (-t))) := by
      have := (ss_hasSum (n+1) _ q0 q1).sub (H0.mul_left ((J:ℝ)+1))
      have e : (fun k : ℕ => ((-1:ℝ)^k * ((k:ℝ)-(J+1))) * aa n t k) =
          fun k : ℕ => (k:ℝ)^(n+1) * (-Real.exp (-t))^k - ((J:ℝ)+1) * ((-1:ℝ)^k * aa n t k) := by
        funext k; unfold aa; rw [neg_pow (Real.exp (-t))]; ring
      rw [e]; exact this
    have ab1 : ∀ k : ℕ, |(-1:ℝ)^k| = 1 := fun k => by simp
    have T0 := tail (aa n t) (fun k => (-1:ℝ)^k) _ J (aa_nonneg n t) hup hdn
      (fun i => by rw [ab1]; exact one_le_pow₀ (by norm_num))
      (fun i _ => by rw [ab1]; exact one_le_pow₀ (by norm_num)) H0
    have T1 := tail (aa n t) (fun k => (-1:ℝ)^k * ((k:ℝ)-(J+1))) _ J (aa_nonneg n t) hup hdn
      (fun i => by
        rw [abs_mul, ab1, one_mul]
        have : ((J+2+i:ℕ):ℝ) - (J+1) = i+1 := by push_cast; ring
        rw [this, abs_of_pos (by positivity)]; exact two_pow_succ i)
      (fun i hi => by
        rw [abs_mul, ab1, one_mul]
        have : ((J-i:ℕ):ℝ) - (J+1) = -(i+1) := by push_cast [Nat.cast_sub hi]; ring
        rw [this, abs_neg, abs_of_pos (by positivity)]; exact two_pow_succ i) H1
    have hB0 := aa_nonneg n t (J+2)
    have hC0 := aa_nonneg n t J
    have e1 : (((J+1:ℕ):ℝ) - (J+1)) = 0 := by push_cast; ring
    have e2 : (((J+2:ℕ):ℝ) - (J+1)) = 1 := by push_cast; ring
    have e3 : ((J:ℝ) - (J+1)) = -1 := by ring
    rw [e1, e2, e3, pow_succ, pow_add] at T1
    rw [pow_succ, pow_add] at T0
    have hKs : |((J:ℝ)+1) * ss n (Real.exp (-t))| ≤ aa n t (J+1)/100 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : (J:ℝ)+1 ≤ n := by
        have z1 : (5*((J:ℝ)+2)^2) ≤ 2*n := by exact_mod_cast h5
        have z2 := Nat.cast_nonneg (α := ℝ) J
        clear * - z1 z2
        linarith [mul_nonneg z2 z2]
      calc ((J:ℝ)+1) * |ss n (Real.exp (-t))| ≤ n * (aa n t (J+1)/(100*n)) :=
            mul_le_mul h1 hs (abs_nonneg _) hn0.le
        _ = _ := by field_simp
    have hs' : |ss n (Real.exp (-t))| ≤ aa n t (J+1)/100 := by
      refine hs.trans ?_
      apply div_le_div_of_nonneg_left hA.le (by norm_num)
      have : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    generalize aa n t (J+1) = A at *
    generalize aa n t (J+2) = B at *
    generalize aa n t J = C0 at *
    generalize ss n (Real.exp (-t)) = s0 at *
    generalize ss (n+1) (Real.exp (-t)) = s1 at *
    generalize ((J:ℝ)+1) * s0 = w at *
    -- reduce to one inequality
    have fin : ∀ x y : ℝ, |x - (-A + B + C0)| ≤ (B+C0)/4 → |x| ≤ A/100 →
        |y - (B - C0)| ≤ (B+C0)/4 → 19*A/100 ≤ |y| := by
      intro x y h1 h2 h3
      rw [abs_le] at h1 h2 h3
      have hu : 79*A/100 ≤ B + C0 := by linarith [h1.1, h1.2, h2.1, h2.2]
      have hBC' : B * C0 ≤ A^2/10 := by linarith [mul_comm B C0]
      have hv : ((B+C0)/4 + 19*A/100)^2 ≤ (B-C0)^2 := by
        have z0 : 0 ≤ B + C0 := by linarith
        have z1 := mul_le_mul_of_nonneg_right hu z0
        have z2 := mul_le_mul_of_nonneg_right hu hA.le
        linarith [mul_pos hA hA]
      have hv' := sq_le_sq.1 hv
      rw [abs_of_nonneg (by positivity)] at hv'
      rcases abs_cases (B-C0) with ⟨h4, _⟩ | ⟨h4, _⟩
      · rw [h4] at hv'
        exact le_trans (by linarith [h3.1]) (le_abs_self y)
      · rw [h4] at hv'
        exact le_trans (by linarith [h3.2]) (neg_le_abs y)
    have res : 19*A/100 ≤ |s1 - w| := by
      rcases neg_one_pow_eq_or ℝ J with hj | hj
      · rw [hj] at T0 T1
        refine fin s0 (s1 - w) ?_ hs' ?_
        · convert T0 using 2; ring
        · convert T1 using 2; ring
      · rw [hj] at T0 T1
        refine (fin (-s0) (-(s1 - w)) ?_ (by rwa [abs_neg]) ?_).trans_eq (abs_neg _)
        · rw [← abs_neg]; convert T0 using 2; ring
        · rw [← abs_neg]; convert T1 using 2; ring
    have := abs_sub s1 w
    linarith

/-! final estimates -/

theorem num0 (a : ℕ) (ha : 31 ≤ a) : 2^19 * (2*a+2)^2 ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have h : (2*(a+1)+2)^2 ≤ 2*(2*a+2)^2 := by linarith [Nat.mul_le_mul ha ha]
    calc 2^19*(2*(a+1)+2)^2 ≤ 2^19*(2*(2*a+2)^2) := Nat.mul_le_mul_left _ h
      _ = 2*(2^19*(2*a+2)^2) := by ring
      _ ≤ 2*2^a := Nat.mul_le_mul_left _ ih
      _ = 2^(a+1) := by ring

theorem num1 (n a : ℕ) (hn : 64 ≤ n) (h : n ≤ 2*a+2) : (2:ℝ)^19 * (n:ℝ)^2 ≤ 2^a := by
  have h1 := num0 a (by omega)
  have h2 : 2^19 * n^2 ≤ 2^a := le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) h1
  exact_mod_cast h2

theorem fact_two (a b : ℕ) (h : a ≤ b) : a.factorial * b.factorial * 2^a ≤ (a+b).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := ih (by omega)
    have e : a+1+b = (a+b)+1 := by omega
    rw [e, Nat.factorial_succ, Nat.factorial_succ]
    calc (a+1)*a.factorial * b.factorial * 2^(a+1)
        = (2*(a+1)) * (a.factorial * b.factorial * 2^a) := by ring
      _ ≤ (a+b+1) * (a+b).factorial := Nat.mul_le_mul (by omega) h1

theorem tele : HasSum (fun m : ℕ => 1/(((m:ℝ)+1)*((m:ℝ)+2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
  have h : ∀ N : ℕ, ∑ m ∈ Finset.range N, 1/(((m:ℝ)+1)*((m:ℝ)+2)) = 1 - 1/((N:ℝ)+1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have e : ((N+1:ℕ):ℝ)+1 = (N:ℝ)+2 := by push_cast; ring
      rw [Finset.sum_range_succ, ih, e]
      have h1 : (N:ℝ)+1 ≠ 0 := by positivity
      have h2 : (N:ℝ)+2 ≠ 0 := by positivity
      have h3 : 1/((N:ℝ)+1) - 1/((N:ℝ)+2) = 1/(((N:ℝ)+1)*((N:ℝ)+2)) := by
        field_simp; ring
      linarith
  simp_rw [h]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

theorem sq_le_tele (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    B/((k:ℝ)+1)^2 ≤ 2*B*(1/(((k:ℝ)+1)*((k:ℝ)+2))) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ((k:ℝ)+1)*((k:ℝ)+2) ≤ 2*((k:ℝ)+1)^2 := by linarith [mul_nonneg hk hk]
  linarith [mul_le_mul_of_nonneg_left h hB]

theorem sq_sum_le (f : ℕ → ℝ) (S B : ℝ) (hB : 0 ≤ B) (h : HasSum f S)
    (hf : ∀ k : ℕ, f k ≤ B/((k:ℝ)+1)^2) : S ≤ 2*B := by
  have h2 := tele.mul_left (2*B)
  rw [mul_one] at h2
  exact hasSum_le (fun k => (hf k).trans (sq_le_tele k B hB)) h h2

/-! large t: products -/

theorem prod_le (n i j a : ℕ) (hi : a ≤ i) (hj : a ≤ j) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j)
    (hij : i+j ≤ n) (t : ℝ) (ht : 0 < t) (A : ℝ) (hA : 0 < A)
    (h : ∀ k : ℕ, (k:ℝ)^4 * aa n t k ≤ (n:ℝ)^2 * A) :
    |ss i (Real.exp (-t))| * |ss j (Real.exp (-t))| ≤ 4*((n:ℝ)^2*A/4^(a+2)) := by
  have q0 := Real.exp_pos (-t)
  have q1 : Real.exp (-t) < 1 := exp_lt1 (by linarith)
  have hs : ∀ i, Summable (fun k : ℕ => aa i t k) := fun i =>
    ser_summable i (Real.exp (-t)) (by rwa [abs_of_pos q0])
  have abs1 : ∀ i, 1 ≤ i → |ss i (Real.exp (-t))| ≤ ∑' k : ℕ, aa i t (k+1) := fun i hi => by
    have h0 := ss_hasSum i _ q0 q1
    have h1 := h0.norm_le_of_bounded (hs i).hasSum (fun k => by
      rw [norm_mul, norm_pow, norm_pow, norm_neg, Real.norm_natCast, Real.norm_eq_abs,
        abs_of_pos q0]
      exact le_rfl)
    rw [(hs i).tsum_eq_zero_add] at h1
    have h2 : aa i t 0 = 0 := by
      unfold aa; rw [Nat.cast_zero, zero_pow (by omega), zero_mul]
    rwa [h2, zero_add, Real.norm_eq_abs] at h1
  have hs1 : ∀ i, HasSum (fun k : ℕ => aa i t (k+1)) (∑' k : ℕ, aa i t (k+1)) := fun i =>
    ((summable_nat_add_iff 1).2 (hs i)).hasSum
  have term : ∀ k l : ℕ, aa i t (k+1) * aa j t (l+1) ≤
      (n:ℝ)^2*A/4^(a+2)/((k:ℝ)+1)^2/((l:ℝ)+1)^2 := by
    intro k l
    have h1 := h (k+1+(l+1))
    rw [div_div, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    refine le_trans ?_ h1
    unfold aa
    push_cast
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
    have x1 : (1:ℝ) ≤ (k:ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    have y1 : (1:ℝ) ≤ (l:ℝ)+1 := by have := Nat.cast_nonneg (α := ℝ) l; linarith
    generalize (k:ℝ)+1 = x at *
    generalize (l:ℝ)+1 = y at *
    have x0 : 0 ≤ x := by linarith
    have y0 : 0 ≤ y := by linarith
    have e1 : (4*(x*y))^(a+2) ≤ ((x+y)^2)^(a+2) :=
      pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg (x-y)]) _
    have e2 : x^i' ≤ (x+y)^i' := pow_le_pow_left₀ x0 (by linarith) _
    have e3 : y^j' ≤ (x+y)^j' := pow_le_pow_left₀ y0 (by linarith) _
    have e4 : (x+y)^(a+i'+(a+j')) ≤ (x+y)^n := pow_le_pow_right₀ (by linarith) hij
    have e23 := mul_le_mul e2 e3 (by positivity) (by positivity)
    have e5 : (4*(x*y))^(a+2) * (x^i'*y^j') ≤ (x+y)^4 * (x+y)^n := by
      calc (4*(x*y))^(a+2) * (x^i'*y^j')
          ≤ ((x+y)^2)^(a+2) * ((x+y)^i' * (x+y)^j') :=
            mul_le_mul e1 e23 (by positivity) (by positivity)
        _ = (x+y)^4 * (x+y)^(a+i'+(a+j')) := by
          generalize x+y = s; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)
    have qn : 0 ≤ Real.exp (-t)^(k+1+(l+1)) := by positivity
    calc x^(a+i') * Real.exp (-t)^(k+1) * (y^(a+j') * Real.exp (-t)^(l+1)) * (x^2*y^2) * 4^(a+2)
        = ((4*(x*y))^(a+2) * (x^i'*y^j')) * Real.exp (-t)^(k+1+(l+1)) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ ((x+y)^4*(x+y)^n) * Real.exp (-t)^(k+1+(l+1)) := mul_le_mul_of_nonneg_right e5 qn
      _ = _ := by ring
  have hB0 : 0 ≤ (n:ℝ)^2*A/4^(a+2) := by positivity
  generalize (n:ℝ)^2*A/4^(a+2) = B at *
  have step : ∀ l : ℕ, (∑' k : ℕ, aa i t (k+1)) * aa j t (l+1) ≤ 2*B/((l:ℝ)+1)^2 := fun l => by
    have := sq_sum_le _ _ (B/((l:ℝ)+1)^2) (by positivity)
      ((hs1 i).mul_right (aa j t (l+1))) (fun k => by
        have := term k l; rwa [div_right_comm] at this)
    rwa [mul_div_assoc]
  have h2 := sq_sum_le _ _ (2*B) (by positivity)
    ((hs1 j).mul_left (∑' k : ℕ, aa i t (k+1))) step
  have h3 := mul_le_mul (abs1 i hi1) (abs1 j hj1) (abs_nonneg _)
    ((abs_nonneg _).trans (abs1 i hi1))
  linarith

theorem big_t (n : ℕ) (hn : 64 ≤ n) (t : ℝ) (ht : 0 < t) (ht2 : 7*(n:ℝ) ≤ t^2) (a b : ℕ)
    (hab : a ≤ b) (hs : a+b+1 = n) (hn2 : n ≤ 2*a+2)
    (h0 : ss n (Real.exp (-t)) = ss a (Real.exp (-t)) * ss b (Real.exp (-t))) :
    |ss (a+1) (Real.exp (-t))| * |ss b (Real.exp (-t))| +
      2*(|ss a (Real.exp (-t))| * |ss (b+1) (Real.exp (-t))|) < |ss (n+1) (Real.exp (-t))| := by
  obtain ⟨A, hA, h4, hr⟩ := reg2 n hn t ht ht2
  have hn0 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have N := num1 n a hn hn2
  have small : 4*((n:ℝ)^2*A/4^(a+2)) ≤ A/(100*n) := by
    have h1 : (4:ℝ)^(a+2) = 16*(2^a*2^a) := by
      rw [show (4:ℝ) = 2*2 by norm_num, mul_pow, pow_add]; ring
    have h2 : (2^19*(n:ℝ)^2)*(2^19*(n:ℝ)^2) ≤ 2^a*2^a :=
      mul_le_mul N N (by positivity) (by positivity)
    rw [h1, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 4*((n:ℝ)^2)*(100*n) ≤ 16*(2^a*2^a) := by
      have h5 : (n:ℝ) ≤ n^2 := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) two_ne_zero
      have h6 : (n:ℝ)^2*n ≤ n^2*n^2 := mul_le_mul_of_nonneg_left h5 (by positivity)
      have h7 : 0 ≤ (n:ℝ)^2*n^2 := by positivity
      generalize (2:ℝ)^a*2^a = Z at *
      linarith
    have h8 := mul_le_mul_of_nonneg_left h3 hA.le
    linarith
  have p1 := (prod_le n a b a le_rfl hab (by omega) (by omega) (by omega) t ht A hA h4).trans small
  have p2 := (prod_le n (a+1) b a (by omega) hab (by omega) (by omega) (by omega) t ht A hA h4).trans small
  have p3 := (prod_le n a (b+1) a le_rfl (by omega) (by omega) (by omega) (by omega) t ht A hA h4).trans small
  have h5 := hr (by rw [h0, abs_mul]; exact p1)
  have h6 : A/(100*n) ≤ A/100 := by
    apply div_le_div_of_nonneg_left hA.le (by norm_num); linarith
  linarith

/-! small t -/

theorem U_Q (t : ℝ) (m : ℕ) :
    ‖U t (m+1)‖^2 * (1 + 4*Real.pi^2*(((m:ℝ)+1)*((m:ℝ)+2))/(t^2+Real.pi^2)) = ‖U t 0‖^2 := by
  have hpi := Real.pi_pos
  rw [U_normSq, U_normSq]
  have h1 : t^2+Real.pi^2 ≠ 0 := by positivity
  have h2 : t^2 + ((2*((m+1:ℕ):ℝ)+1)*Real.pi)^2 ≠ 0 := by positivity
  have h3 : t^2 + ((2*((0:ℕ):ℝ)+1)*Real.pi)^2 = t^2+Real.pi^2 := by push_cast; ring
  rw [h3, eq_comm, inv_eq_iff_eq_inv, eq_comm, mul_inv, inv_inv]
  have h4 : 1 + 4*Real.pi^2*(((m:ℝ)+1)*((m:ℝ)+2))/(t^2+Real.pi^2) =
      (t^2 + ((2*((m+1:ℕ):ℝ)+1)*Real.pi)^2)/(t^2+Real.pi^2) := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; push_cast; ring
  rw [h4, inv_div, mul_div_cancel₀ _ h2]

theorem U_mono (t : ℝ) (m : ℕ) : ‖U t m‖ ≤ ‖U t 0‖ := by
  cases m with
  | zero => exact le_rfl
  | succ m =>
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← U_Q t m]
    apply le_mul_of_one_le_right (by positivity)
    have : 0 ≤ 4*Real.pi^2*(((m:ℝ)+1)*((m:ℝ)+2))/(t^2+Real.pi^2) := by positivity
    linarith

theorem ratio (n : ℕ) (hn : 64 ≤ n) (t : ℝ) (ht2 : t^2 ≤ 7*n) (m : ℕ) :
    ‖U t (m+1)‖^(n+1) * (576/100*(((m:ℝ)+1)*((m:ℝ)+2))^2) ≤ ‖U t 0‖^(n+1) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hpi1 : 985/100 < Real.pi^2 := by linarith [mul_self_nonneg (Real.pi - 314/100)]
  have hpi2 : Real.pi^2 < 993/100 := by linarith [mul_pos (sub_pos.2 p1) (sub_pos.2 p2)]
  have hn0 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hUQ := U_Q t m
  have hr := U_mono t (m+1)
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hy : 0 ≤ ((m:ℝ)+1)*((m:ℝ)+2) := by positivity
  have hQ0 : 0 < t^2+Real.pi^2 := by positivity
  have hQ1 : t^2+Real.pi^2 ≤ 7*n+993/100 := by linarith
  have hr0 := norm_nonneg (U t 0)
  have hr1 := norm_nonneg (U t (m+1))
  generalize ((m:ℝ)+1)*((m:ℝ)+2) = y at *
  generalize t^2+Real.pi^2 = Q at *
  generalize ‖U t (m+1)‖ = r1 at *
  generalize ‖U t 0‖ = r0 at *
  obtain ⟨M, hM1, hM2⟩ : ∃ M, 8*M ≤ n+1 ∧ n+1 ≤ 8*M+7 := ⟨(n+1)/8, by omega, by omega⟩
  have hM3 : (n:ℝ)+1 ≤ 8*M+7 := by exact_mod_cast hM2
  have hpos : 0 ≤ 4*Real.pi^2*y/Q := by positivity
  have hz1 : 1 + (M:ℝ)*(4*Real.pi^2*y/Q) ≤ (1 + 4*Real.pi^2*y/Q)^M :=
    one_add_mul_le_pow (by linarith) M
  have h06 : 6/10*y ≤ M*(4*Real.pi^2*y/Q) := by
    rw [← mul_div_assoc, le_div_iff₀ hQ0]
    have h1 : (M:ℝ)*(4*(985/100)) ≤ M*(4*Real.pi^2) := by gcongr
    have h2 : 6/10*Q ≤ M*(4*Real.pi^2) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hy
    linarith
  generalize 1 + 4*Real.pi^2*y/Q = z at *
  have h4 : 576/100*y^2 ≤ (z^M)^4 := by
    have h5 : 1+6/10*y ≤ z^M := by linarith
    have h6 : (1+6/10*y)^4 ≤ (z^M)^4 := pow_le_pow_left₀ (by positivity) h5 4
    have h7 : 24/10*y ≤ (1+6/10*y)^2 := by linarith [sq_nonneg (1-6/10*y)]
    have h8 : (24/10*y)^2 ≤ ((1+6/10*y)^2)^2 := pow_le_pow_left₀ (by positivity) h7 2
    have h9 : ((1+6/10*y)^2)^2 = (1+6/10*y)^4 := by ring
    have h10 : (24/10*y)^2 = 576/100*y^2 := by ring
    rw [h9, h10] at h8
    exact h8.trans h6
  have key : r1^(8*M) * (z^M)^4 = r0^(8*M) := by
    calc r1^(8*M) * (z^M)^4 = (r1^2*z)^(4*M) := by ring
      _ = r0^(8*M) := by rw [hUQ]; ring
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hM1
  rw [he, pow_add, pow_add]
  calc r1^(8*M) * r1^e * (576/100*y^2) = (r1^(8*M) * (576/100*y^2)) * r1^e := by ring
    _ ≤ (r1^(8*M) * (z^M)^4) * r0^e := by
      apply mul_le_mul _ (pow_le_pow_left₀ hr1 hr e) (by positivity)
      · rw [key]; positivity
      · exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [key]

theorem U_dist (t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    ‖U t (m+1) - ((t/(t^2+Real.pi^2) : ℝ):ℂ)‖ ≤ (2*Real.pi/(t^2+Real.pi^2))*((m:ℝ)+2) := by
  have hpi := Real.pi_pos
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hQ0 : 0 < t^2+Real.pi^2 := by positivity
  have hQC : ((t:ℂ)^2+(Real.pi:ℂ)^2) ≠ 0 := by exact_mod_cast hQ0.ne'
  have h1 := U_le t (m+1)
  have h2 := U_normSq t (m+1)
  have hU : U t (m+1) = ((t:ℂ) - (((2*((m+1:ℕ):ℝ)+1)*Real.pi : ℝ):ℂ) * Complex.I)⁻¹ := rfl
  have hpv : (2*((m+1:ℕ):ℝ)+1)*Real.pi = 2*Real.pi*((m:ℝ)+2) - Real.pi := by push_cast; ring
  have hp0 : 0 < (2*((m+1:ℕ):ℝ)+1)*Real.pi := by positivity
  have hpp : Real.pi ≤ (2*((m+1:ℕ):ℝ)+1)*Real.pi := by rw [hpv]; linarith [mul_nonneg hpi.le (Nat.cast_nonneg (α := ℝ) m)]
  generalize (2*((m+1:ℕ):ℝ)+1)*Real.pi = p at *
  have hD : ((t:ℂ) - (p:ℂ)*Complex.I) ≠ 0 := by
    intro h
    have h3 : p = 0 := by simpa using congrArg Complex.im h
    exact hp0.ne' h3
  have e : U t (m+1) - ((t/(t^2+Real.pi^2) : ℝ):ℂ) =
      U t (m+1) * (((Real.pi^2:ℝ):ℂ) + ((t*p:ℝ):ℂ)*Complex.I) * (((t^2+Real.pi^2)⁻¹:ℝ):ℂ) := by
    rw [hU]; push_cast; field_simp; ring
  have n1 : ‖((Real.pi^2:ℝ):ℂ) + ((t*p:ℝ):ℂ)*Complex.I‖ ≤ Real.pi^2 + t*p := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ Real.pi^2),
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ t*p), mul_one]
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hu0 := norm_nonneg (U t (m+1))
  generalize ‖U t (m+1)‖ = u at *
  have g1 : u*p ≤ 1 := by
    calc u*p ≤ p⁻¹*p := mul_le_mul_of_nonneg_right h1 hp0.le
      _ = 1 := inv_mul_cancel₀ hp0.ne'
  have g2 : u*t ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    have h5 : 0 < t^2+p^2 := by positivity
    have h6 : u^2*(t^2+p^2) = 1 := by rw [h2, inv_mul_cancel₀ h5.ne']
    have h7 : 0 ≤ u^2*p^2 := by positivity
    rw [mul_pow, one_pow]; linarith
  have g3 : u*Real.pi ≤ 1 := (mul_le_mul_of_nonneg_left hpp hu0).trans g1
  have g4 : u*(Real.pi^2+t*p) ≤ 2*Real.pi*((m:ℝ)+2) := by
    have h5 := mul_le_mul_of_nonneg_right g3 hpi.le
    have h6 := mul_le_mul_of_nonneg_right g2 hp0.le
    linarith
  calc u*_*(t^2+Real.pi^2)⁻¹ ≤ (2*Real.pi*((m:ℝ)+2))*(t^2+Real.pi^2)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_le_mul_of_nonneg_left n1 hu0).trans g4
    _ = _ := by rw [← div_eq_mul_inv]; ring

theorem U_zero_dist (t : ℝ) : U t 0 - ((t/(t^2+Real.pi^2) : ℝ):ℂ) =
    ((Real.pi/(t^2+Real.pi^2) : ℝ):ℂ) * Complex.I := by
  have hpi := Real.pi_pos
  have hQ0 : 0 < t^2+Real.pi^2 := by positivity
  have hQC : ((t:ℂ)^2+(Real.pi:ℂ)^2) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hD : ((t:ℂ) - (Real.pi:ℂ)*Complex.I) ≠ 0 := by
    intro h
    have h3 : Real.pi = 0 := by simpa using congrArg Complex.im h
    exact hpi.ne' h3
  have hU : U t 0 = ((t:ℂ) - (Real.pi:ℂ)*Complex.I)⁻¹ := by
    unfold U; rw [show (2*((0:ℕ):ℝ)+1)*Real.pi = Real.pi by push_cast; ring]
  rw [hU, inv_eq_one_div, sub_eq_iff_eq_add, div_eq_iff hD]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]; ring

theorem small_core (n : ℕ) (hn : 64 ≤ n) (t : ℝ) (ht : 0 ≤ t) (ht2 : t^2 ≤ 7*n) (T1 T2 : ℝ)
    (h1 : HasSum (fun m : ℕ => 2*(U t m^(n+1)).re) T1)
    (h2 : HasSum (fun m : ℕ => 2*(U t m^(n+2)).re) T2) :
    (2*Real.pi/(t^2+Real.pi^2))*(56/100*‖U t 0‖^(n+1) - |T1|/2)
      - (t/(t^2+Real.pi^2))*|T1| ≤ |T2| := by
  have hpi := Real.pi_pos
  have hR0 : 0 ≤ ‖U t 0‖^(n+1) := by positivity
  have hc : 0 < 2*Real.pi/(t^2+Real.pi^2) := by positivity
  have hd : 0 ≤ t/(t^2+Real.pi^2) := by positivity
  have pw : ∀ m : ℕ, ‖U t (m+1)‖^(n+1) ≤
      ‖U t 0‖^(n+1) * (100/576) * (1/(((m:ℝ)+1)*((m:ℝ)+2)))^2 := fun m => by
    have hy : 0 < ((m:ℝ)+1)*((m:ℝ)+2) := by positivity
    have h3 := ratio n hn t ht2 m
    rw [← le_div_iff₀ (by positivity)] at h3
    refine h3.trans_eq ?_
    field_simp
  have yb : ∀ m : ℕ, 0 < 1/(((m:ℝ)+1)*((m:ℝ)+2)) ∧ 1/(((m:ℝ)+1)*((m:ℝ)+2)) ≤ 1/2 ∧
      ((m:ℝ)+2)*(1/(((m:ℝ)+1)*((m:ℝ)+2))) ≤ 1 := fun m => by
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hy : 0 < ((m:ℝ)+1)*((m:ℝ)+2) := by positivity
    refine ⟨by positivity, ?_, ?_⟩
    · apply one_div_le_one_div_of_le (by norm_num); linarith [mul_nonneg hm hm]
    · rw [mul_one_div, div_le_one hy]; linarith [mul_nonneg hm hm]
  have g1 := (hasSum_nat_add_iff' 1).2 h1
  rw [Finset.sum_range_one] at g1
  have b1 := g1.norm_le_of_bounded (tele.mul_left (18/100*‖U t 0‖^(n+1))) (fun m => by
    have h3 := Complex.abs_re_le_norm (U t (m+1)^(n+1))
    rw [norm_pow] at h3
    have h4 := pw m
    obtain ⟨y0, y1, -⟩ := yb m
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    generalize 1/(((m:ℝ)+1)*((m:ℝ)+2)) = w at *
    generalize ‖U t 0‖^(n+1) = R at *
    have h5 : w^2 ≤ 1/2*w := by rw [sq]; exact mul_le_mul_of_nonneg_right y1 y0.le
    have h6 := mul_le_mul_of_nonneg_left h5 hR0
    have h7 : 0 ≤ R*w := by positivity
    linarith)
  have h3 := h2.sub (h1.mul_left (t/(t^2+Real.pi^2)))
  have h3' : HasSum (fun m : ℕ => 2*(U t m^(n+1)*(U t m - ((t/(t^2+Real.pi^2) : ℝ):ℂ))).re)
      (T2 - t/(t^2+Real.pi^2)*T1) := by
    have e : (fun m : ℕ => 2*(U t m^(n+1)*(U t m - ((t/(t^2+Real.pi^2) : ℝ):ℂ))).re) =
        fun m : ℕ => 2*(U t m^(n+2)).re - t/(t^2+Real.pi^2)*(2*(U t m^(n+1)).re) := by
      funext m
      rw [pow_succ _ (n+1), mul_sub, Complex.sub_re, Complex.re_mul_ofReal]; ring
    rw [e]; exact h3
  have g3 := (hasSum_nat_add_iff' 1).2 h3'
  rw [Finset.sum_range_one, U_zero_dist] at g3
  have b3 := g3.norm_le_of_bounded
      (tele.mul_left ((2*Real.pi/(t^2+Real.pi^2))*(35/100*‖U t 0‖^(n+1)))) (fun m => by
    have h3 := Complex.abs_re_le_norm
      (U t (m+1)^(n+1)*(U t (m+1) - ((t/(t^2+Real.pi^2) : ℝ):ℂ)))
    rw [norm_mul, norm_pow] at h3
    have h4 := pw m
    obtain ⟨y0, y1, y2⟩ := yb m
    have h5 := U_dist t ht m
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h6 := mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
    have h7 := h3.trans h6
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h7 (by norm_num)).trans ?_
    generalize 1/(((m:ℝ)+1)*((m:ℝ)+2)) = w at *
    generalize ‖U t 0‖^(n+1) = R at *
    generalize 2*Real.pi/(t^2+Real.pi^2) = c at *
    have h8 : 0 ≤ c*R*w := by positivity
    have h9 := mul_le_mul_of_nonneg_left y2 h8
    calc 2*(R*(100/576)*w^2*(c*((m:ℝ)+2))) = 200/576*(c*R*w*(((m:ℝ)+2)*w)) := by ring
      _ ≤ 200/576*(c*R*w*1) := by linarith
      _ ≤ c*(35/100*R)*w := by linarith)
  rw [mul_one, Real.norm_eq_abs] at b1 b3
  have hu : ‖U t 0^(n+1)‖ = ‖U t 0‖^(n+1) := norm_pow _ _
  have hui := Complex.norm_le_abs_re_add_abs_im (U t 0^(n+1))
  rw [hu] at hui
  have e0 : 2*(U t 0^(n+1)*(((Real.pi/(t^2+Real.pi^2) : ℝ):ℂ) * Complex.I)).re =
      -(2*Real.pi/(t^2+Real.pi^2)*(U t 0^(n+1)).im) := by
    rw [← mul_assoc, Complex.mul_I_re, Complex.im_mul_ofReal]; ring
  rw [e0] at b3
  generalize (U t 0^(n+1)).re = x at *
  generalize (U t 0^(n+1)).im = y at *
  generalize ‖U t 0‖^(n+1) = R at *
  generalize 2*Real.pi/(t^2+Real.pi^2) = c at *
  generalize t/(t^2+Real.pi^2) = d at *
  have k1 : 2*|x| ≤ |T1| + 18/100*R := by
    have h5 : 2*|x| = |T1 - (T1 - 2*x)| := by
      rw [sub_sub_cancel, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [h5]; exact (abs_sub _ _).trans (by linarith)
  have k2 : c*|y| ≤ |T2| + d*|T1| + c*(35/100*R) := by
    have h5 : c*|y| = |(T2 - d*T1 - -(c*y)) - (T2 - d*T1)| := by
      rw [show (T2 - d*T1 - -(c*y)) - (T2 - d*T1) = c*y by ring, abs_mul, abs_of_pos hc]
    have h6 := abs_sub (T2 - d*T1 - -(c*y)) (T2 - d*T1)
    have h7 := abs_sub T2 (d*T1)
    rw [abs_mul d, abs_of_nonneg hd] at h7
    linarith
  have k3 : c*(R - (|T1| + 18/100*R)/2) ≤ c*|y| := mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hcR : 0 ≤ c*R := by positivity
  linarith

theorem ss_le (i : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |ss (i+1) (Real.exp (-t))| ≤ 4*((i+1).factorial:ℝ)*‖U t 0‖^i := by
  have h := pole (i+1) (by omega) t ht
  have hf : (0:ℝ) < ((i+1).factorial:ℝ) := by exact_mod_cast (i+1).factorial_pos
  have h1 := h.norm_le_of_bounded (tele.mul_left (2*(2*‖U t 0‖^i))) (fun m => by
    have h3 := Complex.abs_re_le_norm (U t m^(i+1+1))
    rw [norm_pow] at h3
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine le_trans ?_ (sq_le_tele m (2*‖U t 0‖^i) (by positivity))
    have h4 : ‖U t m‖^(i+1+1) ≤ ‖U t 0‖^i * (1/((m:ℝ)+1)^2) := by
      rw [show i+1+1 = i+2 by omega, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (U_mono t m) i) (U_pow_le t m 2 le_rfl)
        (by positivity) (by positivity)
    calc 2*|(U t m^(i+1+1)).re| ≤ 2*(‖U t 0‖^i * (1/((m:ℝ)+1)^2)) := by linarith
      _ = _ := by ring)
  rw [mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hf, div_le_iff₀ hf] at h1
  linarith

theorem small_t (n : ℕ) (hn : 64 ≤ n) (t : ℝ) (ht : 0 ≤ t) (ht2 : t^2 ≤ 7*(n:ℝ)) (a b : ℕ)
    (hab : a ≤ b) (hs : a+b+1 = n) (hn2 : n ≤ 2*a+2)
    (h0 : ss n (Real.exp (-t)) = ss a (Real.exp (-t)) * ss b (Real.exp (-t))) :
    |ss (a+1) (Real.exp (-t))| * |ss b (Real.exp (-t))| +
      2*(|ss a (Real.exp (-t))| * |ss (b+1) (Real.exp (-t))|) < |ss (n+1) (Real.exp (-t))| := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hn0 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have N := num1 n a hn hn2
  have hfn : (0:ℝ) < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have hfn1 : (0:ℝ) < ((n+1).factorial:ℝ) := by exact_mod_cast (n+1).factorial_pos
  have core := small_core n hn t ht ht2 _ _ (pole n (by omega) t ht) (pole (n+1) (by omega) t ht)
  have hF1 : ((n+1).factorial:ℝ) = ((n:ℝ)+1)*(n.factorial:ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hF2 : (n.factorial:ℝ) = (n:ℝ)*((a+b).factorial:ℝ) := by
    rw [← hs, Nat.factorial_succ]; push_cast; ring
  have hF3 : (a.factorial:ℝ)*(b.factorial:ℝ)*2^a ≤ ((a+b).factorial:ℝ) := by
    exact_mod_cast fact_two a b hab
  have hr2 : ‖U t 0‖^2 = (t^2+Real.pi^2)⁻¹ := by
    rw [U_normSq, show (2*((0:ℕ):ℝ)+1)*Real.pi = Real.pi by push_cast; ring]
  have hr3 : ‖U t 0‖ ≤ 1 := (U_le_third t 0).trans (by norm_num)
  have hr0 := norm_nonneg (U t 0)
  have hQ0 : 0 < t^2+Real.pi^2 := by positivity
  have hrp : 0 < ‖U t 0‖ := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hr2
      have := inv_pos.2 hQ0
      rw [← hr2] at this; norm_num at this
  have hQ1 : t^2+Real.pi^2 ≤ 8*n := by linarith [mul_pos (sub_pos.2 hpi) (sub_pos.2 hpi')]
  have hdc : (Real.pi + t)/(t^2+Real.pi^2) ≤ 1 := by
    rw [div_le_one hQ0]; linarith [sq_nonneg (t-1), mul_pos (sub_pos.2 hpi) (sub_pos.2 hpi)]
  obtain ⟨a', rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
  have s1 := ss_le a' t ht
  have s2 := ss_le b' t ht
  have s3 := ss_le (a'+1) t ht
  have s4 := ss_le (b'+1) t ht
  have hfa : (0:ℝ) < ((a'+1).factorial:ℝ) := by exact_mod_cast (a'+1).factorial_pos
  have hfb : (0:ℝ) < ((b'+1).factorial:ℝ) := by exact_mod_cast (b'+1).factorial_pos
  have hG0 : (0:ℝ) < ((a'+1+(b'+1)).factorial:ℝ) := by
    exact_mod_cast (a'+1+(b'+1)).factorial_pos
  have hGa : ((a'+1+1).factorial:ℝ) ≤ ((n:ℝ)+1)*((a'+1).factorial:ℝ) := by
    rw [Nat.factorial_succ]; push_cast
    apply mul_le_mul_of_nonneg_right _ hfa.le
    have : a'+1 ≤ n := by omega
    have : ((a'+1:ℕ):ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hGb : ((b'+1+1).factorial:ℝ) ≤ ((n:ℝ)+1)*((b'+1).factorial:ℝ) := by
    rw [Nat.factorial_succ]; push_cast
    apply mul_le_mul_of_nonneg_right _ hfb.le
    have : b'+1 ≤ n := by omega
    have : ((b'+1:ℕ):ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hexp : ‖U t 0‖^(n+1) = (‖U t 0‖^a'*‖U t 0‖^b') * (‖U t 0‖^2)^2 := by
    rw [← hs]; ring
  have ra : ‖U t 0‖^(a'+1) ≤ ‖U t 0‖^a' := pow_le_pow_of_le_one hr0 hr3 (by omega)
  have rb : ‖U t 0‖^(b'+1) ≤ ‖U t 0‖^b' := pow_le_pow_of_le_one hr0 hr3 (by omega)
  have ra0 : 0 < ‖U t 0‖^a' := by positivity
  have rb0 : 0 < ‖U t 0‖^b' := by positivity
  have s3' : |ss (a'+1+1) (Real.exp (-t))| ≤
      4*(((n:ℝ)+1)*((a'+1).factorial:ℝ))*‖U t 0‖^a' :=
    s3.trans (mul_le_mul (by linarith) ra (by positivity) (by positivity))
  have s4' : |ss (b'+1+1) (Real.exp (-t))| ≤
      4*(((n:ℝ)+1)*((b'+1).factorial:ℝ))*‖U t 0‖^b' :=
    s4.trans (mul_le_mul (by linarith) rb (by positivity) (by positivity))
  have p1 := mul_le_mul s1 s2 (abs_nonneg _) (by positivity)
  have p2 := mul_le_mul s3' s2 (abs_nonneg _) (by positivity)
  have p3 := mul_le_mul s1 s4' (abs_nonneg _) (by positivity)
  have ac : 2*Real.pi/(t^2+Real.pi^2) = 2*Real.pi*(t^2+Real.pi^2)⁻¹ := div_eq_mul_inv _ _
  have ad : t/(t^2+Real.pi^2) = t*(t^2+Real.pi^2)⁻¹ := div_eq_mul_inv _ _
  rw [div_eq_mul_inv] at hdc
  rw [abs_div, abs_div, abs_of_pos hfn, abs_of_pos hfn1, h0, abs_mul, hexp, hr2, ac, ad,
    le_div_iff₀ hfn1] at core
  have hQi0 : 0 < (t^2+Real.pi^2)⁻¹ := inv_pos.2 hQ0
  have hQi : 1/(8*(n:ℝ)) ≤ (t^2+Real.pi^2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hQ0 hQ1
  generalize (t^2+Real.pi^2)⁻¹ = v at *
  generalize |ss (a'+1) (Real.exp (-t))| * |ss (b'+1) (Real.exp (-t))| = P1 at *
  generalize |ss (a'+1+1) (Real.exp (-t))| * |ss (b'+1) (Real.exp (-t))| = P2 at *
  generalize |ss (a'+1) (Real.exp (-t))| * |ss (b'+1+1) (Real.exp (-t))| = P3 at *
  generalize |ss (n+1) (Real.exp (-t))| = S at *
  generalize ‖U t 0‖^a' = ρa at *
  generalize ‖U t 0‖^b' = ρb at *
  generalize ((a'+1).factorial:ℝ) = fa at *
  generalize ((b'+1).factorial:ℝ) = fb at *
  generalize ((a'+1+(b'+1)).factorial:ℝ) = G at *
  -- X = (n+1) fa fb ρ
  have hX : 0 < ((n:ℝ)+1)*(fa*fb)*(ρa*ρb) := by positivity
  have c1 : ((n+1).factorial:ℝ)*(P1/(n.factorial:ℝ)) ≤ 16*(((n:ℝ)+1)*(fa*fb)*(ρa*ρb)) := by
    have e1 : ((n+1).factorial:ℝ)*(P1/(n.factorial:ℝ)) = ((n:ℝ)+1)*P1 := by
      rw [hF1]; field_simp
    rw [e1]
    have := mul_le_mul_of_nonneg_left p1 (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
    linarith
  have hT0 : 0 ≤ ((n+1).factorial:ℝ)*|P1/(n.factorial:ℝ)| := by positivity
  have hP1 : 0 ≤ P1/(n.factorial:ℝ) ∨ P1/(n.factorial:ℝ) < 0 := le_or_gt _ _
  have c2 : ((n+1).factorial:ℝ)*(P1/(n.factorial:ℝ))*((Real.pi+t)*v) ≤
      16*(((n:ℝ)+1)*(fa*fb)*(ρa*ρb)) := by
    have hw : 0 ≤ (Real.pi+t)*v := by positivity
    calc _ ≤ 16*(((n:ℝ)+1)*(fa*fb)*(ρa*ρb))*((Real.pi+t)*v) := mul_le_mul_of_nonneg_right c1 hw
      _ ≤ 16*(((n:ℝ)+1)*(fa*fb)*(ρa*ρb))*1 := mul_le_mul_of_nonneg_left hdc (by positivity)
      _ = _ := mul_one _
  have v3 : 1/(512*(n:ℝ)^3) ≤ v^3 := by
    have := pow_le_pow_left₀ (by positivity) hQi 3
    refine le_trans (le_of_eq ?_) this
    rw [div_pow, mul_pow]; norm_num
  have c3 : 100*(((n:ℝ)+1)*(fa*fb)*(ρa*ρb)) ≤ ((n+1).factorial:ℝ)*(3*v^3*(ρa*ρb)) := by
    have d1 : (n:ℝ)*(fa*fb*2^19*(n:ℝ)^2) ≤ n*G := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ hF3
      have := mul_le_mul_of_nonneg_left N (by positivity : 0 ≤ fa*fb)
      linarith
    have d2 : (n:ℝ)*(fa*fb*2^19*(n:ℝ)^2)*(1/(512*(n:ℝ)^3)) ≤ n*G*v^3 :=
      mul_le_mul d1 v3 (by positivity) (by positivity)
    have d3 : (n:ℝ)*(fa*fb*2^19*(n:ℝ)^2)*(1/(512*(n:ℝ)^3)) = 1024*(fa*fb) := by
      have : (n:ℝ) ≠ 0 := by positivity
      field_simp; norm_num
    rw [d3] at d2
    have d4 := mul_le_mul_of_nonneg_right d2 (by positivity : 0 ≤ ((n:ℝ)+1)*(ρa*ρb))
    rw [hF1, hF2]
    have e1 : ((n:ℝ)+1)*(n*G)*(3*v^3*(ρa*ρb)) = 3*(n*G*v^3*(((n:ℝ)+1)*(ρa*ρb))) := by ring
    rw [e1]
    linarith
  have c4 : ((n+1).factorial:ℝ)*(3*v^3*(ρa*ρb)) ≤
      2*Real.pi*v*(56/100*(ρa*ρb*v^2))*((n+1).factorial:ℝ) := by
    have e1 : 2*Real.pi*v*(56/100*(ρa*ρb*v^2))*((n+1).factorial:ℝ) =
      (112/100*Real.pi)*(v^3*(ρa*ρb)*((n+1).factorial:ℝ)) := by ring
    have h5 : 0 ≤ v^3*(ρa*ρb)*((n+1).factorial:ℝ) := by positivity
    have h6 := mul_le_mul_of_nonneg_right (by linarith : (3:ℝ) ≤ 112/100*Real.pi) h5
    rw [e1]; linarith
  have c5 : 2*Real.pi*v*(56/100*(ρa*ρb*v^2))*((n+1).factorial:ℝ)
      - ((n+1).factorial:ℝ)*(P1/(n.factorial:ℝ))*((Real.pi+t)*v) ≤ S := by
    refine le_trans (le_of_eq ?_) core
    ring
  linarith

/-! KEY -/

theorem ev (m : ℕ) (q : ℝ) (hq : 0 < q) : (E m).eval (-q) = ss m q * (1+q)^(m+1) := by
  unfold ss
  rw [div_mul_cancel₀]
  positivity

theorem key01 (n : ℕ) (hn : 64 ≤ n) (q : ℝ) (h0 : 0 < q) (h1 : q ≤ 1)
    (hW : (W n).eval (-q) = 0) :
    |(E ((n-1)/2) * E (n/2+1)).eval (-q)| <
    |(E (n+1) - E ((n-1)/2+1) * E (n/2) - E ((n-1)/2) * E (n/2+1)).eval (-q)| := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ Real.exp (-t) = q :=
    ⟨-Real.log q, by have := Real.log_nonpos h0.le h1; linarith, by rw [neg_neg, Real.exp_log h0]⟩
  have hs : (n-1)/2 + n/2 + 1 = n := by omega
  have hab : (n-1)/2 ≤ n/2 := by omega
  have hn2 : n ≤ 2*((n-1)/2)+2 := by omega
  unfold W at hW
  generalize (n-1)/2 = a at *
  generalize n/2 = b at *
  have main : ss n (Real.exp (-t)) = ss a (Real.exp (-t)) * ss b (Real.exp (-t)) →
      |ss (a+1) (Real.exp (-t))| * |ss b (Real.exp (-t))| +
      2*(|ss a (Real.exp (-t))| * |ss (b+1) (Real.exp (-t))|) < |ss (n+1) (Real.exp (-t))| := by
    intro h
    rcases le_total (t^2) (7*(n:ℝ)) with h2 | h2
    · exact small_t n hn t ht h2 a b hab hs hn2 h
    · have hn0 : (64:ℝ) ≤ n := by exact_mod_cast hn
      have ht' : 0 < t := by
        rcases ht.lt_or_eq with h3 | h3
        · exact h3
        · rw [← h3] at h2; norm_num at h2; linarith
      exact big_t n hn t ht' h2 a b hab hs hn2 h
  simp only [eval_sub, eval_mul, ev _ _ h0] at hW ⊢
  have hp : 0 < 1 + Real.exp (-t) := by positivity
  generalize Real.exp (-t) = q at *
  have e1 : (1+q)^(a+1)*(1+q)^(b+1) = (1+q)^(n+1) := by rw [← hs]; ring
  have e2 : (1+q)^(a+1+1)*(1+q)^(b+1) = (1+q)^(n+1+1) := by rw [← hs]; ring
  have e3 : (1+q)^(a+1)*(1+q)^(b+1+1) = (1+q)^(n+1+1) := by rw [← hs]; ring
  have hz : ss n q = ss a q * ss b q := by
    have h2 : (ss n q - ss a q * ss b q) * (1+q)^(n+1) = 0 := by
      rw [sub_mul, ← e1]; rw [← e1] at hW; linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 (by positivity)
  have hm := main hz
  have f1 : ss a q * (1+q)^(a+1) * (ss (b+1) q * (1+q)^(b+1+1)) =
      (ss a q * ss (b+1) q) * (1+q)^(n+1+1) := by rw [← e3]; ring
  have f2 : ss (a+1) q * (1+q)^(a+1+1) * (ss b q * (1+q)^(b+1)) =
      (ss (a+1) q * ss b q) * (1+q)^(n+1+1) := by rw [← e2]; ring
  rw [f1, f2, ← sub_mul, ← sub_mul, abs_mul, abs_mul (_ - _ - _)]
  apply mul_lt_mul_of_pos_right _ (abs_pos.2 (by positivity))
  rw [← abs_mul, ← abs_mul] at hm
  have g1 := abs_sub_abs_le_abs_sub (ss (n+1) q - ss (a+1) q * ss b q) (ss a q * ss (b+1) q)
  have g2 := abs_sub_abs_le_abs_sub (ss (n+1) q) (ss (a+1) q * ss b q)
  linarith

theorem recip (n : ℕ) : ∀ x : ℝ, x ≠ 0 → (E (n+1)).eval x = x^(n+2) * (E (n+1)).eval x⁻¹ := by
  induction n with
  | zero =>
    intro x hx
    simp only [E, derivative_one, eval_add, eval_mul, eval_X, eval_C, eval_one, eval_zero, mul_zero]
    push_cast
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have h1 : HasDerivAt (fun y => (E (n+1)).eval y) ((derivative (E (n+1))).eval x) x :=
      (E (n+1)).hasDerivAt x
    have h2 : HasDerivAt (fun y : ℝ => y^(n+2) * (E (n+1)).eval y⁻¹)
        ((((n+2:ℕ):ℝ)*x^(n+1)) * (E (n+1)).eval x⁻¹ +
          x^(n+2) * ((derivative (E (n+1))).eval x⁻¹ * (-(x^2)⁻¹))) x :=
      (hasDerivAt_pow (n+2) x).mul
        (((E (n+1)).hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx))
    have h3 : (fun y : ℝ => (E (n+1)).eval y) =ᶠ[nhds x]
        (fun y : ℝ => y^(n+2) * (E (n+1)).eval y⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using ih y hy
    have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
    have h5 := ih x hx
    rw [E]
    simp only [eval_add, eval_mul, eval_X, eval_sub, eval_one, eval_C]
    rw [h4, h5]
    generalize (E (n+1)).eval x⁻¹ = e
    generalize (derivative (E (n+1))).eval x⁻¹ = e'
    push_cast
    field_simp
    ring

theorem key_all (n : ℕ) (hn : 64 ≤ n) : KEY n := by
  intro x hx hW
  rcases le_or_gt (-1) x with h | h
  · have := key01 n hn (-x) (by linarith) (by linarith) (by rwa [neg_neg])
    rwa [neg_neg] at this
  · have hx0 : x ≠ 0 := hx.ne
    have hi : 0 < -x⁻¹ := by have := inv_lt_zero.2 hx; linarith
    have hi1 : -x⁻¹ ≤ 1 := by
      rw [← inv_neg]; exact inv_le_one_of_one_le₀ (by linarith)
    have K := key01 n hn (-x⁻¹) hi hi1
    rw [neg_neg] at K
    have hs : (n-1)/2 + n/2 + 1 = n := by omega
    have ha : 1 ≤ (n-1)/2 := by omega
    have hb : 1 ≤ n/2 := by omega
    unfold W at hW K
    generalize (n-1)/2 = a at *
    generalize n/2 = b at *
    obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
    subst hs
    simp only [eval_sub, eval_mul] at hW K ⊢
    rw [recip (a+1+(b+1)) x hx0, recip a x hx0, recip b x hx0] at hW
    rw [recip a x hx0, recip b x hx0, recip (a+1) x hx0, recip (b+1) x hx0,
      recip (a+1+(b+1)+1) x hx0]
    have hz : (E (a+1+(b+1)+1)).eval x⁻¹ - (E (a+1)).eval x⁻¹ * (E (b+1)).eval x⁻¹ = 0 := by
      have h2 : x^(a+b+4) * ((E (a+1+(b+1)+1)).eval x⁻¹ -
          (E (a+1)).eval x⁻¹ * (E (b+1)).eval x⁻¹) = 0 := by
        rw [← hW]; ring
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hx0)
    have hm := K hz
    have hp : 0 < |x^(a+b+5)| := abs_pos.2 (pow_ne_zero _ hx0)
    have h3 := mul_lt_mul_of_pos_left hm hp
    rw [← abs_mul, ← abs_mul] at h3
    refine lt_of_eq_of_lt (congrArg abs ?_) (lt_of_lt_of_eq h3 (congrArg abs ?_)) <;> ring

theorem key_free (P : ℕ → Polynomial ℝ) (h0 : P 0 = 1)
    (hE : ∀ n : ℕ, P (n+1) = Polynomial.X*(1-Polynomial.X)*Polynomial.derivative (P n) +
      Polynomial.C ((n:ℝ)+1) * Polynomial.X * P n)
    (n : ℕ) (hn : 64 ≤ n) (x : ℝ) (hx : x < 0)
    (hW : (P n - P ((n-1)/2) * P (n/2)).eval x = 0) :
    |(P ((n-1)/2) * P (n/2+1)).eval x| <
      |(P (n+1) - P ((n-1)/2+1) * P (n/2) - P ((n-1)/2) * P (n/2+1)).eval x| := by
  have e : P = E := by
    funext m
    induction m with
    | zero => rw [h0, E]
    | succ m ih => rw [hE, ih, E]
  subst e
  exact key_all n hn x hx hW

end Duk

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open Polynomial in
open Duk in
theorem solution (P : ℕ → Polynomial ℝ) (h0 : P 0 = 1)
    (hE : ∀ n : ℕ, P (n+1) = Polynomial.X*(1-Polynomial.X)*Polynomial.derivative (P n) +
      Polynomial.C ((n:ℝ)+1) * Polynomial.X * P n)
    (n : ℕ) (hn : 64 ≤ n) (x : ℝ) (hx : x < 0)
    (hW : (P n - P ((n-1)/2) * P (n/2)).eval x = 0) :
    |(P ((n-1)/2) * P (n/2+1)).eval x| <
      |(P (n+1) - P ((n-1)/2+1) * P (n/2) - P ((n-1)/2) * P (n/2+1)).eval x| := by
  first
  | exact Duk.key_free (P := P) (h0 := h0) (hE := hE) (n := n) (hn := hn) (x := x) (hx := hx) (hW := hW)
  | (apply Duk.key_free <;> assumption)
