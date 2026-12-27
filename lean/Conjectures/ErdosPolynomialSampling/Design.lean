/-
Sampling polynomials with all zeros on the unit circle: the optimal design (Theorem 1),
the explicit minimizers on a regular polygon, and the stability bound.
-/
import Conjectures.ErdosPolynomialSampling.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace ErdosPolynomialSampling

open Complex Polynomial Finset
open scoped Real

variable {n : ℕ}

/-! ### Sorting the samples -/

lemma exists_sorted (v : Fin (n + 1) → ℂ) (hv : ∀ j, ‖v j‖ = 1) (hinj : Function.Injective v) :
    ∃ (e : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1) → ℝ), IsSorted t ∧ ∀ j, v (e j) = w t j := by
  have hexp : ∀ j, exp (arg (v j) * I) = v j := fun j => by
    have := norm_mul_exp_arg_mul_I (v j)
    rwa [hv j, ofReal_one, one_mul] at this
  have hainj : Function.Injective fun j => arg (v j) := fun a b h => hinj (by
    rw [← hexp a, ← hexp b]; exact congrArg (fun x : ℝ => exp (x * I)) h)
  set e := Tuple.sort fun j => arg (v j)
  refine ⟨e, fun j => arg (v (e j)), ⟨?_, ?_⟩, fun j => (hexp _).symm⟩
  · exact (Tuple.monotone_sort fun j => arg (v j)).strictMono_of_injective
      (hainj.comp e.injective)
  · have h1 := (arg_mem_Ioc (v (e (Fin.last n)))).2
    have h2 := (arg_mem_Ioc (v (e 0))).1
    linarith

/-! ### Gaps -/

lemma sum_gaps (t : Fin (n + 1) → ℝ) : ∑ j, (nxt t j - t j) = 2 * π := by
  have h1 : ∀ j, nxt t j = t (j + 1) + if j = Fin.last n then 2 * π else 0 := by
    intro j
    unfold nxt
    split_ifs with h
    · rw [h, Fin.last_add_one]
    · rw [add_zero]
  have h2 : ∑ j, t (j + 1) = ∑ j, t j := Equiv.sum_comp (Equiv.addRight 1) t
  simp only [h1, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, h2]
  ring

/-- The angles of a regular polygon. -/
noncomputable def regT (n : ℕ) (t0 : ℝ) (j : Fin (n + 1)) : ℝ := t0 + 2 * π * j.val / (n + 1)

lemma regT_zero (t0 : ℝ) : regT n t0 0 = t0 := by simp [regT]

lemma isSorted_regT (t0 : ℝ) : IsSorted (regT n t0) := by
  constructor
  · intro a b h
    unfold regT
    have : (a.val : ℝ) < b.val := by exact_mod_cast h
    gcongr
  · rw [regT_zero]
    unfold regT
    have : 2 * π * ((Fin.last n).val : ℝ) / (n + 1) < 2 * π := by
      rw [div_lt_iff₀ (by positivity), Fin.val_last]
      nlinarith [Real.pi_pos]
    linarith

lemma nxt_regT (t0 : ℝ) (j : Fin (n + 1)) :
    nxt (regT n t0) j = regT n t0 j + 2 * π / (n + 1) := by
  unfold nxt
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  split_ifs with h
  · subst h; rw [regT_zero]; unfold regT; rw [Fin.val_last]; field_simp; ring
  · unfold regT
    rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)]; push_cast; ring

lemma eq_regT_of_gaps {t : Fin (n + 1) → ℝ} (h : ∀ j, nxt t j - t j = 2 * π / (n + 1)) :
    t = regT n (t 0) := by
  funext j
  induction j using Fin.induction with
  | zero => rw [regT_zero]
  | succ i ih =>
    have h1 := h i.castSucc
    rw [nxt, ite_eq_right (Fin.castSucc_lt_last i).ne, Fin.coeSucc_eq_succ] at h1
    have h2 : t i.succ = t i.castSucc + 2 * π / (n + 1) := by linarith
    rw [h2, ih]; unfold regT; rw [Fin.val_succ, Fin.val_castSucc]; push_cast; ring

lemma w_regT_pow (t0 : ℝ) (j : Fin (n + 1)) :
    w (regT n t0) j ^ (n + 1) = exp ((((n + 1 : ℝ) * t0 : ℝ)) * I) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold w regT
  rw [← exp_nat_mul]
  have : ((n + 1 : ℕ) : ℂ) * (((t0 + 2 * π * j.val / (n + 1) : ℝ) : ℂ) * I)
      = (((n + 1 : ℝ) * t0 : ℝ) : ℂ) * I + (j.val : ℤ) * (2 * π * I) := by
    push_cast; field_simp
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma absW_regT (t0 : ℝ) (j : Fin (n + 1)) : absW (regT n t0) j = n + 1 := by
  set t := regT n t0 with ht
  set u := exp ((((n + 1 : ℝ) * t0 : ℝ)) * I)
  have hinj := w_injective (isSorted_regT (n := n) t0)
  rw [← ht] at hinj
  have hnod : Lagrange.nodal univ (w t) = X ^ (n + 1) - C u := by
    have hm : (X ^ (n + 1) - C u).Monic := monic_X_pow_sub_C u (Nat.succ_ne_zero n)
    have hd : (X ^ (n + 1) - C u).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_X_pow_sub_C n.succ_pos u
    refine eq_of_degree_le_of_eval_index_eq (s := univ) (v := w t) hinj.injOn ?_ ?_ ?_ ?_
    · rw [Lagrange.degree_nodal]
    · rw [Lagrange.degree_nodal, hd, card_univ, Fintype.card_fin]
    · rw [Lagrange.nodal_monic.leadingCoeff, hm.leadingCoeff]
    · intro i _
      rw [Lagrange.eval_nodal_at_node (mem_univ i), eval_sub, eval_pow, eval_X, eval_C, ht,
        w_regT_pow, sub_self]
  have h1 := Lagrange.eval_nodal_derivative_eval_node_eq (v := w t) (mem_univ j)
  rw [hnod, Lagrange.eval_nodal] at h1
  have h2 : absW t j = ‖∏ k ∈ univ.erase j, (w t j - w t k)‖ := by
    rw [norm_prod]; rfl
  rw [h2, ← h1, derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C,
    eval_pow, eval_X, norm_mul, norm_pow, norm_w, one_pow, mul_one, Complex.norm_natCast]
  push_cast; ring

/-! ### The integral identity (5) -/

/-- Midpoint of the interval of directions belonging to gap `j`. -/
noncomputable def mid (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ := (t j + nxt t j) / 4 + π / 2

lemma abs_cos_seg {t : Fin (n + 1) → ℝ} (ht : IsSorted t) (j k : Fin (n + 1)) {s : ℝ}
    (h1 : t j / 2 + π / 2 ≤ s) (h2 : s ≤ nxt t j / 2 + π / 2) :
    |Real.cos (s - t k / 2)| = (if k ≤ j then -1 else 1) * Real.cos (s - t k / 2) := by
  split_ifs with h
  · have h3 := ht.1.monotone h
    have h4 := nxt_le ht j
    have h5 : t 0 ≤ t k := ht.1.monotone (Fin.zero_le _)
    have : Real.cos (s - t k / 2) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [abs_of_nonpos this, neg_one_mul]
  · have h3 := nxt_le_of_lt ht (not_le.1 h)
    have h4 := ht.lt_add k j
    have : 0 ≤ Real.cos (s - t k / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg this, one_mul]

variable {t lam : Fin (n + 1) → ℝ}

/-- On each segment `h` is a single harmonic. -/
lemma h_seg (ht : IsSorted t) (lam : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ∃ D : ℝ, ∀ s ∈ Set.Icc (t j / 2 + π / 2) (nxt t j / 2 + π / 2),
      h t lam s = h t lam (mid t j) * Real.cos (s - mid t j) + D * Real.sin (s - mid t j) := by
  set c : Fin (n + 1) → ℝ := fun k => (lam k * absW t k)⁻¹ * (if k ≤ j then -1 else 1) with hc
  have key : ∀ s ∈ Set.Icc (t j / 2 + π / 2) (nxt t j / 2 + π / 2),
      h t lam s = ∑ k, c k * Real.cos (s - t k / 2) := by
    intro s hs
    refine sum_congr rfl fun k _ => ?_
    rw [abs_cos_seg ht j k hs.1 hs.2, hc]; ring
  have hm : mid t j ∈ Set.Icc (t j / 2 + π / 2) (nxt t j / 2 + π / 2) := by
    have := lt_nxt ht j
    unfold mid
    exact ⟨by linarith, by linarith⟩
  refine ⟨∑ k, -(c k * Real.sin (mid t j - t k / 2)), fun s hs => ?_⟩
  rw [key s hs, key _ hm, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show s - t k / 2 = (mid t j - t k / 2) + (s - mid t j) by ring, Real.cos_add]
  ring

lemma integral_h_seg (ht : IsSorted t) (lam : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ∫ s in (t j / 2 + π / 2)..(nxt t j / 2 + π / 2), h t lam s
      = 2 * (h t lam (mid t j) * Real.sin ((nxt t j - t j) / 4)) := by
  obtain ⟨D, hD⟩ := h_seg ht lam j
  have hab : t j / 2 + π / 2 ≤ nxt t j / 2 + π / 2 := by
    have := lt_nxt ht j; linarith
  rw [intervalIntegral.integral_congr (g := fun s => h t lam (mid t j) * Real.cos (s - mid t j)
      + D * Real.sin (s - mid t j)) (by rw [Set.uIcc_of_le hab]; exact hD),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_sub_right,
    integral_cos, integral_sin,
    show t j / 2 + π / 2 - mid t j = -((nxt t j - t j) / 4) by unfold mid; ring,
    show nxt t j / 2 + π / 2 - mid t j = (nxt t j - t j) / 4 by unfold mid; ring,
    Real.sin_neg, Real.cos_neg]
  ring

lemma integral_abs_cos (x u : ℝ) : ∫ s in u..(u + π), |Real.cos (s - x)| = 2 := by
  have hp : Function.Periodic (fun s => |Real.cos (s - x)|) π := by
    intro s
    change |Real.cos (s + π - x)| = |Real.cos (s - x)|
    rw [show s + π - x = s - x + π by ring, Real.cos_add_pi, abs_neg]
  rw [hp.intervalIntegral_add_eq u (x - π / 2),
    intervalIntegral.integral_comp_sub_right (fun s => |Real.cos s|),
    show x - π / 2 - x = -(π / 2) by ring, show x - π / 2 + π - x = π / 2 by ring]
  have hpi := Real.pi_pos
  rw [intervalIntegral.integral_congr (g := Real.cos) (fun s hs => by
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hs)), integral_cos, Real.sin_neg,
    Real.sin_pi_div_two]
  norm_num

lemma integral_identity (ht : IsSorted t) (lam : Fin (n + 1) → ℝ) :
    ∑ j, h t lam (mid t j) * Real.sin ((nxt t j - t j) / 4) = ∑ j, (lam j * absW t j)⁻¹ := by
  set U : ℕ → ℝ := fun k =>
    if hk : k < n + 1 then t ⟨k, hk⟩ / 2 + π / 2 else t 0 / 2 + π / 2 + π with hU
  have hc : Continuous (h t lam) := by unfold h; fun_prop
  have hU0 : U 0 = t 0 / 2 + π / 2 := by simp [hU]
  have hUN : U (n + 1) = U 0 + π := by
    rw [hU0]; simp only [hU, lt_irrefl, dite_false]
  have hUj : ∀ j : Fin (n + 1), U j.val = t j / 2 + π / 2 := by
    intro j; simp only [hU, j.isLt, dite_true, Fin.eta]
  have hUs : ∀ j : Fin (n + 1), U (j.val + 1) = nxt t j / 2 + π / 2 := by
    intro j
    unfold nxt
    split_ifs with hj
    · rw [hj, Fin.val_last, hUN, hU0]; ring
    · have h1 := Fin.val_lt_last hj
      have h2 : j.val + 1 < n + 1 := by omega
      simp only [hU, h2, dite_true]
      congr 3; apply Fin.ext
      rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hj)]
  have h1 : ∫ s in (U 0)..(U (n + 1)), h t lam s = 2 * ∑ j, (lam j * absW t j)⁻¹ := by
    rw [hUN]
    unfold h
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous _).intervalIntegrable _ _, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_abs_cos, mul_comm]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := h t lam) (a := U) (n := n + 1) (fun k _ => hc.intervalIntegrable _ _)
  rw [h1, sum_range] at h2
  have h3 : ∀ j : Fin (n + 1), ∫ s in (U j.val)..(U (j.val + 1)), h t lam s
      = 2 * (h t lam (mid t j) * Real.sin ((nxt t j - t j) / 4)) := by
    intro j; rw [hUj, hUs, integral_h_seg ht]
  rw [sum_congr rfl fun j _ => h3 j, ← mul_sum] at h2
  linarith

lemma sum_sin_le (ht : IsSorted t) :
    ∑ j, Real.sin ((nxt t j - t j) / 4) ≤ (n + 1) * Real.sin (π / (2 * (n + 1))) ∧
    ((∃ j, nxt t j - t j ≠ 2 * π / (n + 1)) →
      ∑ j, Real.sin ((nxt t j - t j) / 4) < (n + 1) * Real.sin (π / (2 * (n + 1)))) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hmem : ∀ j ∈ (univ : Finset (Fin (n + 1))), (nxt t j - t j) / 4 ∈ Set.Icc 0 π := by
    intro j _
    have h1 := lt_nxt ht j
    have h2 := nxt_le ht j
    have h3 : t 0 ≤ t j := ht.1.monotone (Fin.zero_le _)
    have := Real.pi_pos
    exact ⟨by linarith, by linarith⟩
  have h1 : ∑ _j : Fin (n + 1), ((n : ℝ) + 1)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one,
      mul_inv_cancel₀ hn.ne']
  have h2 : ∑ j, ((n : ℝ) + 1)⁻¹ • ((nxt t j - t j) / 4) = π / (2 * (n + 1)) := by
    rw [← smul_sum, ← sum_div, sum_gaps, smul_eq_mul]; field_simp; ring
  have h3 : ∑ j, ((n : ℝ) + 1)⁻¹ • Real.sin ((nxt t j - t j) / 4)
      = ((n : ℝ) + 1)⁻¹ * ∑ j, Real.sin ((nxt t j - t j) / 4) := by
    rw [← smul_sum, smul_eq_mul]
  have conv : ∀ a b : ℝ, ((n : ℝ) + 1)⁻¹ * a ≤ b ↔ a ≤ (n + 1) * b := fun a b => by
    rw [inv_mul_le_iff₀ hn]
  constructor
  · have := strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t := univ)
      (w := fun _ => ((n : ℝ) + 1)⁻¹) (p := fun j => (nxt t j - t j) / 4)
      (fun _ _ => by positivity) h1 hmem
    rw [h2, h3] at this
    exact (conv _ _).1 this
  · rintro ⟨j, hj⟩
    have hne : ∃ a ∈ (univ : Finset (Fin (n + 1))), ∃ b ∈ (univ : Finset (Fin (n + 1))),
        (nxt t a - t a) / 4 ≠ (nxt t b - t b) / 4 := by
      by_contra hc
      push Not at hc
      apply hj
      have : ∑ k, (nxt t k - t k) = ∑ _k : Fin (n + 1), (nxt t j - t j) :=
        sum_congr rfl fun k _ => by
          have := hc k (mem_univ _) j (mem_univ _); linarith
      rw [sum_gaps, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one] at this
      rw [eq_div_iff hn.ne']; linarith
    have := strictConcaveOn_sin_Icc.lt_map_sum (t := univ)
      (w := fun _ => ((n : ℝ) + 1)⁻¹) (p := fun j => (nxt t j - t j) / 4)
      (fun _ _ => by positivity) h1 hmem hne
    rw [h2, h3, inv_mul_lt_iff₀ hn] at this
    exact this

/-- Inequality (5), strict for unequal gaps. -/
theorem sum_c_le (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ} (hs : IsMax t lam s) :
    ∑ j, (lam j * absW t j)⁻¹ ≤ h t lam s * ((n + 1) * Real.sin (π / (2 * (n + 1)))) ∧
    ((∃ j, nxt t j - t j ≠ 2 * π / (n + 1)) →
      ∑ j, (lam j * absW t j)⁻¹ < h t lam s * ((n + 1) * Real.sin (π / (2 * (n + 1))))) := by
  have hR := h_pos hlam ht hs
  have h1 : ∑ j, (lam j * absW t j)⁻¹ ≤ h t lam s * ∑ j, Real.sin ((nxt t j - t j) / 4) := by
    rw [← integral_identity ht, mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hs _) ?_
    have h1 := lt_nxt ht j
    have h2 := nxt_le ht j
    have h3 : t 0 ≤ t j := ht.1.monotone (Fin.zero_le _)
    have := Real.pi_pos
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left (sum_sin_le ht).1 hR.le), fun hne =>
    h1.trans_lt (mul_lt_mul_of_pos_left ((sum_sin_le ht).2 hne) hR)⟩

lemma sharp_pos (n : ℕ) : 0 < ((n : ℝ) + 1) * Real.sin (π / (2 * (n + 1))) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ### Regular polygons with constant weights -/

/-- `∑ |cos (x - π k / N)|`. -/
noncomputable def cosSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), |Real.cos (x - π * k.val / (n + 1))|

lemma abs_cos_int (x : ℝ) (m : ℤ) : |Real.cos (x + m * π)| = |Real.cos x| := by
  rw [Real.cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

lemma cosSum_neg (x : ℝ) : cosSum n (-x) = cosSum n x := by
  unfold cosSum
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k => ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Equiv.neg_apply, Fin.val_neg, ← Real.cos_neg, neg_sub, sub_neg_eq_add]
  split_ifs with h
  · subst h; simp
  · rw [Nat.cast_sub k.isLt.le]
    have : x - π * ((((n + 1 : ℕ)) : ℝ) - k.val) / (n + 1)
        = π * k.val / (n + 1) + x + ((-1 : ℤ) : ℝ) * π := by
      push_cast; field_simp; ring
    rw [this, abs_cos_int]

lemma cosSum_shift (x : ℝ) : cosSum n (x + π / (n + 1)) = cosSum n x := by
  unfold cosSum
  refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun k => ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Equiv.subRight_apply]
  by_cases h : k = 0
  · subst h
    rw [show (0 : Fin (n + 1)) - 1 = Fin.last n from
      sub_eq_of_eq_add (Fin.last_add_one n).symm, Fin.val_last]
    have : x + π / (n + 1) - π * ((0 : Fin (n + 1)).val : ℝ) / (n + 1)
        = x - π * (n : ℝ) / (n + 1) + ((1 : ℤ) : ℝ) * π := by
      rw [Fin.val_zero]; push_cast; field_simp; ring
    rw [this, abs_cos_int]
  · have : 1 ≤ k.val := Nat.one_le_iff_ne_zero.2 fun h0 => h (Fin.ext h0)
    rw [Fin.val_sub_one_of_ne_zero h, Nat.cast_sub this]; congr 2; push_cast; ring

lemma cosSum_periodic : Function.Periodic (cosSum n) (π / (n + 1)) := cosSum_shift

lemma h_regT (t0 c s : ℝ) :
    h (regT n t0) (fun _ => c) s = (c * (n + 1))⁻¹ * cosSum n (s - t0 / 2) := by
  unfold h cosSum
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [absW_regT]; congr 3; unfold regT; ring

lemma h_regT_shift (t0 c s : ℝ) (m : ℤ) :
    h (regT n t0) (fun _ => c) (s + m * (π / (n + 1))) = h (regT n t0) (fun _ => c) s := by
  rw [h_regT, h_regT, add_sub_right_comm]
  congr 1
  exact cosSum_periodic.int_mul m _

lemma mid_regT (t0 : ℝ) (j : Fin (n + 1)) :
    mid (regT n t0) j = mid (regT n t0) 0 + (j.val : ℤ) * (π / (n + 1)) := by
  unfold mid
  rw [nxt_regT, nxt_regT, regT_zero]; unfold regT; push_cast; ring

lemma mid_regT_zero (t0 : ℝ) :
    mid (regT n t0) 0 = t0 / 2 + π / 2 + π / (2 * (n + 1)) := by
  unfold mid
  rw [nxt_regT, regT_zero]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- The midpoints maximize `h` on a regular polygon, with value `1 / (c N sin (π / 2N))`. -/
lemma regular_max {c : ℝ} (hc : 0 < c) (t0 : ℝ) (j : Fin (n + 1)) :
    IsMax (regT n t0) (fun _ => c) (mid (regT n t0) j) ∧
    h (regT n t0) (fun _ => c) (mid (regT n t0) j)
      = (c * ((n + 1) * Real.sin (π / (2 * (n + 1)))))⁻¹ := by
  set t := regT n t0 with htdef
  set lam : Fin (n + 1) → ℝ := fun _ => c with hlamdef
  have ht : IsSorted t := isSorted_regT t0
  have hn : (0 : ℝ) < n + 1 := by positivity
  set δ := π / (2 * ((n : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδπ : δ < π := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set m := mid t 0 with hm
  have hm0 : m = t0 / 2 + π / 2 + δ := mid_regT_zero t0
  have hj : h t lam (mid t j) = h t lam m := by
    rw [htdef, mid_regT, hlamdef, h_regT_shift]
  have hlo : t 0 / 2 + π / 2 = m - δ := by rw [hm0, htdef, regT_zero]; ring
  have hhi : nxt t 0 / 2 + π / 2 = m + δ := by
    rw [hm0, htdef, nxt_regT, regT_zero, hδ]; field_simp; ring
  have hsym : ∀ y, h t lam (m + y) = h t lam (m - y) := by
    intro y
    rw [htdef, hlamdef, h_regT, h_regT]
    congr 1
    rw [← cosSum_neg (m - y - t0 / 2)]
    have : m + y - t0 / 2 = -(m - y - t0 / 2) + ((n + 1 : ℕ) + 1 : ℕ) * (π / (n + 1)) := by
      rw [hm0, hδ]; push_cast; field_simp; ring
    rw [this]
    exact cosSum_periodic.nat_mul _ _
  obtain ⟨D, hD⟩ := h_seg ht lam 0
  rw [← hm, hlo, hhi] at hD
  have hD0 : D = 0 := by
    have h1 := hD (m + δ) ⟨by linarith, le_rfl⟩
    have h2 := hD (m - δ) ⟨le_rfl, by linarith⟩
    rw [hsym, h2, show m - δ - m = -δ by ring, show m + δ - m = δ by ring, Real.sin_neg,
      Real.cos_neg] at h1
    have : D * Real.sin δ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ).ne'
  have hle : ∀ s, h t lam s ≤ h t lam m := by
    intro s
    have hp : Function.Periodic (h t lam) (π / (n + 1)) := by
      intro x
      have := h_regT_shift (n := n) t0 c x 1
      rwa [Int.cast_one, one_mul] at this
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico (show 0 < π / (n + 1) by positivity) s (m - δ)
    have h2δ : m - δ + π / (n + 1) = m + δ := by rw [hδ]; field_simp; ring
    rw [h2δ] at hy
    rw [e, hD y (Set.Ico_subset_Icc_self hy), hD0, zero_mul, add_zero]
    refine mul_le_of_le_one_right ?_ (Real.cos_le_one _)
    exact sum_nonneg fun k _ => mul_nonneg
      (inv_nonneg.2 (mul_nonneg hc.le (absW_pos ht k).le)) (abs_nonneg _)
  refine ⟨fun s => (hle s).trans_eq hj.symm, ?_⟩
  have hI := integral_identity ht lam
  have hsum : ∑ k : Fin (n + 1), h t lam (mid t k) * Real.sin ((nxt t k - t k) / 4)
      = (n + 1) * (h t lam m * Real.sin δ) := by
    have : ∀ k : Fin (n + 1), h t lam (mid t k) * Real.sin ((nxt t k - t k) / 4)
        = h t lam m * Real.sin δ := by
      intro k
      have e1 : h t lam (mid t k) = h t lam m := by
        rw [htdef, mid_regT, hlamdef, h_regT_shift]
      have e2 : (nxt t k - t k) / 4 = δ := by
        rw [htdef, nxt_regT, hδ]; field_simp; ring
      rw [e1, e2]
    rw [sum_congr rfl fun k _ => this k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add_one]
  have hcs : ∑ k, (lam k * absW t k)⁻¹ = c⁻¹ := by
    have : ∀ k, (lam k * absW t k)⁻¹ = c⁻¹ * ((n : ℝ) + 1)⁻¹ := fun k => by
      rw [htdef, hlamdef, absW_regT, mul_inv]
    rw [sum_congr rfl fun k _ => this k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add_one]
    field_simp
  rw [hsum, hcs] at hI
  rw [hj]
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  refine eq_inv_of_mul_eq_one_left ?_
  have := congrArg (fun x => c * x) hI
  simp only [mul_inv_cancel₀ hc.ne'] at this
  linear_combination this

/-! ### Theorem 1: the minimizers on a regular polygon -/

lemma sign_at_mid (t0 : ℝ) (i : Fin (n + 1)) :
    ∀ j ≠ i, 0 < Real.cos (mid (regT n t0) i - regT n t0 j / 2)
      * Real.cos (mid (regT n t0) i - nxt (regT n t0) j / 2) := by
  set t := regT n t0
  have ht : IsSorted t := isSorted_regT t0
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hneg : Real.cos (mid t i - t i / 2) * Real.cos (mid t i - nxt t i / 2) < 0 := by
    set δ := π / (2 * ((n : ℝ) + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδπ : δ ≤ π / 2 := by
      rw [hδ, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h1 : mid t i - t i / 2 = δ + π / 2 := by
      unfold mid; rw [show nxt t i = t i + 2 * π / (n + 1) from nxt_regT t0 i, hδ]; field_simp; ring
    have h2 : mid t i - nxt t i / 2 = π / 2 - δ := by
      unfold mid; rw [show nxt t i = t i + 2 * π / (n + 1) from nxt_regT t0 i, hδ]; field_simp; ring
    rw [h1, h2, Real.cos_add_pi_div_two, Real.cos_pi_div_two_sub]
    have : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
    nlinarith
  intro j hj
  have hc := cos_ne_zero (lam := fun _ => 1) (fun _ => one_pos) ht
    (regular_max (n := n) one_pos t0 i).1
  obtain ⟨i', hi'⟩ := exists_omitted ht hc
  have : i = i' := by
    by_contra h
    exact (hi' i h).not_gt hneg
  exact hi' j (this ▸ hj)

/-- On a regular polygon there is exactly one minimizer for each omitted gap, and there are
no others. -/
theorem regular_minimizers {c : ℝ} (hc : 0 < c) (t0 : ℝ) :
    ∃ P : Fin (n + 1) → ℂ[X], Function.Injective P ∧
      (∀ i, OmitsGap (regT n t0) i (P i)) ∧
      ∀ Q, IsMinimizer (regT n t0) (fun _ => c) Q ↔ ∃ i, Q = P i := by
  set t := regT n t0
  set lam : Fin (n + 1) → ℝ := fun _ => c
  have ht : IsSorted t := isSorted_regT t0
  have hlam : ∀ j, 0 < lam j := fun _ => hc
  have hmax : ∀ i, IsMax t lam (mid t i) := fun i => (regular_max hc t0 i).1
  set P : Fin (n + 1) → ℂ[X] := fun i => Pmin t lam (mid t i) with hP
  have hom : ∀ i, OmitsGap t i (P i) := fun i =>
    Pmin_omits hlam ht (hmax i) (sign_at_mid t0 i)
  have h2 := theorem_two hlam ht (hmax 0)
  have hmin : ∀ i, IsMinimizer t lam (P i) := fun i => (h2.2.2.1 _).2 ⟨_, hmax i, rfl⟩
  refine ⟨P, fun a b hab => ?_, hom, fun Q => ⟨fun hQ => ?_, ?_⟩⟩
  · exact (hom a).unique ht (show OmitsGap t b (P a) by rw [hab]; exact hom b)
  · obtain ⟨i, hi⟩ := (h2.2.2.2.1 Q hQ).2
    exact ⟨i, h2.2.2.2.2 Q (P i) i hQ (hmin i) hi (hom i)⟩
  · rintro ⟨i, rfl⟩
    exact hmin i

/-! ### The formula (6) -/

/-- The polynomial of formula (6). -/
noncomputable def P0 (n : ℕ) : ℂ[X] :=
  C (((-1) ^ n * Real.sin (π / (2 * (n + 1))) : ℝ) : ℂ) *
    ∑ k ∈ range (n + 1),
      C (((-1) ^ k / Real.sin ((2 * k + 1) * π / (2 * (n + 1))) : ℝ) : ℂ) * X ^ k

/-- The grid used in formula (6): `t_j = (2 j - n) π / N`. -/
noncomputable def t6 (n : ℕ) : Fin (n + 1) → ℝ := regT n (-(n * π / (n + 1)))

lemma t6_apply (j : Fin (n + 1)) : t6 n j = (2 * j.val - n) * π / (n + 1) := by
  unfold t6 regT; ring

lemma sin_odd_pos {k : ℕ} (hk : k < n + 1) :
    0 < Real.sin ((2 * k + 1) * π / (2 * (n + 1))) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hk
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

lemma coeff_sum_eq {k : ℕ} (hk : k < n + 1) :
    ∑ l : Fin (n + 1), exp (((-((k + 1 / 2) * t6 n l) : ℝ)) * I)
      = (((-1) ^ k / Real.sin ((2 * k + 1) * π / (2 * (n + 1))) : ℝ) : ℂ) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hnc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  set θ : ℝ := (2 * k + 1) * π / (n + 1) with hθ
  set q : ℂ := exp (((-θ : ℝ)) * I) with hq
  have hsin := sin_odd_pos (n := n) hk
  have hθ2 : (2 * k + 1) * π / (2 * (n + 1)) = θ / 2 := by
    rw [hθ, div_div, mul_comm ((n : ℝ) + 1) 2]
  rw [hθ2] at hsin ⊢
  have hterm : ∀ l : Fin (n + 1), exp (((-((k + 1 / 2) * t6 n l) : ℝ)) * I)
      = exp (((n * θ / 2 : ℝ)) * I) * q ^ l.val := by
    intro l
    rw [hq, ← exp_nat_mul, ← exp_add, t6_apply, hθ]
    congr 1; push_cast; field_simp; ring
  have hq1 : q - 1 = -(2 * I * exp (((-θ / 2 : ℝ)) * I) * (Real.sin (θ / 2) : ℂ)) := by
    have := exp_sub_exp (-θ) 0
    have hs : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by rw [neg_div, Real.sin_neg]
    rw [ofReal_zero, zero_mul, exp_zero, add_zero, sub_zero, hs, ofReal_neg (Real.sin _),
      mul_neg] at this
    rw [hq, this]
  have hq1' : q - 1 ≠ 0 := by
    rw [hq1]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (exp_ne_zero _)) (ofReal_ne_zero.2 hsin.ne'))
  have hqN : q ^ (n + 1) = -1 := by
    rw [hq, ← exp_nat_mul]
    have : ((n + 1 : ℕ) : ℂ) * (((-θ : ℝ) : ℂ) * I) = (-(k + 1) : ℤ) * (2 * π * I) + π * I := by
      rw [hθ]; push_cast; field_simp; ring
    rw [this, exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_pi_mul_I]
  have hkey : exp (((n * θ / 2 : ℝ)) * I) * exp (((θ / 2 : ℝ)) * I) = (-1) ^ k * I := by
    rw [← exp_add]
    have : (((n * θ / 2 : ℝ)) : ℂ) * I + ((θ / 2 : ℝ) : ℂ) * I
        = (k : ℕ) * (π * I) + π / 2 * I := by
      rw [hθ]; push_cast; field_simp
    rw [this, exp_add, exp_nat_mul, exp_pi_mul_I, exp_pi_div_two_mul_I]
  have hinv : exp (((-θ / 2 : ℝ)) * I) * exp (((θ / 2 : ℝ)) * I) = 1 := by
    rw [← exp_add, ← add_mul, ← ofReal_add, neg_div, neg_add_cancel, ofReal_zero, zero_mul,
      exp_zero]
  rw [sum_congr rfl fun l _ => hterm l, ← mul_sum, Fin.sum_univ_eq_sum_range (fun l => q ^ l),
    geom_sum_eq (sub_ne_zero.1 hq1'), hqN, ← mul_div_assoc, div_eq_iff hq1', hq1,
    ofReal_div ((-1) ^ k)]
  have hs0 : (Real.sin (θ / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hsin.ne'
  have e : ((((-1) ^ k : ℝ)) : ℂ) = (-1) ^ k := by push_cast; rfl
  rw [e]
  field_simp
  push_cast at hinv hkey ⊢
  rw [show I * -((θ : ℂ) / 2) = -(θ : ℂ) / 2 * I by ring]
  linear_combination (2 * exp ((n * θ / 2 : ℂ) * I)) * hinv
    - (2 * exp ((-θ / 2 : ℂ) * I)) * hkey

lemma Pmin_zero_eq : Pmin (t6 n) (fun _ => 1) 0 = P0 n := by
  set t := t6 n with htdef
  have ht : IsSorted t := isSorted_regT _
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hnc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  set a : ℕ → ℂ := fun k =>
    (((-1) ^ k / Real.sin ((2 * k + 1) * π / (2 * (n + 1))) : ℝ) : ℂ) / (n + 1) with ha
  set Qc : ℂ[X] := ∑ k ∈ range (n + 1), C (a k) * X ^ k with hQc
  have hcoeff : Qc.coeff n = a n := by
    rw [hQc, finsetSum_coeff, sum_eq_single n]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hk
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hk)]
    · simp
  have hdeg : Qc.degree < ((n + 1 : ℕ)) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2
      fun k hk => ?_)
    exact (degree_C_mul_X_pow_le k (a k)).trans_lt (by exact_mod_cast mem_range.1 hk)
  have horth : ∀ j l : Fin (n + 1),
      ∑ k ∈ range (n + 1), (w t j * (w t l)⁻¹) ^ k = if j = l then ((n : ℂ) + 1) else 0 := by
    intro j l
    split_ifs with h
    · subst h
      rw [mul_inv_cancel₀ (show w t j ≠ 0 from exp_ne_zero _)]; simp
    · have hne : w t j * (w t l)⁻¹ - 1 ≠ 0 := by
        rw [sub_ne_zero, Ne, mul_inv_eq_one₀ (show w t l ≠ 0 from exp_ne_zero _)]
        exact fun e => h (w_injective ht e)
      have hpow : (w t j * (w t l)⁻¹) ^ (n + 1) = 1 := by
        rw [mul_pow, inv_pow, htdef, t6, w_regT_pow, w_regT_pow,
          mul_inv_cancel₀ (exp_ne_zero _)]
      rw [geom_sum_eq (sub_ne_zero.1 hne), hpow, sub_self, zero_div]
  have hnode : ∀ j, Qc.eval (w t j) = exp (((-(t j / 2) : ℝ)) * I) := by
    intro j
    have hak : ∀ k ∈ range (n + 1), a k * w t j ^ k
        = (∑ l, exp (((-(t l / 2) : ℝ)) * I) * (w t j * (w t l)⁻¹) ^ k) / (n + 1) := by
      intro k hk
      rw [ha]
      simp only
      rw [← coeff_sum_eq (mem_range.1 hk), div_mul_eq_mul_div, sum_mul]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      have : exp (((-((k + 1 / 2) * t6 n l) : ℝ)) * I)
          = exp (((-(t l / 2) : ℝ)) * I) * (w t l)⁻¹ ^ k := by
        rw [w, ← exp_neg, ← exp_nat_mul, ← exp_add, ← htdef]; congr 1; push_cast; ring
      rw [this, mul_pow]; ring
    have h1 : Qc.eval (w t j) = ∑ k ∈ range (n + 1), a k * w t j ^ k := by
      rw [hQc, eval_finsetSum]
      exact sum_congr rfl fun k _ => by rw [eval_mul, eval_C, eval_pow, eval_X]
    rw [h1, sum_congr rfl hak, ← sum_div, sum_comm, div_eq_iff hnc]
    rw [sum_congr rfl fun l _ => by rw [← mul_sum, horth j l, mul_ite, mul_zero]]
    rw [sum_ite_eq, ite_eq_left (mem_univ j)]
  have hcos : ∀ j, 0 < Real.cos (0 - t j / 2) := by
    intro j
    rw [zero_sub, Real.cos_neg]
    have h1 : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    have h2 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    rw [htdef, t6_apply]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · rw [div_div, neg_lt, ← neg_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    · rw [div_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
  have hQ : Q t (ext4 t (fun _ => 1) 0) = C (I ^ n) * Qc := by
    refine (Lagrange.eq_interpolate_of_eval_eq _ (w_injective ht).injOn ?_ fun j _ => ?_).symm
    · rw [degree_C_mul (pow_ne_zero _ I_ne_zero), card_univ, Fintype.card_fin]; exact hdeg
    · rw [eval_mul, eval_C, hnode]
      have hb : ext4 t (fun _ => 1) 0 j = (-1) ^ (n - j.val) := by
        rw [ext4, alt, sg, ite_eq_left (hcos j).le, inv_one, mul_one, mul_one]
      have hI : I ^ n = exp ((n : ℕ) * (π / 2 * I)) := by
        rw [exp_nat_mul, exp_pi_div_two_mul_I]
      have hm1 : ((-1 : ℂ)) ^ (n - j.val) = exp (((n - j.val : ℕ)) * (π * I)) := by
        rw [exp_nat_mul, exp_pi_mul_I]
      rw [hb, hI]
      push_cast
      rw [hm1, ← exp_add, ← exp_add]
      congr 1
      rw [htdef, t6_apply, Nat.cast_sub (Nat.lt_succ_iff.1 j.isLt)]
      push_cast; field_simp; ring
  have hL : L t (ext4 t (fun _ => 1) 0) = I ^ n * a n := by
    rw [L, hQ, coeff_C_mul, hcoeff]
  have hsn : Real.sin ((2 * n + 1) * π / (2 * (n + 1))) = Real.sin (π / (2 * (n + 1))) := by
    rw [← Real.sin_pi_sub]; congr 1; field_simp; ring
  have hs0 : Real.sin (π / (2 * (n + 1))) ≠ 0 := by
    rw [← hsn]; exact (sin_odd_pos (n := n) n.lt_succ_self).ne'
  have han : (a n)⁻¹ = (((-1) ^ n * Real.sin (π / (2 * (n + 1))) : ℝ) : ℂ) * (n + 1) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [ha]
    simp only
    rw [hsn]
    have hs0' : (Real.sin (π / (2 * (n + 1))) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0
    have h2 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [ofReal_mul, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one]
    field_simp
    linear_combination h2
  have hPQ : Pmin t (fun _ => 1) 0 = C (a n)⁻¹ * Qc := by
    rw [Pmin, normQ, hL, hQ, ← mul_assoc, ← C_mul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero _ I_ne_zero), one_mul]
  rw [hPQ, han, P0, C_mul, mul_assoc, hQc, mul_sum (s := range (n + 1)) (a := C ((n : ℂ) + 1))]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← C_mul, ha]
  simp only
  rw [mul_div_cancel₀ _ hnc]

lemma isMax_zero_t6 : IsMax (t6 n) (fun _ => 1) 0 := by
  have h1 := (regular_max (n := n) one_pos (-(n * π / (n + 1))) (Fin.last n)).1
  have hm : mid (t6 n) (Fin.last n) = 0 + π := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold t6 mid
    rw [nxt_regT]; unfold regT; rw [Fin.val_last]; field_simp; ring
  unfold t6 at hm ⊢
  rw [hm] at h1
  intro s
  have := h1 s
  rwa [h_periodic] at this

/-- **Formula (6)**: on the grid `t_j = (2 j - n) π / N` with unit weights, `P0 n` is a
minimizer, and it is the only one omitting the gap through `-1`. -/
theorem formula_six :
    IsMinimizer (t6 n) (fun _ => 1) (P0 n) ∧ OmitsGap (t6 n) (Fin.last n) (P0 n) ∧
    ∀ Q, IsMinimizer (t6 n) (fun _ => 1) Q → OmitsGap (t6 n) (Fin.last n) Q → Q = P0 n := by
  have ht : IsSorted (t6 n) := isSorted_regT _
  have hlam : ∀ _j : Fin (n + 1), (0 : ℝ) < 1 := fun _ => one_pos
  have h2 := theorem_two hlam ht (isMax_zero_t6 (n := n))
  have hmin : IsMinimizer (t6 n) (fun _ => 1) (P0 n) :=
    (h2.2.2.1 _).2 ⟨0, isMax_zero_t6, Pmin_zero_eq.symm⟩
  have hom : OmitsGap (t6 n) (Fin.last n) (P0 n) := by
    rw [← Pmin_zero_eq]
    refine Pmin_omits hlam ht isMax_zero_t6 fun j hj => ?_
    have hcos : ∀ x : ℝ, -π < x → x < π → 0 < Real.cos (0 - x / 2) := by
      intro x h1 h2
      rw [zero_sub, Real.cos_neg]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hrange : ∀ k : Fin (n + 1), -π < t6 n k ∧ t6 n k < π := by
      intro k
      have h1 : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
      have h2 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      have hn : (0 : ℝ) < n + 1 := by positivity
      rw [t6_apply, lt_div_iff₀ hn, div_lt_iff₀ hn]
      constructor <;> nlinarith [Real.pi_pos]
    refine mul_pos (hcos _ (hrange j).1 (hrange j).2) ?_
    rw [nxt, ite_eq_right hj]
    exact hcos _ (hrange _).1 (hrange _).2
  exact ⟨hmin, hom, fun Q hQ ho => h2.2.2.2.2 Q (P0 n) _ hQ hmin ho hom⟩

/-! ### Rotations -/

/-- Rotation of the zeros of a degree `n` monic polynomial by `ζ`. -/
noncomputable def rot (n : ℕ) (ζ : ℂ) (P : ℂ[X]) : ℂ[X] := C (ζ ^ n) * P.comp (C ζ⁻¹ * X)

lemma rot_eval (n : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) (P : ℂ[X]) (x : ℂ) :
    (rot n ζ P).eval (ζ * x) = ζ ^ n * P.eval x := by
  simp [rot, hζ]

lemma isAdm_rot {ζ : ℂ} (hζ : ‖ζ‖ = 1) {P : ℂ[X]} (hP : IsAdm n P) : IsAdm n (rot n ζ P) := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ one_pos)
  obtain ⟨z, hz, rfl⟩ := hP
  refine ⟨fun i => ζ * z i, fun i => by rw [norm_mul, hζ, one_mul, hz], ?_⟩
  have hfac : ∀ i : Fin n, C ζ * (X - C (z i)).comp (C ζ⁻¹ * X) = X - C (ζ * z i) := by
    intro i
    rw [sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ hζ0,
      C_1, one_mul]
  rw [rot, Polynomial.prod_comp, C_pow, ← prod_congr rfl fun i _ => hfac i, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin]

lemma rot_coeff (n : ℕ) (ζ : ℂ) (P : ℂ[X]) (k : ℕ) :
    (rot n ζ P).coeff k = ζ ^ n * (P.coeff k * ζ⁻¹ ^ k) := by
  rw [rot, coeff_C_mul, comp_C_mul_X_coeff]

lemma rot_rot_inv (n : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) (P : ℂ[X]) : rot n ζ⁻¹ (rot n ζ P) = P := by
  ext k
  rw [rot_coeff, rot_coeff, inv_inv, inv_pow, inv_pow]
  field_simp

/-- Rotating the samples rotates the minimizers. `σ` records the relabelling. -/
lemma isMinimizer_rot {t t' : Fin (n + 1) → ℝ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (σ : Equiv.Perm (Fin (n + 1))) (hw : ∀ j, w t' (σ j) = ζ * w t j) {lam : ℝ} {P : ℂ[X]}
    (hP : IsMinimizer t (fun _ => lam) P) : IsMinimizer t' (fun _ => lam) (rot n ζ P) := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ one_pos)
  have key : ∀ (Q : ℂ[X]) (j), ‖(rot n ζ Q).eval (w t' (σ j))‖ = ‖Q.eval (w t j)‖ := by
    intro Q j
    rw [hw, rot_eval n hζ0, norm_mul, norm_pow, hζ, one_pow, one_mul]
  refine ⟨isAdm_rot hζ hP.1, fun P' hP' M hM j => ?_⟩
  obtain ⟨k, rfl⟩ := σ.surjective j
  rw [key]
  refine hP.2 (rot n ζ⁻¹ P') (isAdm_rot (by rw [norm_inv, hζ, inv_one]) hP') M (fun m => ?_) k
  have := key (rot n ζ⁻¹ P') m
  have e : rot n ζ (rot n ζ⁻¹ P') = P' := by
    conv_lhs => arg 2; rw [← inv_inv ζ]
    rw [inv_inv ζ⁻¹ |>.symm] at *
    simpa using rot_rot_inv n (inv_ne_zero hζ0) P'
  rw [e] at this
  rw [← this]
  exact hM _

lemma w_regT_rot (t0 : ℝ) (l j : Fin (n + 1)) :
    w (regT n t0) (j + l) = exp (((2 * π * l.val / (n + 1) : ℝ)) * I) * w (regT n t0) j := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold w regT
  rw [← exp_add]
  have hv : (j + l).val + (n + 1) * ((j.val + l.val) / (n + 1)) = j.val + l.val := by
    rw [Fin.val_add]; exact Nat.mod_add_div _ _
  set q := (j.val + l.val) / (n + 1)
  have hv' : ((j + l).val : ℂ) = j.val + l.val - (n + 1) * q := by
    have := congrArg (fun m : ℕ => (m : ℂ)) hv
    push_cast at this
    linear_combination this
  have : (((t0 + 2 * π * (j + l).val / (n + 1) : ℝ)) : ℂ) * I
      = (((2 * π * l.val / (n + 1) : ℝ)) : ℂ) * I
        + (((t0 + 2 * π * j.val / (n + 1) : ℝ)) : ℂ) * I + (-(q : ℤ) : ℤ) * (2 * π * I) := by
    push_cast [hv']; field_simp; ring
  rw [this, exp_add _ (_ * (2 * π * I)), exp_int_mul_two_pi_mul_I, mul_one]

/-- All minimizers on the grid of formula (6) are the `N` distinct rotations of `P0`. -/
theorem formula_six_rotations :
    Function.Injective (fun l : Fin (n + 1) =>
      rot n (exp (((2 * π * l.val / (n + 1) : ℝ)) * I)) (P0 n)) ∧
    ∀ Q, IsMinimizer (t6 n) (fun _ => 1) Q ↔
      ∃ l : Fin (n + 1), Q = rot n (exp (((2 * π * l.val / (n + 1) : ℝ)) * I)) (P0 n) := by
  set ζ : Fin (n + 1) → ℂ := fun l => exp (((2 * π * l.val / (n + 1) : ℝ)) * I) with hζ
  have hζn : ∀ l, ‖ζ l‖ = 1 := fun l => norm_exp_ofReal_mul_I _
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hmin : ∀ l, IsMinimizer (t6 n) (fun _ => 1) (rot n (ζ l) (P0 n)) := fun l =>
    isMinimizer_rot (t := t6 n) (hζn l) (Equiv.addRight l) (fun j => w_regT_rot _ l j)
      formula_six.1
  have hinj : Function.Injective fun l => rot n (ζ l) (P0 n) := by
    intro a b hab
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact Subsingleton.elim (α := Fin 1) _ _
    have hc : (P0 n).coeff (n - 1) ≠ 0 := by
      have h1 : n - 1 < n + 1 := by omega
      rw [P0, coeff_C_mul, finsetSum_coeff, sum_eq_single (n - 1)]
      · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
        refine mul_ne_zero (ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_))
          (ofReal_ne_zero.2 (div_ne_zero (pow_ne_zero _ (by norm_num)) (sin_odd_pos h1).ne'))
        have := sin_odd_pos (n := n) (k := 0) n.succ_pos
        simpa using this.ne'
      · intro k _ hk
        rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hk)]
      · intro h; exact absurd (mem_range.2 h1) h
    have h := congrArg (fun P => coeff P (n - 1)) hab
    simp only [rot_coeff] at h
    have key : ∀ l, ζ l ^ n * ((P0 n).coeff (n - 1) * (ζ l)⁻¹ ^ (n - 1))
        = (P0 n).coeff (n - 1) * ζ l := by
      intro l
      have hz : ζ l ≠ 0 := exp_ne_zero _
      have : ζ l ^ n = ζ l ^ (n - 1) * ζ l := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [this, inv_pow]; field_simp
    rw [key, key] at h
    have h' := mul_left_cancel₀ hc h
    have hw := w_regT_rot (n := n) 0 a 0
    have hw' := w_regT_rot (n := n) 0 b 0
    rw [zero_add] at hw hw'
    refine w_injective (isSorted_regT (n := n) 0) ?_
    rw [hw, hw']
    exact congrArg (· * _) h'
  refine ⟨hinj, fun Q => ⟨fun hQ => ?_, ?_⟩⟩
  · obtain ⟨P, _, _, hiff⟩ := regular_minimizers (n := n) one_pos (-(n * π / (n + 1)))
    have hsub : univ.image (fun l => rot n (ζ l) (P0 n)) ⊆ univ.image P := by
      intro R hR
      obtain ⟨l, _, rfl⟩ := mem_image.1 hR
      obtain ⟨i, hi⟩ := (hiff _).1 (hmin l)
      exact mem_image.2 ⟨i, mem_univ _, hi.symm⟩
    have heq := eq_of_subset_of_card_le hsub (by
      rw [card_image_of_injective _ hinj]; exact card_image_le)
    obtain ⟨i, hi⟩ := (hiff _).1 hQ
    have : Q ∈ univ.image (fun l => rot n (ζ l) (P0 n)) := by
      rw [heq]; exact mem_image.2 ⟨i, mem_univ _, hi.symm⟩
    obtain ⟨l, _, hl⟩ := mem_image.1 this
    exact ⟨l, hl.symm⟩
  · rintro ⟨l, rfl⟩
    exact hmin l

/-- The same list carries over to any rotated grid. -/
theorem minimizers_rotated_grid (t0 : ℝ) (Q : ℂ[X]) :
    IsMinimizer (regT n t0) (fun _ => 1) Q ↔ ∃ l : Fin (n + 1),
      Q = rot n (exp (((t0 + n * π / (n + 1) : ℝ)) * I))
        (rot n (exp (((2 * π * l.val / (n + 1) : ℝ)) * I)) (P0 n)) := by
  set ζ := exp (((t0 + n * π / (n + 1) : ℝ)) * I) with hζ
  have hζn : ‖ζ‖ = 1 := norm_exp_ofReal_mul_I _
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  have hw : ∀ j, w (regT n t0) j = ζ * w (t6 n) j := by
    intro j
    rw [hζ, w, w, ← exp_add]; congr 1; unfold t6 regT; push_cast; ring
  have hw' : ∀ j, w (t6 n) j = ζ⁻¹ * w (regT n t0) j := by
    intro j; rw [hw, ← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
  constructor
  · intro hQ
    have h1 := isMinimizer_rot (t' := t6 n) (ζ := ζ⁻¹) (by rw [norm_inv, hζn, inv_one])
      (Equiv.refl _) (fun j => hw' j) hQ
    obtain ⟨l, hl⟩ := (formula_six_rotations.2 _).1 h1
    refine ⟨l, ?_⟩
    rw [← hl]
    have := rot_rot_inv n (inv_ne_zero hζ0) Q
    rwa [inv_inv, eq_comm] at this
  · rintro ⟨l, rfl⟩
    exact isMinimizer_rot (t := t6 n) hζn (Equiv.refl _) (fun j => hw j)
      ((formula_six_rotations.2 _).2 ⟨l, rfl⟩)

/-! ### Repeated samples -/

/-- With fewer than `N` distinct samples some admissible polynomial vanishes at all samples. -/
lemma exists_adm_zero {v : Fin (n + 1) → ℂ} (hv : ∀ j, ‖v j‖ = 1)
    (hinj : ¬ Function.Injective v) : ∃ P, IsAdm n P ∧ ∀ j, P.eval (v j) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, v a = v b ∧ a ≠ b := by
    simpa only [Function.Injective, not_forall, exists_prop] using hinj
  refine ⟨∏ i, (X - C (v (b.succAbove i))), ⟨_, fun i => hv _, rfl⟩, fun j => ?_⟩
  have : ∃ i, v (b.succAbove i) = v j := by
    rcases eq_or_ne j b with rfl | hj
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, by rw [hi, hab]⟩
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj
      exact ⟨i, by rw [hi]⟩
  obtain ⟨i, hi⟩ := this
  rw [eval_prod, prod_eq_zero (mem_univ i)]
  rw [eval_sub, eval_X, eval_C, hi, sub_self]

/-! ### The stability bound (7) -/

lemma log_two_sin_le {v v0 : ℝ} (hv : v ∈ Set.Ioo 0 (2 * π)) (hv0 : v0 ∈ Set.Ioo 0 (2 * π)) :
    Real.log (2 * Real.sin (v / 2)) ≤ Real.log (2 * Real.sin (v0 / 2))
      + Real.cot (v0 / 2) / 2 * (v - v0) - (v - v0) ^ 2 / 8 := by
  set g : ℝ → ℝ := fun x => Real.log (2 * Real.sin (x / 2)) + x ^ 2 / 8 with hg
  set g' : ℝ → ℝ := fun x => Real.cot (x / 2) / 2 + x / 4 with hg'
  have hsin : ∀ x ∈ Set.Ioo 0 (2 * π), 0 < Real.sin (x / 2) := fun x hx =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hd : ∀ x ∈ Set.Ioo 0 (2 * π), HasDerivAt g (g' x) x := by
    intro x hx
    have h1 := ((((hasDerivAt_id x).div_const 2).sin).const_mul 2).log
      (mul_ne_zero two_ne_zero (hsin x hx).ne')
    have h2 := (hasDerivAt_pow 2 x).div_const 8
    refine (h1.add h2).congr_deriv ?_
    have := (hsin x hx).ne'
    rw [hg']; simp only [id, Real.cot_eq_cos_div_sin]; push_cast; field_simp; ring
  have hd' : ∀ x ∈ Set.Ioo 0 (2 * π),
      HasDerivAt g' (-(1 / (4 * Real.sin (x / 2) ^ 2)) + 1 / 4) x := by
    intro x hx
    have hs := (hsin x hx).ne'
    have h1 := (((hasDerivAt_id x).div_const 2).cos).div (((hasDerivAt_id x).div_const 2).sin) hs
    have h2 := (h1.div_const 2).add ((hasDerivAt_id x).div_const 4)
    have e : g' = fun y => Real.cos (y / 2) / Real.sin (y / 2) / 2 + y / 4 := by
      funext y; rw [hg']; simp only [Real.cot_eq_cos_div_sin]
    rw [e]
    refine h2.congr_deriv ?_
    have := Real.sin_sq_add_cos_sq (x / 2)
    simp only [id]; field_simp; linear_combination (-4 : ℝ) * this
  have hanti : AntitoneOn g' (Set.Ioo 0 (2 * π)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
      (f' := fun x => -(1 / (4 * Real.sin (x / 2) ^ 2)) + 1 / 4)
      (fun x hx => (hd' x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ioo] at hx; exact (hd' x hx).hasDerivWithinAt
    · rw [interior_Ioo] at hx
      have h1 := hsin x hx
      have h2 : Real.sin (x / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have h3 : 1 / 4 ≤ 1 / (4 * Real.sin (x / 2) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
  have hconc : ConcaveOn ℝ (Set.Ioo 0 (2 * π)) g := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioo _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) ?_
    · rw [interior_Ioo] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      exact hanti.congr fun x hx => (hd x hx).deriv.symm
  have htan : g v ≤ g v0 + g' v0 * (v - v0) := by
    rcases lt_trichotomy v v0 with h | h | h
    · have := hconc.le_slope_of_hasDerivAt hv hv0 h (hd v0 hv0)
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
    · rw [h]; simp
    · have := hconc.slope_le_of_hasDerivAt hv0 hv h (hd v0 hv0)
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  simp only [hg, hg'] at htan
  linear_combination htan

lemma cot_sum (j : Fin (n + 1)) :
    ∑ k : Fin (n + 1), Real.cot (π * ((j.val : ℝ) - k.val) / (n + 1)) = 0 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcot : ∀ (x : ℝ) (m : ℤ), Real.cot (x + m * π) = Real.cot x := by
    intro x m
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi, mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num))]
  set f : Fin (n + 1) → ℝ := fun m => Real.cot (π * m.val / (n + 1)) with hf
  have h1 : ∀ k : Fin (n + 1), Real.cot (π * ((j.val : ℝ) - k.val) / (n + 1)) = f (j - k) := by
    intro k
    have hv : ∃ q : ℤ, ((j - k).val : ℝ) = j.val - k.val + q * (n + 1) := by
      rcases le_or_gt k j with h | h
      · refine ⟨0, ?_⟩
        rw [Fin.sub_val_of_le h, Nat.cast_sub (by exact_mod_cast h)]; simp
      · refine ⟨1, ?_⟩
        have hlt : j.val < k.val := h
        have hk := k.isLt
        rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega),
          Nat.cast_add, Nat.cast_sub hk.le]; push_cast; ring
    obtain ⟨q, hq⟩ := hv
    have : π * ((j - k).val : ℝ) / (n + 1) = π * ((j.val : ℝ) - k.val) / (n + 1) + q * π := by
      rw [hq]; field_simp
    rw [hf]; simp only; rw [this, hcot]
  have h2 : ∀ m : Fin (n + 1), f (-m) = -f m := by
    intro m
    simp only [hf, Fin.val_neg]
    split_ifs with h
    · subst h; simp [Real.cot_eq_cos_div_sin]
    · have : π * (((n + 1 - m.val : ℕ)) : ℝ) / (n + 1) = -(π * m.val / (n + 1)) + (1 : ℤ) * π := by
        rw [Nat.cast_sub m.isLt.le]; push_cast; field_simp; ring
      rw [this, hcot, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg,
        Real.sin_neg, div_neg]
  have h3 : ∑ m, f m = 0 := by
    have : ∑ m, f (-m) = ∑ m, f m := Equiv.sum_comp (Equiv.neg _) f
    rw [sum_congr rfl fun m _ => h2 m, sum_neg_distrib] at this
    linarith
  rw [sum_congr rfl fun k _ => h1 k]
  exact (Equiv.sum_comp (Equiv.subLeft j) f).trans h3

/-- The product of the derivative moduli is largest on a regular polygon, with a quadratic
deficit in the angular deviations. -/
lemma sum_log_absW_le {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {x : Fin (n + 1) → ℝ} {α : ℝ}
    (hx : ∀ j, x j = t j - α - 2 * π * j.val / (n + 1)) (hx0 : ∑ j, x j = 0) :
    ∑ j, Real.log (absW t j)
      ≤ (n + 1) * Real.log (n + 1) - (n + 1) / 4 * ∑ j, x j ^ 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set r := regT n 0 with hr
  have hrs : IsSorted r := isSorted_regT 0
  set g : ℝ → ℝ := fun v => Real.log (2 * |Real.sin (v / 2)|) with hg
  have hlog : ∀ (s : Fin (n + 1) → ℝ), IsSorted s → ∀ j,
      Real.log (absW s j) = ∑ k, g (s j - s k) := by
    intro s hs j
    rw [absW_eq, Real.log_prod fun k hk => mul_ne_zero two_ne_zero
      (abs_ne_zero.2 (sin_half_ne hs (mem_erase.1 hk).1.symm)),
      sum_erase _ (by simp)]
  have hpair : ∀ j k, g (t j - t k) ≤ g (r j - r k)
      + Real.cot ((r j - r k) / 2) / 2 * (x j - x k) - (x j - x k) ^ 2 / 8 := by
    intro j k
    rcases eq_or_ne j k with rfl | hjk
    · simp
    have hxx : x j - x k = (t j - t k) - (r j - r k) := by
      rw [hx, hx, hr]; unfold regT; ring
    have gpos : ∀ v, v ∈ Set.Ioo 0 (2 * π) → g v = Real.log (2 * Real.sin (v / 2)) := by
      intro v hv
      rw [hg]; simp only
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hv.1]) (by linarith [hv.2]))]
    have geven : ∀ v, g (-v) = g v := by
      intro v; rw [hg]; simp only; rw [neg_div, Real.sin_neg, abs_neg]
    have mem : ∀ (s : Fin (n + 1) → ℝ), IsSorted s → ∀ a b, b < a →
        s a - s b ∈ Set.Ioo 0 (2 * π) := by
      intro s hs a b hab
      have := hs.1 hab
      have := hs.lt_add a b
      exact ⟨by linarith, by linarith⟩
    rw [hxx]
    rcases hjk.lt_or_gt with h | h
    · have m1 := mem t ht k j h
      have m2 := mem r hrs k j h
      have := log_two_sin_le m1 m2
      rw [← gpos _ m1, ← gpos _ m2] at this
      rw [← neg_sub (t k), ← neg_sub (r k), geven, geven, neg_div]
      have hc : Real.cot (-((r k - r j) / 2)) = -Real.cot ((r k - r j) / 2) := by
        rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
      rw [hc]
      linear_combination this
    · have m1 := mem t ht j k h
      have m2 := mem r hrs j k h
      have := log_two_sin_le m1 m2
      rwa [← gpos _ m1, ← gpos _ m2] at this
  set c : Fin (n + 1) → Fin (n + 1) → ℝ := fun j k => Real.cot ((r j - r k) / 2) / 2 with hc
  have hcsum : ∀ j, ∑ k, c j k = 0 := by
    intro j
    have : ∀ k, c j k = Real.cot (π * ((j.val : ℝ) - k.val) / (n + 1)) / 2 := by
      intro k; rw [hc]; simp only; congr 2; rw [hr]; unfold regT; ring
    rw [sum_congr rfl fun k _ => this k, ← sum_div, cot_sum, zero_div]
  have hcanti : ∀ j k, c j k = -c k j := by
    intro j k
    rw [hc]; simp only
    rw [← neg_sub (r k), neg_div, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg,
      Real.sin_neg, div_neg, neg_div]
  have hlin : ∑ j, ∑ k, c j k * (x j - x k) = 0 := by
    have h1 : ∑ j, ∑ k, c j k * x j = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [← sum_mul, hcsum, zero_mul]
    have h2 : ∑ j, ∑ k, c j k * x k = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      rw [← sum_mul, sum_congr rfl fun j _ => hcanti j k, sum_neg_distrib, hcsum, neg_zero,
        zero_mul]
    simp only [mul_sub, sum_sub_distrib]
    rw [h1, h2, sub_zero]
  have hquad : ∑ j, ∑ k, (x j - x k) ^ 2 = 2 * (n + 1) * ∑ j, x j ^ 2 := by
    have : ∀ j, ∑ k, (x j - x k) ^ 2 = (n + 1) * x j ^ 2 + ∑ k, x k ^ 2 := by
      intro j
      have e : ∀ k, (x j - x k) ^ 2 = x j ^ 2 - 2 * x j * x k + x k ^ 2 := fun k => by ring
      rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx0,
        mul_zero, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
    ring
  have hreg : ∀ j, ∑ k, g (r j - r k) = Real.log (n + 1) := by
    intro j; rw [← hlog r hrs, hr, absW_regT]
  calc ∑ j, Real.log (absW t j) = ∑ j, ∑ k, g (t j - t k) :=
        sum_congr rfl fun j _ => hlog t ht j
    _ ≤ ∑ j, ∑ k, (g (r j - r k) + c j k * (x j - x k) - (x j - x k) ^ 2 / 8) :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => hpair j k
    _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← sum_div]
        rw [hlin, hquad, sum_congr rfl fun j _ => hreg j, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add_one]
        ring

/-- **Inequality (7)** and its equality case. Here `A = 1 / max h` is the weighted minimum. -/
theorem stability {t lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {s : ℝ}
    (hs : IsMax t lam s) (G α : ℝ) (x : Fin (n + 1) → ℝ)
    (hG : G = (∏ j, lam j) ^ ((n + 1 : ℝ)⁻¹))
    (hα : α = (∑ j : Fin (n + 1), (t j - 2 * π * j.val / (n + 1))) / (n + 1))
    (hx : ∀ j, x j = t j - α - 2 * π * j.val / (n + 1)) :
    (h t lam s)⁻¹ ≤ G * ((n + 1) * Real.sin (π / (2 * (n + 1))))
        * Real.exp (-(1 / 4) * ∑ j, x j ^ 2) ∧
    ((h t lam s)⁻¹ = G * ((n + 1) * Real.sin (π / (2 * (n + 1))))
        * Real.exp (-(1 / 4) * ∑ j, x j ^ 2) ↔
      (∃ t0, t = regT n t0) ∧ ∃ c, ∀ j, lam j = c) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set N : ℝ := n + 1 with hN
  set σ := N * Real.sin (π / (2 * N)) with hσ
  have hσ0 : 0 < σ := sharp_pos n
  have hR := h_pos hlam ht hs
  set R := h t lam s with hRdef
  set S := ∑ j, x j ^ 2 with hS
  have hG0 : 0 < G := hG ▸ Real.rpow_pos_of_pos (prod_pos fun j _ => hlam j) _
  have hlogG : N * Real.log G = ∑ j, Real.log (lam j) := by
    rw [hG, Real.log_rpow (prod_pos fun j _ => hlam j),
      Real.log_prod fun j _ => (hlam j).ne', ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hx0 : ∑ j, x j = 0 := by
    have h1 : N * α = ∑ j : Fin (n + 1), (t j - 2 * π * j.val / N) := by
      rw [hα, mul_div_cancel₀ _ hn.ne']
    have h2 : ∑ j, x j = ∑ j : Fin (n + 1), (t j - 2 * π * j.val / N) - N * α := by
      have : ∀ j, x j = (t j - 2 * π * j.val / N) - α := fun j => by rw [hx]; ring
      rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
    rw [h2, h1, sub_self]
  have hD := sum_log_absW_le ht hx hx0
  have ha : ∀ j, 0 < lam j * absW t j := fun j => mul_pos (hlam j) (absW_pos ht j)
  set ℓ : Fin (n + 1) → ℝ := fun j => -Real.log (lam j * absW t j) with hℓ
  have hmean : S / 4 - Real.log G - Real.log N ≤ ∑ j, N⁻¹ • ℓ j := by
    have h1 : ∑ j, ℓ j = -(N * Real.log G) - ∑ j, Real.log (absW t j) := by
      rw [hlogG, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [hℓ]; simp only
      rw [Real.log_mul (hlam j).ne' (absW_pos ht j).ne']; ring
    rw [← smul_sum, smul_eq_mul, le_inv_mul_iff₀ hn, h1]
    linear_combination hD
  have hw1 : ∑ _j : Fin (n + 1), N⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one, ← hN,
      mul_inv_cancel₀ hn.ne']
  have hexp : ∀ j, Real.exp (ℓ j) = (lam j * absW t j)⁻¹ := fun j => by
    rw [hℓ]; simp only; rw [Real.exp_neg, Real.exp_log (ha j)]
  have hjensen : Real.exp (∑ j, N⁻¹ • ℓ j) ≤ N⁻¹ * ∑ j, (lam j * absW t j)⁻¹ := by
    have := convexOn_exp.map_sum_le (t := univ) (w := fun _ => N⁻¹) (p := ℓ)
      (fun _ _ => by positivity) hw1 (fun _ _ => Set.mem_univ _)
    refine this.trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [hexp, smul_eq_mul]
  have hval : Real.exp (S / 4 - Real.log G - Real.log N) = Real.exp (S / 4) / G / N := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hG0, Real.exp_log hn]
  have hAM : Real.exp (S / 4) / G ≤ ∑ j, (lam j * absW t j)⁻¹ := by
    have := (Real.exp_le_exp.2 hmean).trans hjensen
    rw [hval, inv_mul_eq_div, div_le_div_iff_of_pos_right hn] at this
    exact this
  have h5 := sum_c_le hlam ht hs
  rw [← hN, ← hσ, ← hRdef] at h5
  have hbound : G * σ * Real.exp (-(1 / 4) * S) = σ / (Real.exp (S / 4) / G) := by
    rw [show -(1 / 4) * S = -(S / 4) by ring, Real.exp_neg]
    field_simp
  have hpos : 0 < Real.exp (S / 4) / G := by positivity
  have hle : R⁻¹ ≤ σ / (Real.exp (S / 4) / G) := by
    rw [le_div_iff₀ hpos, inv_mul_le_iff₀ hR]
    exact hAM.trans h5.1
  refine ⟨hbound ▸ hle, ?_, ?_⟩
  · intro heq
    rw [hbound] at heq
    have hRS : R * σ = Real.exp (S / 4) / G := by
      have := congrArg (fun y => R * y * (Real.exp (S / 4) / G)) heq
      simp only [mul_inv_cancel₀ hR.ne', one_mul] at this
      rw [mul_assoc, div_mul_cancel₀ _ hpos.ne'] at this
      exact this.symm
    have hgaps : ∀ j, nxt t j - t j = 2 * π / N := by
      intro j
      by_contra hj
      have := h5.2 ⟨j, hj⟩
      exact absurd (this.trans_le (hRS ▸ le_rfl)) hAM.not_gt
    have htr : t = regT n (t 0) := eq_regT_of_gaps hgaps
    refine ⟨⟨_, htr⟩, ?_⟩
    have hsum : ∑ j, (lam j * absW t j)⁻¹ = Real.exp (S / 4) / G :=
      le_antisymm (h5.1.trans_eq hRS) hAM
    have hconst : ∀ a b, ℓ a = ℓ b := by
      intro a b
      by_contra hne
      have := strictConvexOn_exp.map_sum_lt (t := univ) (w := fun _ => N⁻¹) (p := ℓ)
        (fun _ _ => by positivity) hw1 (fun _ _ => Set.mem_univ _)
        ⟨a, mem_univ _, b, mem_univ _, hne⟩
      have h2 : ∑ j, N⁻¹ • Real.exp (ℓ j) = Real.exp (S / 4) / G / N := by
        rw [← smul_sum, smul_eq_mul, sum_congr rfl fun j _ => hexp j, hsum, inv_mul_eq_div]
      rw [h2, ← hval] at this
      exact absurd (Real.exp_lt_exp.1 this) hmean.not_gt
    refine ⟨lam 0, fun j => ?_⟩
    have h1 : absW t j = absW t 0 := by
      rw [htr, absW_regT, absW_regT]
    have h2 := congrArg Real.exp (hconst j 0)
    rw [hexp, hexp, inv_inj, h1] at h2
    exact mul_right_cancel₀ (absW_pos ht 0).ne' h2
  · rintro ⟨⟨t0, htr⟩, c, hc⟩
    have hc0 : 0 < c := hc 0 ▸ hlam 0
    have hlamc : lam = fun _ => c := funext hc
    have hGc : G = c := by
      have : Real.log G = Real.log c := by
        refine mul_left_cancel₀ hn.ne' ?_
        rw [hlogG, sum_congr rfl fun j _ => by rw [hc j], sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add_one]
      exact Real.log_injOn_pos hG0 hc0 this
    have hxz : ∀ j, x j = 0 := by
      have h1 : ∀ j, x j = t0 - α := fun j => by rw [hx, htr]; unfold regT; ring
      have h2 : N * (t0 - α) = 0 := by
        rw [sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add_one] at hx0
        exact hx0
      intro j
      rw [h1]
      exact (mul_eq_zero.1 h2).resolve_left hn.ne'
    have hS0 : S = 0 := by
      rw [hS]; exact sum_eq_zero fun j _ => by rw [hxz]; ring
    have hRv : R = (c * σ)⁻¹ := by
      have hm := regular_max (n := n) hc0 t0 0
      rw [← htr, ← hlamc] at hm
      rw [hRdef, ← hm.2]
      exact le_antisymm (hm.1 _) (hs _)
    rw [hS0, mul_zero, Real.exp_zero, mul_one, hRv, inv_inv, hGc]

/-! ### Theorem 1 in the form of the question -/

/-- All coordinates lie on the unit circle. -/
def IsUnitTuple {m : ℕ} (x : Fin m → ℂ) : Prop :=
  ∀ i, ‖x i‖ = 1

/-- `a` is the smallest, over unit zero tuples, of the largest sampled modulus. -/
def IsSamplingMinimum {n : ℕ} (w : Fin (n + 1) → ℂ) (a : ℝ) : Prop :=
  IsLeast {r : ℝ | ∃ z : Fin n → ℂ, IsUnitTuple z ∧
    IsGreatest (Set.range fun j : Fin (n + 1) => ‖∏ i : Fin n, (w j - z i)‖) r} a

/-- A rotation of all the `N`th roots of unity, in any order. -/
def IsRegularDesign {N : ℕ} (w : Fin N → ℂ) : Prop :=
  Function.Injective w ∧ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, (w j) ^ N = u

/-- `N sin (π / 2N)` with `N = n + 1`. -/
noncomputable def sharpValue (n : ℕ) : ℝ :=
  let N : ℝ := (n : ℝ) + 1
  N * Real.sin (Real.pi / (2 * N))

lemma isSamplingMinimum_perm (v : Fin (n + 1) → ℂ) (e : Equiv.Perm (Fin (n + 1))) (a : ℝ) :
    IsSamplingMinimum (v ∘ e) a ↔ IsSamplingMinimum v a := by
  have : ∀ z : Fin n → ℂ, (Set.range fun j => ‖∏ i, ((v ∘ e) j - z i)‖)
      = Set.range fun j => ‖∏ i, (v j - z i)‖ := fun z =>
    e.surjective.range_comp fun j => ‖∏ i, (v j - z i)‖
  unfold IsSamplingMinimum
  simp only [this]

lemma isSamplingMinimum_sorted {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {s : ℝ}
    (hs : IsMax t (fun _ => 1) s) : IsSamplingMinimum (w t) (h t (fun _ => 1) s)⁻¹ := by
  have h2 := (theorem_two (fun _ => one_pos) ht hs).2.1
  unfold IsSamplingMinimum
  convert h2 using 2
  ext r
  constructor
  · rintro ⟨z, hz, hg⟩
    refine ⟨∏ i, (X - C (z i)), ⟨z, hz, rfl⟩, ?_⟩
    simpa only [eval_prod, eval_sub, eval_X, eval_C, one_mul] using hg
  · rintro ⟨P, ⟨z, hz, rfl⟩, hg⟩
    exact ⟨z, hz, by simpa only [eval_prod, eval_sub, eval_X, eval_C, one_mul] using hg⟩

lemma one_le_sum_inv_absW {t : Fin (n + 1) → ℝ} (ht : IsSorted t) :
    1 ≤ ∑ j, ((1 : ℝ) * absW t j)⁻¹ := by
  have hc := Lagrange.coeff_eq_sum (s := univ) (v := w t) (w_injective ht).injOn
    (P := (X : ℂ[X]) ^ n) (by
      rw [degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast n.lt_succ_self)
  rw [card_univ, Fintype.card_fin, add_tsub_cancel_right, coeff_X_pow_self] at hc
  have := norm_sum_le univ fun j => (w t j) ^ n / ∏ k ∈ univ.erase j, (w t j - w t k)
  simp only [eval_pow, eval_X] at hc
  rw [← hc, norm_one] at this
  refine this.trans_eq (sum_congr rfl fun j _ => ?_)
  rw [norm_div, norm_pow, norm_w, one_pow, norm_prod, one_div, one_mul]
  rfl

/-- The gaps of a sorted set of `N`th roots of a number are all equal. -/
lemma gaps_of_pow {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {u : ℂ}
    (h : ∀ j, w t j ^ (n + 1) = u) (j : Fin (n + 1)) : nxt t j - t j = 2 * π / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hnxt : ∀ j, exp (nxt t j * I) = w t (j + 1) := by
    intro j
    unfold nxt
    split_ifs with hj
    · rw [hj, Fin.last_add_one, ofReal_add, add_mul, exp_add, ofReal_mul, ofReal_ofNat,
        exp_two_pi_mul_I, mul_one]
      rfl
    · rfl
  have hk : ∀ j, ∃ k : ℕ, 1 ≤ k ∧ (n + 1) * (nxt t j - t j) = k * (2 * π) := by
    intro j
    have h1 : exp ((((n + 1) * (nxt t j - t j) : ℝ)) * I) = 1 := by
      have h2 : exp (nxt t j * I) ^ (n + 1) = exp (t j * I) ^ (n + 1) := by
        rw [hnxt, h]; exact (h j).symm
      rw [← exp_nat_mul, ← exp_nat_mul] at h2
      have : ((((n + 1) * (nxt t j - t j) : ℝ)) : ℂ) * I
          = ((n + 1 : ℕ) : ℂ) * (nxt t j * I) - ((n + 1 : ℕ) : ℂ) * (t j * I) := by
        push_cast; ring
      rw [this, exp_sub, h2, div_self (exp_ne_zero _)]
    obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h1
    have hm' : (n + 1) * (nxt t j - t j) = m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have hpos : 0 < (n + 1) * (nxt t j - t j) := mul_pos hn (sub_pos.2 (lt_nxt ht j))
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := by
        rw [hm'] at hpos
        exact pos_of_mul_pos_left hpos (by positivity)
      exact_mod_cast this
    refine ⟨m.toNat, by omega, ?_⟩
    have : ((m.toNat : ℕ) : ℝ) = m := by
      exact_mod_cast Int.toNat_of_nonneg hm0.le
    rw [this, hm']
  choose k hk1 hk2 using hk
  have hsum : ∑ j, k j = ∑ _j : Fin (n + 1), 1 := by
    have h1 : (∑ j, (k j : ℝ)) * (2 * π) = (n + 1) * (2 * π) := by
      rw [sum_mul, ← sum_congr rfl fun j _ => hk2 j, ← mul_sum, sum_gaps]
    have h2 := mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) h1
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact_mod_cast h2
  have h1 : k j = 1 :=
    ((sum_eq_sum_iff_of_le fun j _ => hk1 j).1 hsum.symm j (mem_univ j)).symm
  have := hk2 j
  rw [h1, Nat.cast_one, one_mul] at this
  rw [eq_div_iff hn.ne', mul_comm]
  exact this

/-- For distinct samples in sorted form, the bound and the equality case. -/
lemma sorted_sharp {t : Fin (n + 1) → ℝ} (ht : IsSorted t) {s : ℝ}
    (hs : IsMax t (fun _ => 1) s) :
    (h t (fun _ => 1) s)⁻¹ ≤ sharpValue n ∧
    ((h t (fun _ => 1) s)⁻¹ = sharpValue n ↔ ∀ j, nxt t j - t j = 2 * π / (n + 1)) := by
  have hlam : ∀ _j : Fin (n + 1), (0 : ℝ) < 1 := fun _ => one_pos
  have hR := h_pos hlam ht hs
  set R := h t (fun _ => 1) s with hRdef
  have h5 := sum_c_le hlam ht hs
  have h1 := one_le_sum_inv_absW ht
  rw [← hRdef] at h5
  have hsv : sharpValue n = ((n : ℝ) + 1) * Real.sin (π / (2 * (n + 1))) := rfl
  rw [← hsv] at h5
  have hle : R⁻¹ ≤ sharpValue n := by
    rw [inv_le_iff_one_le_mul₀ hR, mul_comm]
    exact h1.trans h5.1
  refine ⟨hle, fun heq j => ?_, fun hg => ?_⟩
  · by_contra hj
    have := h1.trans_lt (h5.2 ⟨j, hj⟩)
    rw [← heq, mul_inv_cancel₀ hR.ne'] at this
    exact lt_irrefl _ this
  · have htr := eq_regT_of_gaps hg
    have hm := regular_max (n := n) one_pos (t 0) 0
    rw [← htr] at hm
    have : R = h t (fun _ => 1) (mid t 0) := le_antisymm (hm.1 _) (hs _)
    rw [this, hm.2, inv_inv, one_mul, hsv]

/-- **Theorem 1**, answering Erdős's question: the largest possible sampled minimum is
`N sin (π / 2N)` with `N = n + 1`, attained exactly by the rotated `N`th roots of unity. -/
theorem sharp_sampling_bound :
    ∀ n : ℕ, 1 ≤ n →
      (∃ w : Fin (n + 1) → ℂ, IsUnitTuple w ∧ IsSamplingMinimum w (sharpValue n)) ∧
      ∀ w : Fin (n + 1) → ℂ, IsUnitTuple w →
        ∃ a : ℝ, IsSamplingMinimum w a ∧ a ≤ sharpValue n ∧
          (a = sharpValue n ↔ IsRegularDesign w) := by
  intro n _
  constructor
  · refine ⟨w (regT n 0), fun j => norm_w _ _, ?_⟩
    have ht := isSorted_regT (n := n) 0
    obtain ⟨s, hs⟩ := exists_isMax (regT n 0) fun _ => 1
    have := isSamplingMinimum_sorted ht hs
    rwa [(sorted_sharp ht hs).2.2 fun j => by rw [nxt_regT]; ring] at this
  · intro v hv
    by_cases hinj : Function.Injective v
    · obtain ⟨e, t, ht, hw⟩ := exists_sorted v hv hinj
      obtain ⟨s, hs⟩ := exists_isMax t fun _ => 1
      have hvw : v ∘ e = w t := funext hw
      refine ⟨_, (isSamplingMinimum_perm v e _).1 (hvw ▸ isSamplingMinimum_sorted ht hs),
        (sorted_sharp ht hs).1, (sorted_sharp ht hs).2.trans ⟨fun hg => ?_, ?_⟩⟩
      · have htr := eq_regT_of_gaps hg
        refine ⟨hinj, _, norm_exp_ofReal_mul_I (((n : ℝ) + 1) * t 0), fun j => ?_⟩
        obtain ⟨k, rfl⟩ := e.surjective j
        rw [hw, htr, w_regT_pow, regT_zero]
      · rintro ⟨_, u, _, hu⟩ j
        exact gaps_of_pow ht (u := u) (fun j => by rw [← hw]; exact hu _) j
    · have hsv : 0 < sharpValue n := sharp_pos n
      refine ⟨0, ?_, hsv.le, ⟨fun h => absurd h hsv.ne, fun h => absurd h.1 hinj⟩⟩
      obtain ⟨P, ⟨z, hz, rfl⟩, h0⟩ := exists_adm_zero hv hinj
      have h0' : ∀ j, ‖∏ i, (v j - z i)‖ = 0 := fun j => by
        have := h0 j
        simp only [eval_prod, eval_sub, eval_X, eval_C] at this
        rw [this, norm_zero]
      refine ⟨⟨z, hz, ⟨0, h0' 0⟩, ?_⟩, ?_⟩
      · rintro x ⟨j, rfl⟩
        exact (h0' j).le
      · rintro r ⟨z', _, hg⟩
        obtain ⟨j, hj⟩ := hg.1
        exact hj ▸ norm_nonneg _

end ErdosPolynomialSampling
