import Conjectures.ErdosPolynomialSampling.Power

/-!
# Further claims of the written pages on polynomial sampling
-/

namespace ErdosPolynomialSampling

open Complex Polynomial Finset
open scoped Real

variable {n : ℕ}

/-- Sharp unnormalized l^1 value over all unit sample tuples (the written result: value `N`). -/
theorem sharp_l1_all (hn : n ≠ 0) (v : Fin (n + 1) → ℂ) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ x : ℝ, IsLeast {y | ∃ P, IsAdm n P ∧ lpNorm n 1 le_rfl (fun j => ‖P.eval (v j)‖) = y} x ∧
      x ≤ n + 1 ∧ (x = n + 1 ↔ IsRegularDesign v) := by
  have hΦ := lpNorm_isAbsNorm (n := n) 1 le_rfl
  have hM : IsGreatest ((fun a => dual (lpNorm n 1 le_rfl) (sinVec n a)) '' Set.Icc 0 1) 1 := by
    have hle : ∀ a, dual (lpNorm n 1 le_rfl) (sinVec n a) ≤ 1 := by
      intro a
      refine hΦ.dual_le fun u hu => ?_
      rw [lpNorm_apply] at hu
      simp only [Real.rpow_one, div_one] at hu
      refine le_trans (sum_le_sum fun j _ => ?_) hu
      exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self (u j)) (sinVec_nonneg a j))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
    have hge : ∀ a (k : Fin (n + 1)), sinVec n a k = 1 →
        1 ≤ dual (lpNorm n 1 le_rfl) (sinVec n a) := by
      intro a k hk
      have h2 : lpNorm n 1 le_rfl (e k) ≤ 1 := by
        rw [lpNorm_apply]
        simp only [Real.rpow_one, div_one, e]
        rw [sum_eq_single k]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      have h1 := hΦ.le_dual (sinVec n a) (e k)
      have h3 : ∑ j, sinVec n a j * e k j = sinVec n a k := by
        rw [sum_eq_single k]
        · simp [e]
        · intro b _ hb; simp [e, hb]
        · simp
      rw [h3, hk] at h1
      exact h1.trans (mul_le_of_le_one_right (hΦ.dual_nonneg _) h2)
    have hN : (n : ℝ) + 1 ≠ 0 := by positivity
    have : ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ k : Fin (n + 1), sinVec n a k = 1 := by
      rcases Nat.even_or_odd' (n + 1) with ⟨m, h | h⟩
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨m, by omega⟩, ?_⟩
        have : ((n : ℝ) + 1) = 2 * m := by exact_mod_cast h
        have hm : (m : ℝ) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at this; exact hN this
        unfold sinVec
        rw [show π * (((⟨m, by omega⟩ : Fin (n + 1)).val : ℝ) - 0) / (n + 1) = π / 2 by
          rw [this]; simp only; field_simp; ring]
        simp
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ⟨m + 1, by omega⟩, ?_⟩
        have : ((n : ℝ) + 1) = 2 * m + 1 := by exact_mod_cast h
        have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        unfold sinVec
        rw [show π * (((⟨m + 1, by omega⟩ : Fin (n + 1)).val : ℝ) - 1 / 2) / (n + 1) = π / 2 by
          rw [this]; push_cast; field_simp; ring]
        simp
    obtain ⟨a, ha, k, hk⟩ := this
    refine ⟨⟨a, ha, le_antisymm (hle a) (hge a k hk)⟩, ?_⟩
    rintro _ ⟨b, _, rfl⟩
    exact hle b
  have := symmetric_norm_design hΦ (lpNorm_perm 1 le_rfl) hn hM v hv
  simpa only [div_one] using this

/-- Sharp unnormalized l^2 value over all unit sample tuples. -/
theorem sharp_l2_all (hn : n ≠ 0) (v : Fin (n + 1) → ℂ) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ x : ℝ, IsLeast {y | ∃ P, IsAdm n P ∧
        lpNorm n 2 one_le_two (fun j => ‖P.eval (v j)‖) = y} x ∧
      x ≤ Real.sqrt (2 * (n + 1)) ∧ (x = Real.sqrt (2 * (n + 1)) ↔ IsRegularDesign v) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hS : ∀ a, S n 2 a = ((n : ℝ) + 1) / 2 := by
    intro a
    have h := S_even (n := n) (r := 1) le_rfl (by omega) a
    simp only [Nat.cast_one, mul_one] at h
    rw [h]; norm_num [Nat.choose]; ring
  have h := formula_ten hpq hn (a0 := 0) (fun a => by rw [hS, hS]) v hv
  have e : ((n : ℝ) + 1) / S n 2 0 ^ (1 / (2 : ℝ)) = Real.sqrt (2 * (n + 1)) := by
    have hN : (0 : ℝ) < n + 1 := by positivity
    rw [hS, ← Real.sqrt_eq_rpow, div_eq_iff (Real.sqrt_ne_zero'.2 (by positivity)),
      ← Real.sqrt_mul (by positivity),
      show 2 * ((n : ℝ) + 1) * ((n + 1) / 2) = (n + 1) ^ 2 by ring, Real.sqrt_sq hN.le]
  rw [e] at h
  exact h

/-- With any samples (in particular repeated ones), admissible polynomials with sampled
maximum zero are exactly those vanishing at all samples, and one exists. -/
theorem repeated_samples {v : Fin (n + 1) → ℂ} (hv : ∀ j, ‖v j‖ = 1)
    (hinj : ¬ Function.Injective v) {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) :
    (∃ P, IsAdm n P ∧ ∀ j, P.eval (v j) = 0) ∧
    ∀ P : ℂ[X], (∀ j, lam j * ‖P.eval (v j)‖ ≤ 0) ↔ ∀ j, P.eval (v j) = 0 := by
  refine ⟨exists_adm_zero hv hinj, fun P => forall_congr' fun j => ?_⟩
  constructor
  · intro h
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h (hlam j))
  · intro h; simp [h]

/-- Rotation invariance: the concavity function `B` is the sampled minimum of any sorted `t`. -/
theorem B_of_sorted {Φ : Seminorm ℝ (Fin (n + 1) → ℝ)} 
    {t lam : Fin (n + 1) → ℝ} (ht : IsSorted t) (hlam : ∀ j, 0 < lam j) :
    sInf {M | ∃ P, IsAdm n P ∧ Φ (samp t lam P) = M}
      = B Φ (fun j => nxt t j - t j, fun j => Real.log (lam j)) := by
  obtain ⟨hd, htg⟩ := sorted_eq_tg ht
  set d := fun j => nxt t j - t j
  have hl : (fun k => Real.exp (Real.log (lam k))) = lam := funext fun k => Real.exp_log (hlam k)
  have hζ : ‖exp ((t 0 : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have hζ0 : exp ((t 0 : ℂ) * I) ≠ 0 := exp_ne_zero _
  have hw : ∀ j, w t j = exp ((t 0 : ℂ) * I) * w (tg d) j := by
    intro j
    unfold w
    rw [← exp_add, ← add_mul, ← ofReal_add, ← htg]
  unfold B
  simp only [hl]
  congr 1
  ext M
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨rot n (exp ((t 0 : ℂ) * I))⁻¹ P, isAdm_rot (by rw [norm_inv, hζ, inv_one]) hP, ?_⟩
    congr 1; funext j
    have e : w (tg d) j = (exp ((t 0 : ℂ) * I))⁻¹ * w t j := by
      rw [hw, inv_mul_cancel_left₀ hζ0]
    unfold samp
    rw [e, rot_eval n (inv_ne_zero hζ0), norm_mul, norm_pow, norm_inv, hζ, inv_one, one_pow,
      one_mul]
  · rintro ⟨P, hP, rfl⟩
    refine ⟨rot n (exp ((t 0 : ℂ) * I)) P, isAdm_rot hζ hP, ?_⟩
    congr 1; funext j
    unfold samp
    rw [hw, rot_eval n hζ0, norm_mul, norm_pow, hζ, one_pow, one_mul]

/-- On every regular design (any labelling) there are exactly `N` minimizing polynomials. -/
theorem minimizers_ncard (v : Fin (n + 1) → ℂ) (hv : ∀ j, ‖v j‖ = 1)
    (hreg : IsRegularDesign v) :
    {P : ℂ[X] | IsAdm n P ∧ ∀ j, ‖P.eval (v j)‖ ≤ sharpValue n}.ncard = n + 1 := by
  obtain ⟨e, t, ht, hw⟩ := exists_sorted v hv hreg.1
  obtain ⟨_, u, _, hu⟩ := hreg
  have hg := gaps_of_pow ht (u := u) (fun j => by rw [← hw]; exact hu _)
  have htr := eq_regT_of_gaps hg
  obtain ⟨s, hs⟩ := exists_isMax t fun _ => 1
  have hval := (sorted_sharp ht hs).2.2 hg
  obtain ⟨P, hPi, _, hP⟩ := regular_minimizers (n := n) one_pos (t 0)
  have hset : {P : ℂ[X] | IsAdm n P ∧ ∀ j, ‖P.eval (v j)‖ ≤ sharpValue n} = Set.range P := by
    ext Q
    have h1 : (∀ j, ‖Q.eval (v j)‖ ≤ sharpValue n) ↔ ∀ j, ‖Q.eval (w t j)‖ ≤ sharpValue n := by
      constructor
      · intro h j; rw [← hw]; exact h _
      · intro h j
        obtain ⟨k, rfl⟩ := e.surjective j
        rw [hw]; exact h k
    have h2 : (IsAdm n Q ∧ ∀ j, ‖Q.eval (w t j)‖ ≤ sharpValue n)
        ↔ IsMinimizer t (fun _ => 1) Q := by
      constructor
      · rintro ⟨hQ, hb⟩
        refine ⟨hQ, fun P' hP' M hM j => ?_⟩
        have h3 := lower_bound (fun _ => one_pos) ht hs hP' hM
        have h4 : (h t (fun _ => 1) s)⁻¹ ≤ M := by
          rw [inv_eq_one_div, div_le_iff₀ (h_pos (fun _ => one_pos) ht hs)]; exact h3
        rw [one_mul]; exact (hb j).trans (hval ▸ h4)
      · intro hQ
        refine ⟨hQ.1, fun j => ?_⟩
        have := (((theorem_two (fun _ => one_pos) ht hs).2.2.2.1 Q hQ).1 j)
        rw [one_mul, hval] at this
        exact this.le
    rw [Set.mem_ofPred_eq, h1, h2]
    have h5 := hP Q
    rw [← htr] at h5
    rw [h5, Set.mem_range]
    exact exists_congr fun i => eq_comm
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hPi, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- On a regular polygon the maxima of `h` are exactly the midpoints, spaced `π / N` apart. -/
theorem regular_isMax_iff {c : ℝ} (hc : 0 < c) (t0 s : ℝ) :
    IsMax (regT n t0) (fun _ => c) s ↔
      ∃ k : ℤ, s = mid (regT n t0) 0 + k * (π / (n + 1)) := by
  set t := regT n t0
  have ht : IsSorted t := isSorted_regT t0
  have hm := regular_max (n := n) hc t0 0
  set m := mid t 0
  have hp : Function.Periodic (h t fun _ => c) (π / (n + 1)) := by
    intro x
    have := h_regT_shift (n := n) t0 c x 1
    rwa [Int.cast_one, one_mul] at this
  constructor
  · intro hs
    set δ := π / (2 * ((n : ℝ) + 1)) with hδ
    have hm0 : m = t0 / 2 + π / 2 + δ := mid_regT_zero t0
    have hlo : t 0 / 2 + π / 2 = m - δ := by
      rw [hm0]; simp only [t, regT_zero]; ring
    have hhi : nxt t 0 / 2 + π / 2 = m + δ := by
      rw [hm0]; simp only [t, nxt_regT, regT_zero, hδ]; field_simp; ring
    have h2δ : m - δ + π / (n + 1) = m + δ := by rw [hδ]; field_simp; ring
    obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico (show 0 < π / (n + 1) by positivity) s (m - δ)
    rw [h2δ] at hy
    obtain ⟨D, hD⟩ := h_seg ht (fun _ => c) 0
    rw [hlo, hhi] at hD
    have hδ0 : 0 < δ := by positivity
    have hδπ : δ < π := by
      rw [hδ, div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hsym : h t (fun _ => c) (m + δ) = h t (fun _ => c) (m - δ) := by
      rw [← h2δ]; exact hp _
    have hD0 : D = 0 := by
      have h1 := hD (m + δ) ⟨by linarith, le_rfl⟩
      have h2 := hD (m - δ) ⟨le_rfl, by linarith⟩
      rw [hsym, h2, show m - δ - m = -δ by ring, show m + δ - m = δ by ring, Real.sin_neg,
        Real.cos_neg] at h1
      have : D * Real.sin δ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ).ne'
    have hpos : 0 < h t (fun _ => c) m := h_pos (fun _ => hc) ht hm.1
    have h1 : h t (fun _ => c) y = h t (fun _ => c) m :=
      le_antisymm (hm.1 y) (he ▸ hs m)
    have hym : y = m := by
      have h3 := hD y (Set.Ico_subset_Icc_self hy)
      change h t (fun _ => c) y = h t (fun _ => c) m * Real.cos (y - m)
        + D * Real.sin (y - m) at h3
      rw [h1, hD0, zero_mul, add_zero] at h3
      have h4 : Real.cos (y - m) = 1 :=
        mul_left_cancel₀ hpos.ne' (by rw [mul_one]; exact h3.symm)
      have h5 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hy.1, Real.pi_pos])
        (by linarith [hy.2])).1 h4
      linarith
    obtain ⟨k, hk⟩ : ∃ k : ℤ, y - s = k * (π / (n + 1)) := by
      have := (toIcoMod_add_toIcoDiv_zsmul (show 0 < π / (n + 1) by positivity) (m - δ) s)
      have hyy : m ∈ Set.Ico (m - δ) (m - δ + π / (n + 1)) := by
        rw [h2δ]; exact ⟨by linarith, by linarith⟩
      -- the shift between `s` and the maximum
      by_contra hcon
      apply hcon
      have h6 := hs m
      set x := toIcoMod (show 0 < π / (n + 1) by positivity) (m - δ) s with hx
      have hxmem := toIcoMod_mem_Ico (show 0 < π / (n + 1) by positivity) (m - δ) s
      rw [← hx, h2δ] at hxmem
      have hxv : h t (fun _ => c) x = h t (fun _ => c) s := by
        rw [eq_sub_of_add_eq this]
        exact (hp.sub_zsmul_eq _)
      have hxm : x = m := by
        have h3 := hD x (Set.Ico_subset_Icc_self hxmem)
        change h t (fun _ => c) x = h t (fun _ => c) m * Real.cos (x - m)
          + D * Real.sin (x - m) at h3
        rw [hD0, zero_mul, add_zero, hxv, le_antisymm (hm.1 s) h6] at h3
        have h4 : Real.cos (x - m) = 1 :=
          mul_left_cancel₀ hpos.ne' (by rw [mul_one]; exact h3.symm)
        have h5 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hxmem.1, Real.pi_pos])
          (by linarith [hxmem.2])).1 h4
        linarith
      refine ⟨-toIcoDiv (show 0 < π / (n + 1) by positivity) (m - δ) s, ?_⟩
      rw [zsmul_eq_mul] at this
      push_cast; linarith
    refine ⟨-k, ?_⟩
    push_cast; linarith
  · rintro ⟨k, rfl⟩ s'
    have := hp.int_mul k m
    rw [this]; exact hm.1 s'

/-- The signed vector sum identity of Section 3 (planar form of `R`). -/
theorem signed_sum_max {t lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) (ht : IsSorted t)
    {s : ℝ} (hs : IsMax t lam s) :
    IsGreatest {r | ∃ ε : Fin (n + 1) → ℝ, (∀ j, |ε j| = 1) ∧
      ‖∑ j, ((ε j / (lam j * absW t j) : ℝ) : ℂ) * exp ((t j / 2 : ℝ) * I)‖ = r} (h t lam s) := by
  have hc : ∀ j, 0 < lam j * absW t j := fun j => mul_pos (hlam j) (absW_pos ht j)
  have hre : ∀ (ε : Fin (n + 1) → ℝ) (θ : ℝ),
      (exp (-(θ : ℂ) * I) * ∑ j, ((ε j / (lam j * absW t j) : ℝ) : ℂ)
        * exp ((t j / 2 : ℝ) * I)).re
      = ∑ j, ε j / (lam j * absW t j) * Real.cos (θ - t j / 2) := by
    intro ε θ
    rw [mul_sum, re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← exp_add, re_ofReal_mul,
      show -(θ : ℂ) * I + ((t j / 2 : ℝ) : ℂ) * I = ((-(θ - t j / 2) : ℝ) : ℂ) * I by
        push_cast; ring,
      exp_ofReal_mul_I_re, Real.cos_neg]
  have hle : ∀ ε : Fin (n + 1) → ℝ, (∀ j, |ε j| = 1) →
      ‖∑ j, ((ε j / (lam j * absW t j) : ℝ) : ℂ) * exp ((t j / 2 : ℝ) * I)‖ ≤ h t lam s := by
    intro ε hε
    set z := ∑ j, ((ε j / (lam j * absW t j) : ℝ) : ℂ) * exp ((t j / 2 : ℝ) * I)
    rw [← re_arg z, hre]
    refine le_trans (sum_le_sum fun j _ => ?_) (hs (arg z))
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_div, hε, abs_of_pos (hc j), one_div]
  have hε : ∀ j, |sg (Real.cos (s - t j / 2))| = 1 := fun j => abs_sg _
  refine ⟨⟨_, hε, le_antisymm (hle _ hε) ?_⟩, ?_⟩
  · have h1 : ‖exp (-(s : ℂ) * I)‖ = 1 := by
      rw [show -(s : ℂ) * I = ((-s : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    have h2 := re_le_norm (exp (-(s : ℂ) * I) * ∑ j,
      ((sg (Real.cos (s - t j / 2)) / (lam j * absW t j) : ℝ) : ℂ) * exp ((t j / 2 : ℝ) * I))
    rw [norm_mul, h1, one_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [hre]
    refine sum_congr rfl fun j _ => ?_
    rw [div_mul_eq_mul_div, sg_mul_self, inv_mul_eq_div]
  · rintro r ⟨ε, h1, rfl⟩
    exact hle ε h1

/-- README example: values of the cube-root polynomial on the circle. -/
theorem cube_root_example (t : ℝ) :
    exp (-(t : ℂ) * I) * (P0 2).eval (exp (t * I)) = ((2 * Real.cos t - 1 / 2 : ℝ) : ℂ) := by
  rw [P0_two]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  push_cast
  rw [Complex.cos, neg_mul, Complex.exp_neg]
  have := exp_ne_zero ((t : ℂ) * I)
  field_simp
  ring

end ErdosPolynomialSampling
