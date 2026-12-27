import Conjectures.ErdosSymmetricRootCounts.Construct
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The examples below the Chebyshev density
-/

namespace ErdosSymmetricRootCounts

open Polynomial Real Metric
open scoped Classical

/-- The angular function has derivative at most `e ‖P‖` on the real axis. -/
lemma norm_deriv_angular_le (P : ℂ[X]) {n : ℕ} (hn : 1 ≤ n) (hP : P.natDegree ≤ n) (θ s : ℝ) :
    ‖deriv (fun z : ℂ => P.eval (Complex.cos (θ + z / n))) s‖ ≤
      Real.exp 1 * intervalNorm P := by
  have hFd : Differentiable ℂ fun z : ℂ => P.eval (Complex.cos (θ + z / n)) :=
    P.differentiable.comp (by fun_prop)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (s : ℂ)) (R := 1)
    (C := Real.exp 1 * intervalNorm P) one_pos hFd.diffContOnCl fun z hz => by
      refine (norm_angular_le P hn hP θ z).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (intervalNorm_nonneg P))
      rw [mem_sphere_iff_norm] at hz
      have := Complex.abs_im_le_norm (z - s)
      rw [hz, Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      exact this
  simpa using h

/-- A Bernstein-type bound in the middle half of the interval. -/
lemma norm_derivative_le {Q : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hQ : Q.natDegree ≤ n) {W : ℝ}
    (hW : intervalNorm Q ≤ W) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    ‖Q.derivative.eval (x : ℂ)‖ ≤ 2 * Real.exp 1 * n * W := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hW0 : 0 ≤ W := (intervalNorm_nonneg Q).trans hW
  set F : ℂ → ℂ := fun z => Q.eval (Complex.cos ((π / 2 : ℝ) + z / n)) with hF
  have hFd : Differentiable ℂ F := Q.differentiable.comp (by fun_prop)
  set s : ℝ := -(n * arcsin x) with hs
  have hx1 : -1 ≤ x ∧ x ≤ 1 := by
    have := abs_le.1 hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsn : (s : ℂ) / n = -(arcsin x : ℂ) := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [hs]
    push_cast
    field_simp
  have hcos : Complex.cos ((π / 2 : ℝ) + (s : ℂ) / n) = x := by
    rw [hsn, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_cos,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_neg,
      Real.sin_arcsin hx1.1 hx1.2]
    push_cast
    ring
  have hder : deriv F s = Q.derivative.eval (x : ℂ) *
      (-Complex.sin ((π / 2 : ℝ) + (s : ℂ) / n) * (1 / n)) := by
    have h1 : HasDerivAt (fun z : ℂ => ((π / 2 : ℝ) : ℂ) + z / n) (1 / n) (s : ℂ) :=
      ((hasDerivAt_id (s : ℂ)).div_const (n : ℂ)).const_add _
    have h2 := (Q.hasDerivAt (Complex.cos ((π / 2 : ℝ) + (s : ℂ) / n))).comp (s : ℂ) h1.ccos
    rw [hcos] at h2
    exact h2.deriv
  have hsin : Complex.sin ((π / 2 : ℝ) + (s : ℂ) / n) = (Real.sqrt (1 - x ^ 2) : ℝ) := by
    rw [hsn, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_sin,
      ← sub_eq_add_neg, Real.sin_pi_div_two_sub, Real.cos_arcsin]
  have hC : ‖deriv F s‖ ≤ Real.exp 1 * W :=
    (norm_deriv_angular_le Q hn hQ (π / 2) s).trans
      (mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le)
  have hsq : 1 / 2 ≤ Real.sqrt (1 - x ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    linarith
  rw [hder, hsin, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_div, norm_one, Complex.norm_natCast] at hC
  have h3 : ‖Q.derivative.eval (x : ℂ)‖ * (1 / 2 * (1 / n)) ≤ Real.exp 1 * W :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (by positivity))
      (norm_nonneg _)) hC
  have h4 : ‖Q.derivative.eval (x : ℂ)‖ ≤ 2 * n * (Real.exp 1 * W) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * n)
    refine le_trans (le_of_eq ?_) this
    field_simp
  exact h4.trans (le_of_eq (by ring))

/-- Replacing one root by a nearby one costs a bounded factor. -/
lemma good_replace {S : Finset ℝ} {n : ℕ} (hn : 1 ≤ n) (hS : S.card ≤ n) {u v c β D : ℝ}
    (hu : u ∈ S) (hv : v ∉ S.erase u) (hu4 : |u| ≤ 1 / 4)
    (hβ : β * |u| ≤ |v|) (hD : |u - v| ≤ D / n) (hc : 0 < c) (hβ0 : 0 ≤ β)
    (h : Good S c) : Good (insert v (S.erase u)) (c * β / (1 + 6 * D)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans hD
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hn0)
  set W := prodDist S 0 / c with hW
  have hW0 : 0 ≤ W := div_nonneg (prodDist_nonneg _ _) hc.le
  have hSW : ∀ x ∈ Set.Icc (-1 : ℝ) 1, prodDist S x ≤ W := fun x hx => by
    rw [hW, le_div_iff₀' hc]
    exact h x hx
  set R := S.erase u with hR
  have hsplit : ∀ x, prodDist S x = |x - u| * prodDist R x := fun x =>
    (Finset.mul_prod_erase S (fun s => |x - s|) hu).symm
  have hnew : ∀ x, prodDist (insert v R) x = |x - v| * prodDist R x := fun x => by
    rw [prodDist, Finset.prod_insert hv, prodDist]
  have hBern : ∀ y : ℝ, |y| ≤ 1 / 2 → intervalNorm (rootPoly S) ≤ W →
      (rootPoly S).natDegree ≤ n → ‖(rootPoly S).derivative.eval (y : ℂ)‖ ≤ 6 * n * W := by
    intro y hy h1 h2
    refine (norm_derivative_le hn h2 h1 hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hn0.le) hW0)
    linarith [Real.exp_one_lt_three]
  have hQn : intervalNorm (rootPoly S) ≤ W :=
    intervalNorm_le _ fun x hx => (norm_eval_rootPoly S x).trans_le (hSW x hx)
  have hdeg : (rootPoly S).natDegree ≤ n := (rootPoly_natDegree S).trans_le hS
  have hfac : rootPoly S = (X - C (u : ℂ)) * rootPoly R :=
    (Finset.mul_prod_erase S (fun s => X - C (s : ℂ)) hu).symm
  have hRbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, prodDist R x ≤ 6 * n * W := by
    intro x hx
    have h6 : 4 * W ≤ 6 * n * W := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right (by linarith) hW0
    by_cases hx2 : |x| ≤ 1 / 2
    swap
    · have h1 : 1 / 4 ≤ |x - u| := by
        have := abs_sub_abs_le_abs_sub x u
        linarith [not_le.1 hx2]
      have h2 := hSW x hx
      rw [hsplit] at h2
      have h3 := (mul_le_mul_of_nonneg_right h1 (prodDist_nonneg R x)).trans h2
      linarith
    rcases eq_or_ne x u with rfl | hne
    · have h1 := hBern x hx2 hQn hdeg
      have h2 : (rootPoly S).derivative.eval (x : ℂ) = (rootPoly R).eval (x : ℂ) := by
        rw [hfac, derivative_mul, derivative_X_sub_C]
        simp
      rwa [h2, norm_eval_rootPoly] at h1
    · have hmv : ‖(rootPoly S).eval (x : ℂ) - (rootPoly S).eval (u : ℂ)‖ ≤
          6 * n * W * ‖x - u‖ := by
        refine (convex_Icc (-(1 / 2) : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun y : ℝ => (rootPoly S).eval (y : ℂ))
          (f' := fun y : ℝ => (rootPoly S).derivative.eval (y : ℂ)) (fun y _ => ?_)
          (fun y hy => hBern y (abs_le.2 hy) hQn hdeg) ?_ (abs_le.1 hx2)
        · exact (((rootPoly S).hasDerivAt (y : ℂ)).comp_ofReal).hasDerivWithinAt
        · exact abs_le.1 (hu4.trans (by norm_num))
      have h0 : (rootPoly S).eval (u : ℂ) = 0 := by
        rw [hfac]
        simp
      rw [h0, sub_zero, norm_eval_rootPoly, hsplit, Real.norm_eq_abs, mul_comm (6 * n * W)] at hmv
      exact le_of_mul_le_mul_left hmv (abs_pos.2 (sub_ne_zero.2 hne))
  intro x hx
  have h1 : prodDist (insert v R) x ≤ (1 + 6 * D) * W := by
    have h2 : |x - v| ≤ |x - u| + |u - v| := abs_sub_le x u v
    have h3 := mul_le_mul_of_nonneg_right h2 (prodDist_nonneg R x)
    rw [add_mul, ← hsplit, ← hnew] at h3
    have h4 := mul_le_mul hD (hRbound x hx) (prodDist_nonneg R x) (div_nonneg hD0 hn0.le)
    have e : D / n * (6 * n * W) = 6 * D * W := by field_simp
    rw [e] at h4
    linarith [hSW x hx]
  have h5 : β * prodDist S 0 ≤ prodDist (insert v R) 0 := by
    rw [hsplit, hnew, zero_sub, zero_sub, abs_neg, abs_neg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hβ (prodDist_nonneg _ _)
  have hD1 : 0 < 1 + 6 * D := by linarith
  calc c * β / (1 + 6 * D) * prodDist (insert v R) x
      ≤ c * β / (1 + 6 * D) * ((1 + 6 * D) * W) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hc.le hβ0) hD1.le)
    _ = β * prodDist S 0 := by
        rw [hW]
        field_simp
    _ ≤ _ := h5

set_option maxHeartbeats 1600000 in
/-- **Below the Chebyshev density** the central value stays comparable with the norm. -/
theorem example_below {d t₁ : ℝ} (hd : 0 < d) (hd1 : d < 1) (ht₁ : 0 < t₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ R : ℝ, 0 ≤ R → R ≤ n / 2 →
      Example n (2 * d / π) t₁ ⌈2 * d / π * R⌉₊ c := by
  have hpi := pi_pos
  have h1d : 0 < 1 - d := by linarith
  obtain ⟨b, hb⟩ := exists_nat_gt (d / (1 - d) + 1)
  have hbd : d < b * (1 - d) := by
    have : d / (1 - d) < b := by linarith
    rwa [div_lt_iff₀ h1d] at this
  have hb1 : (1 : ℝ) ≤ b := by
    have : 0 ≤ d / (1 - d) := div_nonneg hd.le h1d.le
    linarith
  set μ := min t₁ 1 with hμ
  have hμ0 : 0 < μ := lt_min ht₁ one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  set β : ℝ := μ / (16 * π * b * (b + 1)) with hβ
  have hβ0 : 0 < β := by positivity
  set δ : ℝ := β / (1 + 6 * (8 * b + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hβ0 (by positivity)
  refine ⟨δ ^ (2 * b) / 3, by positivity,
    ⌈4 * π * b⌉₊ * 2 + ⌈2 / (1 - d)⌉₊ + 2 * b + 8, fun n hn R hR0 hR => ?_⟩
  set H := n / 2 with hH
  have hHn : 2 * H ≤ n ∧ n ≤ 2 * H + 1 := by omega
  have hn8 : 8 ≤ n := by omega
  have hbH : b < H := by omega
  have hH0 : 0 < H := by omega
  have hn1 : 1 ≤ n := by omega
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  have hHr : (n : ℝ) - 1 ≤ 2 * H := by
    have : (n : ℝ) ≤ 2 * H + 1 := by exact_mod_cast hHn.2
    linarith
  have hHr2 : 2 * (H : ℝ) ≤ n := by exact_mod_cast hHn.1
  have hH4 : 4 * π * b ≤ 2 * H := by
    have h1 : 4 * π * b ≤ ⌈4 * π * b⌉₊ := Nat.le_ceil _
    have h2 : (⌈4 * π * b⌉₊ : ℝ) ≤ H := by
      exact_mod_cast (by omega : ⌈4 * π * b⌉₊ ≤ H)
    have h3 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    linarith
  have hnd : 2 < n * (1 - d) := by
    have h1 : 2 / (1 - d) ≤ ⌈2 / (1 - d)⌉₊ := Nat.le_ceil _
    have h2 : (⌈2 / (1 - d)⌉₊ : ℝ) < n := by
      exact_mod_cast (by omega : ⌈2 / (1 - d)⌉₊ < n)
    have := h1.trans_lt h2
    rwa [div_lt_iff₀ h1d] at this
  set h : ℕ → ℝ := fun j => μ * (j + 1) / (2 * (b + 1)) with hh
  set v : ℕ → ℝ := fun j => sin (h j / n) with hv
  set u : ℕ → ℝ := evenZero H with hu
  have hh0 : ∀ j, 0 < h j := fun j => by simp only [hh]; positivity
  have hhb : ∀ j < b, h j ≤ μ / 2 := by
    intro j hj
    have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
    simp only [hh]
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (this.trans (le_add_of_nonneg_right zero_le_one)) hμ0.le
    linarith
  have hhn : ∀ j < b, h j / n ∈ Set.Ioo 0 (1 / (2 * n) + 0 * μ) ∨ h j / n = 1 / (2 * n) := by
    intro j hj
    have h1 : h j / n ≤ 1 / (2 * n) := by
      rw [div_le_div_iff₀ hn0 (by positivity)]
      have := mul_le_mul_of_nonneg_right ((hhb j hj).trans (by linarith : μ / 2 ≤ 1 / 2)) hn0.le
      linarith
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl ⟨div_pos (hh0 j) hn0, by linarith⟩
    · exact Or.inr h1
  have hhn' : ∀ j < b, h j / n ≤ 1 / (2 * n) := by
    intro j hj
    rcases hhn j hj with h | h
    · linarith [h.2]
    · exact h.le
  have h2n : 1 / (2 * (n : ℝ)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have harg : ∀ j < b, 0 < h j / n ∧ h j / n ≤ π / 2 := by
    intro j hj
    refine ⟨div_pos (hh0 j) hn0, (hhn' j hj).trans ?_⟩
    linarith [Real.two_le_pi]
  have hv0 : ∀ j < b, 0 < v j := fun j hj =>
    Real.sin_pos_of_pos_of_lt_pi (harg j hj).1 (by linarith [(harg j hj).2])
  have huf := evenZero_facts hH0
  have hu0 : ∀ j < H, 0 < u j := huf.2
  have hvu : ∀ j < b, ∀ i < H, v j < u i := by
    intro j hj i hi
    have h1 : h j / n < (i + 1 / 2) * π / (2 * H) := by
      refine (hhn' j hj).trans_lt ?_
      have hH' : (0 : ℝ) < H := by exact_mod_cast hH0
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : π ≤ (2 * i + 1) * π := le_mul_of_one_le_left hpi.le (by
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 hn0.le
      have h3 := mul_lt_mul_of_pos_right (by linarith [Real.two_le_pi] : (1 : ℝ) < π) hn0
      nlinarith
    refine Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [(harg j hj).1]) ?_ h1
    have hi' : (i : ℝ) + 1 ≤ H := by exact_mod_cast hi
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH0
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hvinj : Set.InjOn v (Set.Iio b) := by
    intro i hi j hj e
    have h1 := harg i hi
    have h2 := harg j hj
    have := Real.injOn_sin ⟨by linarith [h1.1], h1.2⟩ ⟨by linarith [h2.1], h2.2⟩ e
    rw [div_left_inj' hn0.ne'] at this
    simp only [hh] at this
    rw [div_left_inj' (by positivity), mul_right_inj' hμ0.ne', add_left_inj] at this
    exact_mod_cast this
  set f : ℕ → ℕ → ℝ := fun j i => if i < j then v i else u i with hf
  have hfpos : ∀ j ≤ b, ∀ i < H, 0 < f j i := by
    intro j hj i hi
    simp only [hf]
    split_ifs with h
    exacts [hv0 i (h.trans_le hj), hu0 i hi]
  have hfinj : ∀ j ≤ b, Set.InjOn (f j) (Set.Iio H) := by
    intro j hj i hi k hk e
    simp only [hf] at e
    split_ifs at e with h1 h2 h2
    · exact hvinj (h1.trans_le hj) (h2.trans_le hj) e
    · exact absurd e (hvu i (h1.trans_le hj) k hk).ne
    · exact absurd e.symm (hvu k (h2.trans_le hj) i hi).ne
    · exact huf.1 hi hk e
  set S : ℕ → Finset ℝ := fun j =>
    (Finset.range H).image (f j) ∪ (Finset.range H).image (fun i => -f j i) with hS
  have hcard : ∀ j ≤ b, (S j).card = 2 * H := fun j hj => (card_symm H _ (hfinj j hj) (hfpos j hj)).1
  have hmem : ∀ j x, x ∈ S j ↔ ∃ i < H, x = f j i ∨ x = -f j i := by
    intro j x
    simp only [hS, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      exacts [⟨i, hi, Or.inl rfl⟩, ⟨i, hi, Or.inr rfl⟩]
    · rintro ⟨i, hi, rfl | rfl⟩
      exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩]
  have hgood : ∀ j ≤ b, Good (S j) (δ ^ (2 * j)) := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      have hS0 : S 0 = evenZeros H := by
        simp only [hS, hf, not_lt_zero, ite_false, hu, evenZeros]
      rw [hS0, mul_zero, pow_zero, one_mul]
      have h1 := abs_chebyshev_even hH0 x
      have h2 := abs_chebyshev_even hH0 0
      have h3 : |(Chebyshev.T ℝ (2 * H : ℕ)).eval x| ≤ 1 :=
        Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)
      have h4 : |(Chebyshev.T ℝ (2 * H : ℕ)).eval 0| = 1 := by
        rw [← Real.cos_pi_div_two, Chebyshev.T_real_cos]
        have : (((2 * H : ℕ) : ℤ) : ℝ) * (π / 2) = (H : ℤ) * π := by
          push_cast
          ring
        rw [this, Real.abs_cos_int_mul_pi]
      have h5 : (0 : ℝ) < 2 ^ (2 * H - 1) := by positivity
      exact le_of_mul_le_mul_left (by rw [← h1, ← h2, h4]; exact h3) h5
    | succ j ih =>
      intro hj
      have hjb : j < b := hj
      have hjH : j < H := hjb.trans hbH
      have hprev := ih hjb.le
      have hfj : f j j = u j := by simp only [hf, lt_irrefl, ite_false]
      have hf1 : f (j + 1) j = v j := by simp only [hf, Nat.lt_succ_self, ite_true]
      have hfo : ∀ i, i ≠ j → f (j + 1) i = f j i := by
        intro i hi
        have : i < j + 1 ↔ i < j := by omega
        simp only [hf, this]
      have hu4 : u j ≤ 1 / 4 := by
        have h1 : u j ≤ (j + 1 / 2) * π / (2 * H) := Real.sin_le (by positivity)
        refine h1.trans ?_
        have h2 : (j : ℝ) + 1 ≤ b := by exact_mod_cast hjb
        have hH' : (0 : ℝ) < H := by exact_mod_cast hH0
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : (j + 1 / 2) * π ≤ b * π := mul_le_mul_of_nonneg_right (by linarith) hpi.le
        linarith
      have hujn : u j ≤ 2 * π * b / n := by
        have h1 : u j ≤ (j + 1 / 2) * π / (2 * H) := Real.sin_le (by positivity)
        refine h1.trans ?_
        have h2 : (j : ℝ) + 1 ≤ b := by exact_mod_cast hjb
        have hH' : (0 : ℝ) < H := by exact_mod_cast hH0
        rw [div_le_div_iff₀ (by positivity) hn0]
        have h3 : (j + 1 / 2) * π ≤ b * π := mul_le_mul_of_nonneg_right (by linarith) hpi.le
        have h4 : (n : ℝ) ≤ 4 * H := by linarith
        have h5 := mul_le_mul h3 h4 hn0.le (by positivity : (0 : ℝ) ≤ b * π)
        linarith
      have hvle : v j ≤ h j / n := Real.sin_le (harg j hjb).1.le
      have hvlow : h j / (2 * n) ≤ v j := by
        have h1 := Real.mul_le_sin (harg j hjb).1.le (harg j hjb).2
        refine le_trans ?_ h1
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.pi_le_four] : π ≤ 4)
          (mul_nonneg (hh0 j).le hn0.le)
        linarith
      have hβu : β * u j ≤ v j := by
        refine (mul_le_mul_of_nonneg_left hujn hβ0.le).trans (le_trans ?_ hvlow)
        have h1 : μ / (2 * (b + 1)) ≤ h j := by
          simp only [hh]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hμ0.le
            (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by positivity)
        have e : β * (2 * π * b / n) = (μ / (2 * (b + 1))) / (2 * n) * (1 / 2) := by
          have hb0 : (b : ℝ) ≠ 0 := by linarith
          rw [hβ]
          field_simp
          ring
        rw [e]
        have h2 : μ / (2 * (b + 1)) / (2 * n) ≤ h j / (2 * n) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        have h3 : (0 : ℝ) ≤ μ / (2 * (b + 1)) / (2 * n) := by positivity
        linarith
      have hdist : |u j - v j| ≤ (8 * b + 1) / n := by
        have h1 : v j ≤ 1 / n := hvle.trans ((hhn' j hjb).trans
          (div_le_div_of_nonneg_left zero_le_one hn0 (by linarith)))
        have h2 : 2 * π * b / n ≤ 8 * b / n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [Real.pi_le_four]) (Nat.cast_nonneg _)) hn0.le
        rw [add_div]
        have h3 := (hu0 j hjH).le
        have h4 := (hv0 j hjb).le
        have h5 : (0 : ℝ) ≤ 8 * b / n := by positivity
        have h6 : (0 : ℝ) ≤ 1 / n := by positivity
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have huj0 : 0 < u j := hu0 j hjH
      have hvj0 : 0 < v j := hv0 j hjb
      have key : ∀ i < H, i ≠ j → f j i ≠ u j ∧ f j i ≠ v j ∧ 0 < f j i := by
        intro i hi hij
        refine ⟨fun e => hij (hfinj j hjb.le hi hjH (e.trans hfj.symm)), fun e => ?_,
          hfpos j hjb.le i hi⟩
        have e' : f (j + 1) i = f (j + 1) j := by rw [hfo i hij, hf1, e]
        exact hij (hfinj (j + 1) hj hi hjH e')
      have hvu' : v j ≠ u j := (hvu j hjb j hjH).ne
      -- first replacement
      have hmu : u j ∈ S j := (hmem _ _).2 ⟨j, hjH, Or.inl hfj.symm⟩
      have hnv : v j ∉ (S j).erase (u j) := by
        intro hx
        obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        obtain ⟨i, hi, e | e⟩ := (hmem _ _).1 hx
        · rcases eq_or_ne i j with rfl | hij
          · exact hvu' (e.trans hfj)
          · exact (key i hi hij).2.1 e.symm
        · have := hfpos j hjb.le i hi
          linarith
      have g1 := good_replace (β := β) (D := 8 * b + 1) hn1 ((hcard j hjb.le).trans_le hHn.1)
        hmu hnv (by rw [abs_of_pos huj0]; exact hu4)
        (by rwa [abs_of_pos huj0, abs_of_pos hvj0]) hdist (by positivity) hβ0.le hprev
      set S1 := insert (v j) ((S j).erase (u j)) with hS1
      have hmu2 : -u j ∈ S1 := by
        refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by linarith, ?_⟩)
        exact (hmem _ _).2 ⟨j, hjH, Or.inr (by rw [hfj])⟩
      have hS1card : S1.card ≤ n := by
        rw [hS1, Finset.card_insert_of_notMem hnv, Finset.card_erase_of_mem hmu,
          hcard j hjb.le]
        omega
      have hnv2 : -v j ∉ S1.erase (-u j) := by
        intro hx
        obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
        rcases Finset.mem_insert.1 hx with e | hx
        · linarith
        obtain ⟨hne2, hx⟩ := Finset.mem_erase.1 hx
        obtain ⟨i, hi, e | e⟩ := (hmem _ _).1 hx
        · have := hfpos j hjb.le i hi
          linarith
        · have e' : v j = f j i := neg_inj.1 e
          rcases eq_or_ne i j with rfl | hij
          · exact hvu' (e'.trans hfj)
          · exact (key i hi hij).2.1 e'.symm
      have g2 := good_replace (β := β) (D := 8 * b + 1) (u := -u j) (v := -v j) hn1 hS1card
        hmu2 hnv2 (by rw [abs_neg, abs_of_pos huj0]; exact hu4)
        (by rwa [abs_neg, abs_neg, abs_of_pos huj0, abs_of_pos hvj0])
        (by rw [neg_sub_neg, abs_sub_comm]; exact hdist)
        (div_pos (mul_pos (by positivity) hβ0) (by positivity)) hβ0.le g1
      have hset : insert (-v j) (S1.erase (-u j)) = S (j + 1) := by
        ext x
        rw [hmem]
        constructor
        · intro hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact ⟨j, hjH, Or.inr (by rw [hf1])⟩
          obtain ⟨hx2, hx⟩ := Finset.mem_erase.1 hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact ⟨j, hjH, Or.inl hf1.symm⟩
          obtain ⟨hx1, hx⟩ := Finset.mem_erase.1 hx
          obtain ⟨i, hi, e⟩ := (hmem _ _).1 hx
          have hij : i ≠ j := by
            rintro rfl
            rw [hfj] at e
            exact e.elim hx1 hx2
          exact ⟨i, hi, by rwa [hfo i hij]⟩
        · rintro ⟨i, hi, e⟩
          rcases eq_or_ne i j with rfl | hij
          · rw [hf1] at e
            rcases e with rfl | rfl
            · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by linarith, ?_⟩)
              exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_self _ _
          · rw [hfo i hij] at e
            have hk := key i hi hij
            have hx : x ∈ S j := (hmem _ _).2 ⟨i, hi, e⟩
            have h1 : x ≠ u j := by
              rcases e with rfl | rfl
              · exact hk.1
              · intro h
                linarith [hk.2.2]
            have h2 : x ≠ -u j := by
              rcases e with rfl | rfl
              · intro h
                linarith [hk.2.2]
              · exact fun h => hk.1 (neg_inj.1 h)
            exact Finset.mem_insert_of_mem (Finset.mem_erase.2
              ⟨h2, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h1, hx⟩)⟩)
      rw [hset] at g2
      have e : δ ^ (2 * j) * β / (1 + 6 * (8 * b + 1)) * β / (1 + 6 * (8 * b + 1)) =
          δ ^ (2 * (j + 1)) := by
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ, pow_succ, hδ]
        ring
      rwa [e] at g2
  have hinside : Inside (S b) := by
    intro x hx
    obtain ⟨i, hi, e⟩ := (hmem _ _).1 hx
    have h1 := hfpos b le_rfl i hi
    have h2 : f b i < 1 := by
      have h3 : u i < 1 := by
        have h4 : (i + 1 / 2) * π / (2 * H) < π / 2 := by
          have hi' : (i : ℝ) + 1 ≤ H := by exact_mod_cast hi
          have hH' : (0 : ℝ) < H := by exact_mod_cast hH0
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := (i + 1 / 2) * π / (2 * H))
          (by
            have : (0 : ℝ) ≤ (i + 1 / 2) * π / (2 * H) := by positivity
            linarith) le_rfl h4
        rwa [Real.sin_pi_div_two] at this
      simp only [hf]
      split_ifs with h
      exacts [(hvu i h i hi).trans h3, h3]
    rcases e with rfl | rfl
    exacts [⟨by linarith, h2⟩, ⟨by linarith, by linarith⟩]
  set K := ⌈2 * d / π * R⌉₊ with hK
  have hKH : K ≤ H := by
    refine Nat.ceil_le.2 ?_
    have h1 : 2 * d / π ≤ 1 := by
      rw [div_le_one hpi]
      linarith [Real.two_le_pi]
    have h2 := mul_le_mul h1 hR hR0 zero_le_one
    have h3 : (n : ℝ) / 2 ≤ H + 1 / 2 := by linarith
    have h4 : 2 * d / π * R ≤ d * R := by
      refine mul_le_mul_of_nonneg_right ?_ hR0
      rw [div_le_iff₀ hpi]
      have := mul_le_mul_of_nonneg_left Real.two_le_pi hd.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left hR hd.le
    have h6 : d * (n / 2) ≤ (n : ℝ) / 2 - 1 := by linarith
    linarith
  set ρ : ℕ → ℝ := fun k => if Even k then f b (k / 2) else -f b (k / 2) with hρ
  have hρabs : ∀ k < K, |ρ k| = f b (k / 2) := by
    intro k hk
    have h1 := hfpos b le_rfl (k / 2) (by omega)
    simp only [hρ]
    split_ifs
    exacts [abs_of_pos h1, by rw [abs_neg, abs_of_pos h1]]
  have hρinj : Set.InjOn ρ (Set.Iio K) := by
    intro i hi k hk e
    have hi' : i < K := hi
    have hk' : k < K := hk
    have h1 := congrArg abs e
    rw [hρabs i hi', hρabs k hk'] at h1
    have h2 := hfinj b le_rfl (show i / 2 < H by omega) (show k / 2 < H by omega) h1
    have h3 := hfpos b le_rfl (i / 2) (by omega)
    simp only [hρ, h2] at e h3
    have h4 : (Even i ↔ Even k) := by
      split_ifs at e with a b' b'
      · exact ⟨fun _ => b', fun _ => a⟩
      · linarith
      · linarith
      · exact ⟨fun h => absurd h a, fun h => absurd h b'⟩
    rw [Nat.even_iff, Nat.even_iff] at h4
    omega
  have harcv : ∀ j < b, (n : ℝ) * arcsin (v j) = h j := by
    intro j hj
    simp only [hv]
    rw [Real.arcsin_sin (by linarith [(harg j hj).1]) (harg j hj).2]
    field_simp
  have hladder : Ladder (S b) n (2 * d / π) t₁ K := by
    refine ⟨ρ, hρinj, fun k hk => (hmem _ _).2 ⟨k / 2, by omega, ?_⟩, fun h0 => ?_,
      fun k hk1 hk => ?_⟩
    · simp only [hρ]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
    · rw [hρabs 0 h0]
      have hb0 : 0 < b := by
        have : (0 : ℝ) < b := by linarith
        exact_mod_cast this
      have h1 : f b (0 / 2) = v 0 := by
        simp only [hf, Nat.zero_div, hb0, ite_true]
      rw [h1, harcv 0 hb0]
      have := hhb 0 hb0
      have := min_le_left t₁ 1
      linarith
    · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hκ : (k : ℝ) / (2 * d / π) = k * π / (2 * d) := by
        field_simp
      rw [hρabs k hk, hκ]
      by_cases hkb : k / 2 < b
      · have h1 : f b (k / 2) = v (k / 2) := by simp only [hf, hkb, ite_true]
        rw [h1, harcv _ hkb]
        refine lt_of_le_of_lt ((hhb _ hkb).trans (by linarith : μ / 2 ≤ 1 / 2)) ?_
        rw [lt_div_iff₀ (by positivity)]
        have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have h3 := mul_le_mul h2 (le_refl π) hpi.le hk0.le
        linarith [Real.two_le_pi]
      · have h1 : f b (k / 2) = u (k / 2) := by simp only [hf, hkb, ite_false]
        have hi : k / 2 < H := by omega
        set i := k / 2 with hi'
        have hH' : (0 : ℝ) < H := by exact_mod_cast hH0
        have h2 : arcsin (u i) = (i + 1 / 2) * π / (2 * H) := by
          have h3 : (i : ℝ) + 1 ≤ H := by exact_mod_cast hi
          refine Real.arcsin_sin ?_ ?_
          · have : (0 : ℝ) ≤ (i + 1 / 2) * π / (2 * H) := by positivity
            linarith
          · rw [div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
        rw [h1, h2, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        have h4 : 2 * (i : ℝ) + 1 ≤ k + 1 := by
          exact_mod_cast (by omega : 2 * i + 1 ≤ k + 1)
        have h5 : 2 * (b : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * b ≤ k)
        have h6 : n * d * (k + 1) < 2 * H * k := by
          have h7 : (k : ℝ) * (n * (1 - d) - 1) > n * d := by
            have h8 : 2 * (b : ℝ) * (n * (1 - d) - 1) ≤ k * (n * (1 - d) - 1) :=
              mul_le_mul_of_nonneg_right h5 (by linarith)
            have h9 := mul_lt_mul_of_pos_right hbd hn0
            have h10 : (b : ℝ) * 2 ≤ b * (n * (1 - d)) :=
              mul_le_mul_of_nonneg_left hnd.le (Nat.cast_nonneg _)
            nlinarith
          have h11 := mul_le_mul_of_nonneg_right hHr hk0.le
          nlinarith
        have h12 : n * ((i + 1 / 2) * π) * (2 * d) ≤ n * d * (k + 1) * π := by
          have := mul_le_mul_of_nonneg_left h4
            (mul_nonneg (mul_nonneg hn0.le hd.le) hpi.le)
          nlinarith
        refine lt_of_le_of_lt h12 ?_
        have := mul_lt_mul_of_pos_right h6 hpi
        linarith
  have := example_of_le (n := n) ((hcard b le_rfl).trans_le hHn.1) hinside hladder
    (hgood b le_rfl)
  exact this

end ErdosSymmetricRootCounts
