import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Determinants of functions sampled on a short interval

Three tools for the determinant method: a bound for determinants whose rows are close to truncated
Taylor polynomials with short arguments, a Taylor estimate uniform in parameters, and the
statement that smooth functions which are tiny at many separated nodes near `0` have limits all of
whose derivatives vanish at `0`.
-/

open Finset Filter Topology
open scoped ContDiff

namespace ErdosStretchedExponentialFrequencies

/-! ### Determinants -/

lemma abs_det_le_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (h : ∀ i j, |A i j| ≤ b i) :
    |A.det| ≤ (Fintype.card ι).factorial * ∏ i, b i := by
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, b i := by
        refine sum_le_sum fun σ _ => ?_
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [abs_mul, hs, one_mul, abs_prod, ← Equiv.prod_comp σ b]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h _ _
    _ = _ := by simp [Fintype.card_perm]

lemma sum_range_le_sum_injective {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : Function.Injective q) : ∑ i ∈ range (Fintype.card ι), i ≤ ∑ i, q i := by
  classical
  have key : ∀ (n : ℕ) (s : Finset ℕ), s.card = n → ∑ i ∈ range n, i ≤ ∑ i ∈ s, i := by
    intro n
    induction n with
    | zero => intro s _; simp
    | succ n ih =>
      intro s hs
      have hne : s.Nonempty := card_pos.1 (by omega)
      have hmax : n ≤ s.max' hne := by
        have : s ⊆ range (s.max' hne + 1) := fun x hx =>
          mem_range.2 (Nat.lt_succ_of_le (s.le_max' x hx))
        have := card_le_card this
        rw [card_range] at this
        omega
      rw [sum_range_succ, ← sum_erase_add s _ (s.max'_mem hne)]
      exact add_le_add (ih _ (by rw [card_erase_of_mem (s.max'_mem hne)]; omega)) hmax
  have h := key (Fintype.card ι) (univ.image q) (by rw [card_image_of_injective _ hq, card_univ])
  rwa [sum_image fun a _ b _ hab => hq hab] at h

/-- Rows close to polynomials of short argument have a small determinant. -/
lemma abs_det_le_taylor {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : Matrix ι ι ℝ) (c : Fin Q → ι → ℝ) (t : ι → ℝ) (δ ε : ℝ),
      0 ≤ δ → δ ≤ 1 → 0 ≤ ε → ε ≤ 1 → (∀ q i, |c q i| ≤ C) → (∀ a, |t a| ≤ δ) →
      (∀ a i, |R a i - ∑ q : Fin Q, t a ^ (q : ℕ) * c q i| ≤ ε) →
      |R.det| ≤ K * (δ ^ (∑ i ∈ range (Fintype.card ι), i) + ε) := by
  classical
  set M := Fintype.card ι
  refine ⟨(Fintype.card (ι → Option (Fin Q))) * (M.factorial * C ^ M), by positivity, ?_⟩
  intro R c t δ ε hδ hδ1 hε hε1 hc ht hR
  set e : ι → ι → ℝ := fun a i => R a i - ∑ q : Fin Q, t a ^ (q : ℕ) * c q i
  let v : ι → Option (Fin Q) → ι → ℝ := fun a o =>
    o.elim (e a) fun q => t a ^ (q : ℕ) • c q
  have hRv : R = fun a => ∑ o, v a o := by
    funext a i
    simp [v, e, Fintype.sum_option, Finset.sum_apply]
  have hdet : R.det = ∑ f : ι → Option (Fin Q), Matrix.det (fun a => v a (f a)) := by
    rw [hRv]
    exact (Matrix.detRowAlternating (R := ℝ) (n := ι)).toMultilinearMap.map_sum v
  rw [hdet]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ f : ι → Option (Fin Q), |Matrix.det (fun a => v a (f a))| ≤
      M.factorial * C ^ M * (δ ^ (∑ i ∈ range M, i) + ε) := by
    intro f
    have hT : 0 ≤ δ ^ (∑ i ∈ range M, i) := by positivity
    by_cases hf : ∃ a, f a = none
    · obtain ⟨a₀, ha₀⟩ := hf
      have h1 := abs_det_le_rows (fun a => v a (f a)) (fun a => if a = a₀ then ε else C) ?_
      · refine h1.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [prod_ite, prod_const, prod_const, filter_eq' univ a₀]
        simp only [mem_univ, ite_true, card_singleton, pow_one]
        have : C ^ #{x | ¬x = a₀} ≤ C ^ M := pow_le_pow_right₀ hC (card_le_univ _)
        have h2 : ε * C ^ #{x | ¬x = a₀} ≤ ε * C ^ M := by gcongr
        have : 0 ≤ C ^ M := by positivity
        nlinarith
      · intro a i
        by_cases ha : a = a₀
        · subst ha
          simpa [ha₀, v] using hR a i
        · simp only [ha, ite_false]
          show |v a (f a) i| ≤ C
          cases hfa : f a with
          | none => exact (hR a i).trans (hε1.trans hC)
          | some q =>
            simp only [v, Option.elim, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow]
            have : |t a| ^ (q : ℕ) ≤ 1 := pow_le_one₀ (abs_nonneg _) ((ht a).trans hδ1)
            nlinarith [hc q i, abs_nonneg (c q i)]
    · push Not at hf
      have : ∀ a, ∃ q, f a = some q := fun a => Option.ne_none_iff_exists'.1 (hf a)
      choose q hq using this
      have hv : (fun a => v a (f a)) = fun a => t a ^ (q a : ℕ) • c (q a) := by
        funext a; simp [v, hq]
      by_cases hinj : Function.Injective q
      · have h1 := abs_det_le_rows (fun a => v a (f a)) (fun a => δ ^ (q a : ℕ) * C) ?_
        · refine h1.trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, card_univ, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := sum_range_le_sum_injective (fun a => (q a : ℕ)) (Fin.val_injective.comp hinj)
          exact (pow_le_pow_of_le_one hδ hδ1 this).trans (by linarith)
        · intro a i
          have := congrFun (congrFun hv a) i
          rw [this]
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ht a) _) (hc _ _) (abs_nonneg _)
            (by positivity)
      · have : Matrix.det (fun a => v a (f a)) = 0 := by
          rw [hv]
          simp only [Function.Injective, not_forall] at hinj
          obtain ⟨a, b, hab, hne⟩ := hinj
          have h0 := (Matrix.detRowAlternating (R := ℝ) (n := ι)).toMultilinearMap.map_smul_univ
            (fun a => t a ^ (q a : ℕ)) (fun a => c (q a))
          have h2 : Matrix.det (fun a => c (q a)) = 0 :=
            Matrix.det_zero_of_row_eq hne (by simp [hab])
          have h3 : Matrix.det (fun a => t a ^ (q a : ℕ) • c (q a)) =
            (∏ a, t a ^ (q a : ℕ)) • Matrix.det (fun a => c (q a)) := h0
          rw [h3, h2, smul_zero]
        rw [this, abs_zero]
        positivity
  refine (sum_le_sum fun f _ => hterm f).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ### A Taylor bound -/

/-- A Taylor estimate for a chain of derivatives. -/
lemma taylor_chain (Q : ℕ) (h : ℕ → ℝ → ℝ) (ρ C : ℝ)
    (hd : ∀ q < Q, ∀ t ∈ Set.Icc 0 ρ, HasDerivAt (h q) (h (q + 1) t) t)
    (hC : ∀ t ∈ Set.Icc 0 ρ, |h Q t| ≤ C) :
    ∀ t ∈ Set.Icc 0 ρ, |h 0 t - ∑ q ∈ range Q, t ^ q * (h q 0 / q.factorial)| ≤ C * t ^ Q := by
  induction Q generalizing h with
  | zero => intro t ht; simpa using hC t ht
  | succ Q ih =>
    intro t ht
    have ih' := ih (fun q => h (q + 1)) (fun q hq => hd (q + 1) (by omega)) hC
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC t ht)
    set g : ℝ → ℝ := fun s => h 0 s - ∑ q ∈ range (Q + 1), s ^ q * (h q 0 / q.factorial)
    have hg : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt g
        (h 1 s - ∑ q ∈ range Q, s ^ q * (h (q + 1) 0 / q.factorial)) (Set.Icc 0 t) s := by
      intro s hs
      refine HasDerivAt.hasDerivWithinAt ?_
      refine (hd 0 (by omega) s ⟨hs.1, hs.2.trans ht.2⟩).sub ?_
      have h1 : ∀ q ∈ range (Q + 1), HasDerivAt (fun s : ℝ => s ^ q * (h q 0 / q.factorial))
          ((q : ℝ) * s ^ (q - 1) * (h q 0 / q.factorial)) s :=
        fun q _ => (hasDerivAt_pow q s).mul_const _
      have h2 := HasDerivAt.fun_sum h1
      convert h2 using 1
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      refine sum_congr rfl fun q _ => ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have h0 : g 0 = 0 := by
      simp [g, sum_range_succ']
    have := norm_image_sub_le_of_norm_deriv_le_segment' hg (C := C * t ^ Q) (fun s hs => by
      refine (ih' s ⟨hs.1, hs.2.le.trans ht.2⟩).trans ?_
      have := pow_le_pow_left₀ hs.1 hs.2.le Q
      gcongr) t ⟨ht.1, le_rfl⟩
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at this
    calc _ ≤ _ := this
      _ = _ := by ring

/-! ### Derivatives in the first variable -/

section param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the first variable of a function of a real number and a parameter. -/
noncomputable def dt (Φ : ℝ × E → ℝ) : ℝ × E → ℝ := fun x => fderiv ℝ Φ x (1, 0)

lemma dt_contDiffAt {Φ : ℝ × E → ℝ} {x : ℝ × E} (h : ContDiffAt ℝ ∞ Φ x) :
    ContDiffAt ℝ ∞ (dt Φ) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma dt_iterate_contDiffAt {Φ : ℝ × E → ℝ} {x : ℝ × E} (h : ContDiffAt ℝ ∞ Φ x) (q : ℕ) :
    ContDiffAt ℝ ∞ (dt^[q] Φ) x := by
  induction q with
  | zero => exact h
  | succ q ih => rw [Function.iterate_succ_apply']; exact dt_contDiffAt ih

lemma dt_hasDerivAt {Φ : ℝ × E → ℝ} {x : ℝ × E} (h : ContDiffAt ℝ ∞ Φ x) :
    ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => Φ (t, y.2)) (dt Φ y) y.1 := by
  have h1 : ContDiffAt ℝ 1 Φ x := h.of_le (by exact_mod_cast le_top)
  filter_upwards [h1.eventually (by simp)] with y hy
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ y) (y.1, y.2) :=
    (hy.differentiableAt (by simp)).hasFDerivAt
  exact h2.comp_hasDerivAt y.1 ((hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2))

lemma iteratedDeriv_eq_dt {Φ : ℝ × E → ℝ} {p : E} (h : ContDiffAt ℝ ∞ Φ (0, p)) (q : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), iteratedDeriv q (fun t => Φ (t, p)) t = dt^[q] Φ (t, p) := by
  induction q with
  | zero => exact Eventually.of_forall fun t => by simp [iteratedDeriv_zero]
  | succ q ih =>
    have hc : Tendsto (fun t : ℝ => (t, p)) (𝓝 0) (𝓝 (0, p)) :=
      (Continuous.prodMk_left p).tendsto 0
    filter_upwards [ih.eventually_nhds, hc.eventually (dt_hasDerivAt (dt_iterate_contDiffAt h q))]
      with t h1 h2
    rw [iteratedDeriv_succ, Function.iterate_succ_apply', Filter.EventuallyEq.deriv_eq h1]
    exact h2.deriv

/-- Uniform Taylor expansion with bounded coefficients near a point of smoothness. -/
lemma uniform_taylor {Φ : ℝ × E → ℝ} {p₀ : E} (h : ContDiffAt ℝ ∞ Φ (0, p₀)) (Q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ p in 𝓝 p₀, ∃ c : ℕ → ℝ, (∀ q < Q, |c q| ≤ C) ∧
      ∀ t ∈ Set.Icc 0 ρ, |Φ (t, p) - ∑ q ∈ range Q, t ^ q * c q| ≤ C * t ^ Q := by
  have hb : ∀ q, ∀ᶠ y in 𝓝 ((0 : ℝ), p₀), |dt^[q] Φ y| ≤ |dt^[q] Φ (0, p₀)| + 1 := by
    intro q
    have := (dt_iterate_contDiffAt h q).continuousAt.abs
    exact (this.eventually_lt continuousAt_const (by simp)).mono fun _ h => h.le
  set C := 1 + ∑ q ∈ range (Q + 1), (|dt^[q] Φ (0, p₀)| + 1)
  have hC : ∀ q < Q + 1, |dt^[q] Φ (0, p₀)| + 1 ≤ C := fun q hq => by
    have := single_le_sum (f := fun q => |dt^[q] Φ (0, p₀)| + 1) (fun _ _ => by positivity)
      (mem_range.2 hq)
    linarith
  have hall : ∀ᶠ y in 𝓝 ((0 : ℝ), p₀), ∀ q ∈ range (Q + 1), |dt^[q] Φ y| ≤ C ∧
      HasDerivAt (fun t => dt^[q] Φ (t, y.2)) (dt^[q + 1] Φ y) y.1 := by
    rw [Finset.eventually_all]
    intro q hq
    filter_upwards [hb q, dt_hasDerivAt (dt_iterate_contDiffAt h q)] with y h1 h2
    exact ⟨h1.trans (hC q (mem_range.1 hq)), by rwa [Function.iterate_succ_apply']⟩
  rw [nhds_prod_eq, eventually_prod_iff] at hall
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hall
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hpa
  refine ⟨C, ?_, ρ / 2, by positivity, ?_⟩
  · have : 0 ≤ ∑ q ∈ range (Q + 1), (|dt^[q] Φ (0, p₀)| + 1) := by positivity
    linarith
  filter_upwards [hpb] with p hp
  have hin : ∀ t ∈ Set.Icc 0 (ρ / 2), ∀ q ∈ range (Q + 1), |dt^[q] Φ (t, p)| ≤ C ∧
      HasDerivAt (fun t => dt^[q] Φ (t, p)) (dt^[q + 1] Φ (t, p)) t := by
    intro t ht
    refine hab (hball ?_) hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  refine ⟨fun q => dt^[q] Φ (0, p) / q.factorial, ?_, ?_⟩
  · intro q hq
    rw [abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast q.factorial_pos)).trans ?_
    exact (hin 0 ⟨le_rfl, by positivity⟩ q (mem_range.2 (by omega))).1
  · exact taylor_chain Q (fun q t => dt^[q] Φ (t, p)) (ρ / 2) C
      (fun q hq t ht => (hin t ht q (mem_range.2 (by omega))).2)
      (fun t ht => (hin t ht Q (mem_range.2 (by omega))).1)

end param

/-! ### Functions that are tiny at many separated nodes -/

/-- Along `l`, the functions `f j` are smaller than any power of `1 / N j` at arbitrarily many
nodes in `[0, δ j]` whose gaps are at least `c / N j`. -/
def SmallNodes {ι : Type*} (l : Filter ι) (N δ : ι → ℝ) (c : ℝ) (f : ι → ℝ → ℝ) : Prop :=
  ∀ n L : ℕ, ∀ᶠ j in l, ∃ t : ℕ → ℝ,
    (∀ i < n, 0 ≤ t i ∧ t i ≤ δ j ∧ |f j (t i)| ≤ ((N j) ^ L)⁻¹) ∧
      ∀ i, i + 1 < n → t i + c / N j ≤ t (i + 1)

lemma SmallNodes.deriv {ι : Type*} {l : Filter ι} {N δ : ι → ℝ} {c : ℝ} {f f' : ι → ℝ → ℝ}
    (hc : 0 < c) (hN : Tendsto N l atTop) (h : SmallNodes l N δ c f)
    (hf : ∀ᶠ j in l, ∀ t ∈ Set.Icc 0 (δ j), HasDerivAt (f j) (f' j t) t) :
    SmallNodes l N δ c f' := by
  intro n L
  filter_upwards [h (2 * n) (L + 2), hf, hN.eventually_ge_atTop (2 / c),
    hN.eventually_ge_atTop 1] with j ⟨t, ht, hs⟩ hd hNc hN1
  have hN0 : 0 < N j := by linarith
  have hsep : 0 < c / N j := by positivity
  have hx : ∀ i, ∃ ξ, i < n → t (2 * i) < ξ ∧ ξ < t (2 * i + 1) ∧
      f' j ξ = (f j (t (2 * i + 1)) - f j (t (2 * i))) / (t (2 * i + 1) - t (2 * i)) := by
    intro i
    by_cases hi : i < n
    · have h1 := hs (2 * i) (by omega)
      have hlt : t (2 * i) < t (2 * i + 1) := by linarith
      have hsub : ∀ x ∈ Set.Icc (t (2 * i)) (t (2 * i + 1)), x ∈ Set.Icc 0 (δ j) := fun x hx =>
        ⟨(ht (2 * i) (by omega)).1.trans hx.1, hx.2.trans (ht (2 * i + 1) (by omega)).2.1⟩
      obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (f j) (f' j) hlt
        (fun x hx => (hd x (hsub x hx)).continuousAt.continuousWithinAt)
        (fun x hx => hd x (hsub x (Set.Ioo_subset_Icc_self hx)))
      exact ⟨ξ, fun _ => ⟨hξ.1, hξ.2, he⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ξ hξ using hx
  refine ⟨ξ, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hξ i hi
    have ha := ht (2 * i) (by omega)
    have hb := ht (2 * i + 1) (by omega)
    refine ⟨ha.1.trans h1.le, h2.le.trans hb.2.1, ?_⟩
    have hgap : c / N j ≤ t (2 * i + 1) - t (2 * i) := by linarith [hs (2 * i) (by omega)]
    rw [h3, abs_div, abs_of_pos (hsep.trans_le hgap), div_le_iff₀ (hsep.trans_le hgap)]
    have h4 : |f j (t (2 * i + 1)) - f j (t (2 * i))| ≤ 2 * ((N j) ^ (L + 2))⁻¹ := by
      refine (abs_sub _ _).trans ?_
      linarith [ha.2.2, hb.2.2]
    refine h4.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hgap (by positivity)))
    have h5 : 2 ≤ c * N j := by
      rw [div_le_iff₀ hc] at hNc; linarith
    rw [pow_add, mul_inv, ← div_eq_mul_inv ((N j ^ L)⁻¹) , mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ (by positivity) hN0]
    have h6 : 0 < (N j ^ L)⁻¹ := by positivity
    have : 0 ≤ (N j ^ L)⁻¹ * N j * (c * N j - 2) := by
      have : 0 ≤ c * N j - 2 := by linarith
      positivity
    nlinarith
  · have h1 := (hξ i (by omega)).2.1
    have h2 := (hξ (i + 1) (by omega)).1
    have h3 := hs (2 * i + 1) (by omega)
    have h4 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
    rw [h4] at h2
    linarith

/-- Smooth families that are tiny at many separated nodes near zero converge to a function whose
derivatives at zero all vanish. -/
lemma SmallNodes.iteratedDeriv_eq_zero {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.NeBot] {N δ : ι → ℝ} {c : ℝ} (hc : 0 < c) (hN : Tendsto N l atTop)
    (hδ : Tendsto δ l (𝓝 0)) {Φ : ℝ × E → ℝ} {p₀ : E} {p : ι → E} (hp : Tendsto p l (𝓝 p₀))
    (hΦ : ContDiffAt ℝ ∞ Φ (0, p₀))
    (h : SmallNodes l N δ c fun j t => Φ (t, p j)) (q : ℕ) :
    iteratedDeriv q (fun t => Φ (t, p₀)) 0 = 0 := by
  have hs : ∀ q, SmallNodes l N δ c fun j t => dt^[q] Φ (t, p j) := by
    intro q
    induction q with
    | zero => exact h
    | succ q ih =>
      refine ih.deriv hc hN ?_
      have h1 := dt_hasDerivAt (dt_iterate_contDiffAt hΦ q)
      rw [nhds_prod_eq, eventually_prod_iff] at h1
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := h1
      obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hpa
      filter_upwards [hp.eventually hpb, hδ.eventually_lt_const hρ] with j h2 h3 t ht
      rw [Function.iterate_succ_apply']
      refine hab (hball ?_) h2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt h3
  rw [(iteratedDeriv_eq_dt hΦ q).self_of_nhds]
  have hq := hs q 1 1
  choose! t ht using hq.exists_mem.choose_spec.2
  have hmem := hq.exists_mem.choose_spec.1
  have hev : ∀ᶠ j in l, 0 ≤ t j 0 ∧ t j 0 ≤ δ j ∧ |dt^[q] Φ (t j 0, p j)| ≤ ((N j) ^ 1)⁻¹ := by
    filter_upwards [hmem] with j hj using (ht j hj).1 0 one_pos
  have ht0 : Tendsto (fun j => t j 0) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ
      (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2.1)
  have hlim := (dt_iterate_contDiffAt hΦ q).continuousAt.tendsto.comp (ht0.prodMk_nhds hp)
  have hzero : Tendsto (fun j => dt^[q] Φ (t j 0, p j)) l (𝓝 0) := by
    refine squeeze_zero_norm' (hev.mono fun _ h => h.2.2) ?_
    simpa [Pi.inv_def] using hN.inv_tendsto_atTop
  exact tendsto_nhds_unique hlim hzero

end ErdosStretchedExponentialFrequencies
