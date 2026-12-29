import Conjectures.AGYStepanov.PlaneCurvePointUpperBound
import Conjectures.AsgarliGhiocaYipRootLabels
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.LinearCombination

/-!
# Square values of polynomials of degree at most four

Over a finite field of odd order `q`, a polynomial of degree at most four which is not a square
over the algebraic closure takes nonzero square values, and also nonsquare values, at most
`q / 2 + O(√q)` times. Two different monic quadratic polynomials without double roots therefore
take nonzero square values together at least `q / 4 - O(√q)` times.
-/

namespace UnitriangularCliques

open Finset Polynomial

open scoped Polynomial.Bivariate

universe u

/-- A polynomial with a simple root is not a square. -/
theorem not_square_of_simple_root {E : Type*} [Field E] {g : E[X]} {r : E} (h : g.eval r = 0)
    (h' : g.derivative.eval r ≠ 0) : ¬ ∃ s : E[X], g = s ^ 2 := by
  rintro ⟨s, rfl⟩
  apply h'
  rw [eval_pow, sq_eq_zero_iff] at h
  rw [derivative_pow]
  simp [h]

theorem irreducible_sq_sub {E : Type*} [Field E] {g : E[X]} (hg : ¬ ∃ s : E[X], g = s ^ 2) :
    Irreducible (X ^ 2 - C g : E[X][Y]) := by
  have hm : (X ^ 2 - C g : E[X][Y]).Monic := monic_X_pow_sub_C g two_ne_zero
  have hd : (X ^ 2 - C g : E[X][Y]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_natDegree']
  refine ⟨fun h => by rw [h, natDegree_one] at hd; omega, fun a b ha hb hab hbd => ?_⟩
  rw [hd] at hbd
  have hb1 : b.natDegree = 1 := by have := mem_Ioc.1 hbd; omega
  have hbX : b = X + C (b.coeff 0) := by
    have h1 := hb.as_sum
    rw [hb1] at h1
    simp only [range_one, sum_singleton, pow_zero, mul_one, pow_one] at h1
    exact h1
  apply hg
  refine ⟨b.coeff 0, ?_⟩
  have h2 := congrArg (eval (-b.coeff 0)) hab
  have h3 : b.eval (-b.coeff 0) = 0 := by
    conv_lhs => rw [hbX]
    simp
  rw [eval_mul, h3, mul_zero, eval_sub, eval_pow, eval_X, eval_C, neg_sq] at h2
  exact (sub_eq_zero.1 h2.symm).symm

/-- **Half of the values at most are squares, and half at most are nonsquares.** -/
theorem exists_card_square_values_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Type u) [Field k] [Fintype k],
    (2 : k) ≠ 0 → ∀ g : k[X], g.natDegree ≤ 4 →
    (¬ ∃ s : (AlgebraicClosure k)[X], g.map (algebraMap k (AlgebraicClosure k)) = s ^ 2) →
    ∀ Z : Finset k, ((∀ x ∈ Z, g.eval x ≠ 0 ∧ IsSquare (g.eval x)) ∨
      ∀ x ∈ Z, ¬ IsSquare (g.eval x)) →
    2 * (Z.card : ℝ) ≤ Fintype.card k + C * √(Fintype.card k) := by
  classical
  obtain ⟨C₀, hC₀⟩ := Bivariate.exists_card_le_add_mul_sqrt.{u} 2 2 2
  refine ⟨|C₀|, abs_nonneg _, fun k _ _ h2 g hg hsq Z hZ => ?_⟩
  let ψ := algebraMap k (AlgebraicClosure k)
  have hψ : Function.Injective ψ := ψ.injective
  obtain ⟨p, hp⟩ := CharP.exists k
  have hpp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have hpE : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap hψ p
  obtain ⟨e, -, hcard⟩ := FiniteField.card k p
  have h2E : (2 : AlgebraicClosure k) ≠ 0 := by
    have := (_root_.map_ne_zero ψ).2 h2
    rwa [map_ofNat] at this
  -- the sign
  obtain ⟨σ, hσ⟩ : ∃ σ : AlgebraicClosure k, ∀ x ∈ Z, ∃ y : AlgebraicClosure k, y ≠ 0 ∧
      y ^ 2 = ψ (g.eval x) ∧ y ^ Fintype.card k = σ * y := by
    rcases hZ with hZ | hZ
    · refine ⟨1, fun x hx => ?_⟩
      obtain ⟨h0, r, hr⟩ := hZ x hx
      refine ⟨ψ r, ?_, by rw [hr, map_mul, pow_two], by rw [← map_pow, FiniteField.pow_card, one_mul]⟩
      rw [_root_.map_ne_zero]
      rintro rfl
      exact h0 (by rw [hr, mul_zero])
    · refine ⟨-1, fun x hx => ?_⟩
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ψ (g.eval x)) (n := 2) two_pos
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hy
        exact hZ x hx (by rw [hy]; exact IsSquare.zero)
      refine ⟨y, hy0, hy, ?_⟩
      have h3 : (y ^ Fintype.card k) ^ 2 = y ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, hy, ← map_pow, FiniteField.pow_card]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exfalso
        obtain ⟨r, hr⟩ := Conjectures.AsgarliGhiocaYip.mem_base_of_pow_card h4
        apply hZ x hx
        refine ⟨r, hψ ?_⟩
        rw [← hy, map_mul, ← hr, pow_two]
      · rw [h4, neg_one_mul]
  have hch : ∀ x, ∃ y : AlgebraicClosure k, x ∈ Z → y ≠ 0 ∧
      y ^ 2 = ψ (g.eval x) ∧ y ^ Fintype.card k = σ * y := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨y, hy⟩ := hσ x hx; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose y hy using hch
  let f₁ : k → AlgebraicClosure k × AlgebraicClosure k := fun x => (ψ x, y x)
  let f₂ : k → AlgebraicClosure k × AlgebraicClosure k := fun x => (ψ x, -y x)
  have hf₁ : Function.Injective f₁ := fun a b h => hψ (Prod.mk.inj h).1
  have hf₂ : Function.Injective f₂ := fun a b h => hψ (Prod.mk.inj h).1
  have hdisj : Disjoint (Z.image f₁) (Z.image f₂) := by
    rw [disjoint_left]
    intro P hP hP'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hP
    obtain ⟨b, -, hab⟩ := mem_image.1 hP'
    obtain ⟨e1, e2⟩ := Prod.mk.inj hab
    have e1 : b = a := hψ e1
    subst e1
    have : 2 * y b = 0 := by linear_combination -e2
    exact (hy b ha).1 ((mul_eq_zero.1 this).resolve_left h2E)
  let G := g.map ψ
  have hGd : G.natDegree ≤ 4 := natDegree_map_le.trans hg
  have hcoefX : ∀ c : (AlgebraicClosure k)[X], c.natDegree = 0 →
      Bivariate.WeightedDegreeLE 2 2 (C c * X : (AlgebraicClosure k)[X][Y]) := by
    intro c hc
    have := Bivariate.WeightedDegreeLE.C_mul_X_pow (w := 2) (n := 2) (a := c) (j := 1) (by omega)
    rwa [pow_one] at this
  have key := hC₀ (AlgebraicClosure k) p e e.pos (X ^ 2 - C G) (C (C σ) * X) 1
    (monic_X_pow_sub_C _ two_ne_zero) (irreducible_sq_sub hsq) (by
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
      intro h
      have := congrArg (evalEval 0 1) h
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, evalEval_mul, evalEval_zero] at this
      norm_num [evalEval] at this
      exact h2E this)
    natDegree_X_pow_sub_C (by
      refine Bivariate.WeightedDegreeLE.sub ?_ (Bivariate.WeightedDegreeLE.C hGd)
      have := Bivariate.WeightedDegreeLE.C_mul_X_pow (w := 2) (n := 2 * 2)
        (a := (1 : (AlgebraicClosure k)[X])) (j := 2) (by simp)
      rwa [C_1, one_mul] at this)
    (hcoefX _ (natDegree_C _)) Bivariate.WeightedDegreeLE.one (Z.image f₁ ∪ Z.image f₂) (by
      intro P hP
      have hP' : ∃ x ∈ Z, ∃ z, P = (ψ x, z) ∧ z ≠ 0 ∧ z ^ 2 = ψ (g.eval x) ∧
          z ^ Fintype.card k = σ * z := by
        rcases mem_union.1 hP with h | h
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
          exact ⟨x, hx, _, rfl, hy x hx⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
          obtain ⟨h3, h4, h5⟩ := hy x hx
          refine ⟨x, hx, _, rfl, neg_ne_zero.2 h3, by rw [neg_sq, h4], ?_⟩
          have hodd : Odd (Fintype.card k) := by
            rw [← Nat.not_even_iff_odd]
            intro he
            exact h2 (by
              have := FiniteField.even_card_iff_char_two.2 (Nat.even_iff.1 he)
              have h6 := ringChar.spec k 2
              have h7 := (h6.2 (by rw [this])); exact_mod_cast h7)
          rw [hodd.neg_pow, h5, mul_neg]
      obtain ⟨x, -, z, rfl, h3, h4, h5⟩ := hP'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [evalEval_sub, evalEval_pow, evalEval_X, evalEval_C]
        rw [h4, eval_map_algebraMap, aeval_algebraMap_apply, sub_eq_zero]; rfl
      · rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, evalEval_mul, evalEval_X]
        refine mul_ne_zero ?_ h3
        norm_num [evalEval]; exact h2E
      · simp only; rw [← hcard, ← map_pow, FiniteField.pow_card]
      · simp
      · simp only [evalEval_one, one_mul, evalEval_mul, evalEval_X, evalEval_C, eval_C]
        rw [← hcard, h5])
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hf₁, card_image_of_injective _ hf₂]
    at key
  have hcR : (p : ℝ) ^ (e : ℕ) = Fintype.card k := by rw [hcard]; push_cast; rfl
  rw [hcR] at key
  push_cast at key
  have h9 := mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.sqrt_nonneg (Fintype.card k : ℝ))
  linarith

/-! ### Two quadratic polynomials -/

/-- The monic quadratic polynomial `(X - c)² + a`. -/
noncomputable def quad {k : Type*} [Field k] (c a : k) : k[X] := (X - C c) ^ 2 + C a

theorem eval_quad {k : Type*} [Field k] (c a x : k) : (quad c a).eval x = (x - c) ^ 2 + a := by
  simp [quad]

theorem natDegree_quad_le {k : Type*} [Field k] (c a : k) : (quad c a).natDegree ≤ 2 := by
  unfold quad; compute_degree

theorem eval_derivative_quad {k : Type*} [Field k] (c a x : k) :
    (quad c a).derivative.eval x = 2 * (x - c) := by
  simp [quad, derivative_pow]

theorem quad_ne_zero {k : Type*} [Field k] (c a : k) : quad c a ≠ 0 := by
  have h : (quad c a).coeff 2 = 1 := by
    have e : quad c a = X ^ 2 + C (-(2 * c)) * X + C (c ^ 2 + a) := by
      simp only [quad, map_neg, map_mul, map_add, map_pow, map_ofNat]; ring
    rw [e, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
  intro h0; rw [h0] at h; simp at h

theorem card_zeros_quad_le {k : Type*} [Field k] [DecidableEq k] (c a : k) (Z : Finset k)
    (hZ : ∀ x ∈ Z, (quad c a).eval x = 0) : Z.card ≤ 2 := by
  have h : Z ⊆ (quad c a).roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.2 ((mem_roots (quad_ne_zero c a)).2 (hZ x hx))
  exact (card_le_card h).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_quad_le c a)))

/-- Two monic quadratics without double roots take nonzero square values together at least
`q / 4 - O(√q)` times. -/
theorem exists_common_squares : ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : Type u) [Field k] [Fintype k],
    (2 : k) ≠ 0 → ∀ c a c' a' : k, a ≠ 0 → a' ≠ 0 → ∃ Z : Finset k,
      (∀ x ∈ Z, ((x - c) ^ 2 + a ≠ 0 ∧ IsSquare ((x - c) ^ 2 + a)) ∧
        ((x - c') ^ 2 + a' ≠ 0 ∧ IsSquare ((x - c') ^ 2 + a'))) ∧
      (Fintype.card k : ℝ) / 4 - K * √(Fintype.card k) - 4 ≤ Z.card := by
  classical
  obtain ⟨K, hK, hbound⟩ := exists_card_square_values_le.{u}
  refine ⟨K, hK, fun k _ _ h2 c a c' a' ha ha' => ?_⟩
  let ψ := algebraMap k (AlgebraicClosure k)
  have h2E : (2 : AlgebraicClosure k) ≠ 0 := by
    have := (_root_.map_ne_zero ψ).2 h2
    rwa [map_ofNat] at this
  have hs : 0 ≤ K * √(Fintype.card k : ℝ) := mul_nonneg hK (Real.sqrt_nonneg _)
  have hmap : ∀ c a : k, (quad c a).map ψ = quad (ψ c) (ψ a) := fun c a => by simp [quad]
  -- a root of a quadratic
  have hroot : ∀ c a : k, a ≠ 0 → ∃ u : AlgebraicClosure k, u ≠ 0 ∧ u ^ 2 = -ψ a := by
    intro c a ha
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-ψ a) (n := 2) two_pos
    refine ⟨u, ?_, hu⟩
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, neg_eq_zero, map_eq_zero] at hu
    exact ha hu
  have hnsq : ∀ c a : k, a ≠ 0 → ¬ ∃ s : (AlgebraicClosure k)[X], (quad c a).map ψ = s ^ 2 := by
    intro c a ha
    obtain ⟨u, hu, hu2⟩ := hroot c a ha
    rw [hmap]
    refine not_square_of_simple_root (r := ψ c + u) ?_ ?_
    · rw [eval_quad]; linear_combination hu2
    · rw [eval_derivative_quad, add_sub_cancel_left]; exact mul_ne_zero h2E hu
  let f := quad c a
  let g := quad c' a'
  let N₁ : Finset k := univ.filter fun x => ¬ IsSquare (f.eval x)
  let N₂ : Finset k := univ.filter fun x => ¬ IsSquare (g.eval x)
  let O₁ : Finset k := univ.filter fun x => f.eval x = 0
  let O₂ : Finset k := univ.filter fun x => g.eval x = 0
  let Z : Finset k := univ.filter fun x => (f.eval x ≠ 0 ∧ IsSquare (f.eval x)) ∧
    (g.eval x ≠ 0 ∧ IsSquare (g.eval x))
  have hZ : ∀ x ∈ Z, ((x - c) ^ 2 + a ≠ 0 ∧ IsSquare ((x - c) ^ 2 + a)) ∧
      ((x - c') ^ 2 + a' ≠ 0 ∧ IsSquare ((x - c') ^ 2 + a')) := by
    intro x hx
    have := (mem_filter.1 hx).2
    simpa only [f, g, eval_quad] using this
  have hO₁ : O₁.card ≤ 2 := card_zeros_quad_le c a _ fun x hx => (mem_filter.1 hx).2
  have hO₂ : O₂.card ≤ 2 := card_zeros_quad_le c' a' _ fun x hx => (mem_filter.1 hx).2
  have hN₁ := hbound k h2 f ((natDegree_quad_le c a).trans (by omega)) (hnsq c a ha) N₁
    (Or.inr fun x hx => (mem_filter.1 hx).2)
  have hN₂ := hbound k h2 g ((natDegree_quad_le c' a').trans (by omega)) (hnsq c' a' ha') N₂
    (Or.inr fun x hx => (mem_filter.1 hx).2)
  have hO₁' : (O₁.card : ℝ) ≤ 2 := by exact_mod_cast hO₁
  have hO₂' : (O₂.card : ℝ) ≤ 2 := by exact_mod_cast hO₂
  refine ⟨Z, hZ, ?_⟩
  by_cases hsame : c = c' ∧ a = a'
  · obtain ⟨rfl, rfl⟩ := hsame
    have hcov : (univ : Finset k) ⊆ Z ∪ N₁ ∪ O₁ := by
      intro x _
      simp only [mem_union, Z, N₁, O₁, mem_filter, mem_univ, true_and, f, g]
      tauto
    have h3 := (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_univ] at h3
    have h4 : (Fintype.card k : ℝ) ≤ Z.card + N₁.card + O₁.card := by exact_mod_cast h3
    have h5 : (0 : ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
    linarith
  · let N₃ : Finset k := univ.filter fun x => ¬ IsSquare ((f * g).eval x)
    have hfg : ¬ ∃ s : (AlgebraicClosure k)[X], (f * g).map ψ = s ^ 2 := by
      obtain ⟨u, hu, hu2⟩ := hroot c a ha
      have hex : ∃ r : AlgebraicClosure k, (r - ψ c) ^ 2 = -ψ a ∧ r - ψ c ≠ 0 ∧
          (r - ψ c') ^ 2 + ψ a' ≠ 0 := by
        by_contra! hcon
        have e1 := hcon (ψ c + u) (by rw [add_sub_cancel_left, hu2]) (by simpa using hu)
        have e2 := hcon (ψ c - u) (by rw [← hu2]; ring) (by simpa using hu)
        have e3 : 2 * 2 * u * (ψ c - ψ c') = 0 := by linear_combination e1 - e2
        have e4 : ψ c - ψ c' = 0 :=
          (mul_eq_zero.1 e3).resolve_left (mul_ne_zero (mul_ne_zero h2E h2E) hu)
        apply hsame
        refine ⟨ψ.injective (sub_eq_zero.1 e4), ψ.injective ?_⟩
        linear_combination ((ψ c - ψ c') + 2 * u) * e4 - e1 + hu2
      obtain ⟨r, hr1, hr2, hr3⟩ := hex
      rw [Polynomial.map_mul, hmap, hmap]
      have hr0 : (quad (ψ c) (ψ a)).eval r = 0 := by rw [eval_quad, hr1, neg_add_cancel]
      refine not_square_of_simple_root (r := r) ?_ ?_
      · rw [eval_mul, hr0, zero_mul]
      · rw [derivative_mul, eval_add, eval_mul, eval_mul, hr0, zero_mul, add_zero,
          eval_derivative_quad, eval_quad]
        exact mul_ne_zero (mul_ne_zero h2E hr2) hr3
    have hN₃ := hbound k h2 (f * g) (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_quad_le c a) (natDegree_quad_le c' a'))) hfg N₃
      (Or.inr fun x hx => (mem_filter.1 hx).2)
    -- every other value is counted twice
    have hpt : ∀ x : k, 2 ≤ 2 * (if x ∈ Z then 1 else 0) + 2 * (if x ∈ O₁ then 1 else 0) +
        2 * (if x ∈ O₂ then 1 else 0) + (if x ∈ N₁ then 1 else 0) + (if x ∈ N₂ then 1 else 0) +
        (if x ∈ N₃ then 1 else 0) := by
      intro x
      by_cases h3 : f.eval x = 0
      · rw [ite_eq_left (show x ∈ O₁ from mem_filter.2 ⟨mem_univ _, h3⟩)]; omega
      by_cases h4 : g.eval x = 0
      · rw [ite_eq_left (show x ∈ O₂ from mem_filter.2 ⟨mem_univ _, h4⟩)]; omega
      by_cases h5 : IsSquare (f.eval x) <;> by_cases h6 : IsSquare (g.eval x)
      · rw [ite_eq_left (show x ∈ Z from mem_filter.2 ⟨mem_univ _, ⟨h3, h5⟩, h4, h6⟩)]; omega
      · have h7 : x ∈ N₃ := mem_filter.2 ⟨mem_univ _, fun h => h6 (by
          rw [eval_mul] at h
          have := h.div h5
          rwa [mul_div_cancel_left₀ _ h3] at this)⟩
        rw [ite_eq_left h7, ite_eq_left (show x ∈ N₂ from mem_filter.2 ⟨mem_univ _, h6⟩)]; omega
      · have h7 : x ∈ N₃ := mem_filter.2 ⟨mem_univ _, fun h => h5 (by
          rw [eval_mul] at h
          have := h.div h6
          rwa [mul_div_cancel_right₀ _ h4] at this)⟩
        rw [ite_eq_left h7, ite_eq_left (show x ∈ N₁ from mem_filter.2 ⟨mem_univ _, h5⟩)]; omega
      · rw [ite_eq_left (show x ∈ N₁ from mem_filter.2 ⟨mem_univ _, h5⟩),
          ite_eq_left (show x ∈ N₂ from mem_filter.2 ⟨mem_univ _, h6⟩)]; omega
    have h3 := sum_le_sum fun x (_ : x ∈ (univ : Finset k)) => hpt x
    simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, smul_eq_mul,
      filter_univ_mem, Nat.cast_id] at h3
    have h4 : (Fintype.card k : ℝ) * 2 ≤ 2 * Z.card + 2 * O₁.card + 2 * O₂.card + N₁.card +
        N₂.card + N₃.card := by exact_mod_cast h3
    linarith

end UnitriangularCliques
