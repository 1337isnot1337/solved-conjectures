import Definitions.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet
open scoped BigOperators


namespace CurgusMascioniQuadratic

noncomputable section

/-- The two possible bottleneck costs for the unordered pairs `{u,-u}`, `{v,-v}`. -/
def centeredMatch (u v : ℂ) : ℝ := min ‖u - v‖ ‖u + v‖

theorem centeredMatch_le (u v : ℂ) (h : u ^ 2 - v ^ 2 = 1) :
    centeredMatch u v  ≤  1 := by
  have hd : (u - v) * (u + v) = 1 := by
    calc (u-v)*(u+v) = u^2-v^2 := by ring
      _ = 1 := h
  have hm : ‖u - v‖ * ‖u + v‖ = 1 := by
    rw [← Complex.norm_mul, hd]
    rw [Complex.norm_def, Complex.normSq_one, Real.sqrt_one]
  change min ‖u - v‖ ‖u + v‖  ≤  1
  by_contra! hn
  have ha := (lt_min_iff.mp hn).1
  have hb := (lt_min_iff.mp hn).2
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

def inputRoot (s : ℝ) : ℂ := ⟨Real.sqrt s, 0⟩
def outputRoot (s : ℝ) : ℂ := ⟨0, Real.sqrt (1-s)⟩

theorem inputRoot_sq (s : ℝ) (hs : 0  ≤  s) :
    inputRoot s ^ 2 = (s : ℂ) := by
  apply Complex.ext
  · rw [pow_two]
    change Real.sqrt s * Real.sqrt s - 0 * 0 = s
    nlinarith [Real.sq_sqrt hs]
  · rw [pow_two]
    change Real.sqrt s * 0 + 0 * Real.sqrt s = 0
    ring

theorem outputRoot_sq (s : ℝ) (hs : s  ≤  1) :
    outputRoot s ^ 2 = (s : ℂ) - 1 := by
  apply Complex.ext
  · rw [pow_two]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    change 0 * 0 - Real.sqrt (1-s) * Real.sqrt (1-s) = s - 1
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hs)]
  · rw [pow_two]
    simp [outputRoot, Complex.mul_im]

theorem attaining (s : ℝ) (h0 : 0  ≤  s) (h1 : s  ≤  1) :
    centeredMatch (inputRoot s) (outputRoot s) = 1 := by
  have ha := Real.sq_sqrt h0
  have hb := Real.sq_sqrt (sub_nonneg.mpr h1)
  have hd : ‖inputRoot s - outputRoot s‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, inputRoot, outputRoot, sub_zero, zero_sub]
    nlinarith
  have he : ‖inputRoot s + outputRoot s‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, inputRoot, outputRoot, add_zero, zero_add]
    nlinarith
  have hd' : ‖inputRoot s - outputRoot s‖ = 1 := by
    nlinarith [norm_nonneg (inputRoot s - outputRoot s)]
  have he' : ‖inputRoot s + outputRoot s‖ = 1 := by
    nlinarith [norm_nonneg (inputRoot s + outputRoot s)]
  simp [centeredMatch, hd', he']

theorem squared_diameter (s : ℝ) (hs : 0  ≤  s) :
    ‖inputRoot s - (-inputRoot s)‖ ^ 2 = 4*s := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, inputRoot, neg_zero, sub_zero, zero_mul, add_zero]
  nlinarith [Real.sq_sqrt hs]

theorem distinct_diameters {s t : ℝ} (hs : 0  ≤  s) (ht : 0  ≤  t) (hst : s ≠ t) :
    ‖inputRoot s - (-inputRoot s)‖ ≠ ‖inputRoot t - (-inputRoot t)‖ := by
  intro h
  have h2 := congrArg (fun x : ℝ => x ^ 2) h
  rw [squared_diameter s hs, squared_diameter t ht] at h2
  exact hst (by linarith)

def rootPair (u : ℂ) : Fin 2 → ℂ := ![u, -u]

def rootMatchCost (u v : ℂ) (σ : Equiv.Perm (Fin 2)) : ℝ :=
  max ‖rootPair u 0 - rootPair v (σ 0)‖ ‖rootPair u 1 - rootPair v (σ 1)‖

theorem rootMatch_identity (u v : ℂ) :
    rootMatchCost u v (Equiv.refl _) = ‖u-v‖ := by
  simp [rootMatchCost, rootPair]
  rw [show -u+v = -(u-v) by ring, norm_neg]

theorem rootMatch_swap (u v : ℂ) :
    rootMatchCost u v (Equiv.swap 0 1) = ‖u+v‖ := by
  simp [rootMatchCost, rootPair]
  rw [show -u-v = -(u+v) by ring, norm_neg]

theorem perm_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ = Equiv.refl _ ∨ σ = Equiv.swap 0 1 := by
  have h : σ 0 ≠ σ 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (σ.injective e)
  rcases Fin.eq_zero_or_eq_succ (σ 0) with h0 | ⟨j, h0⟩
  · have h1 : σ 1 = 1 := by
      rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨j, h1⟩
      · exact (h (h0.trans h1.symm)).elim
      · have hj : j = 0 := Subsingleton.elim _ _
        simpa [hj] using h1
    left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · have hj : j = 0 := Subsingleton.elim _ _
    have h0' : σ 0 = 1 := by simpa [hj] using h0
    have h1 : σ 1 = 0 := by
      rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨k, h1⟩
      · exact h1
      · have hk : k = 0 := Subsingleton.elim _ _
        have h1' : σ 1 = 1 := by simpa [hk] using h1
        exact (h (h0'.trans h1'.symm)).elim
    right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h0'
    · simpa using h1

/-- The least bottleneck cost for the actual permutations of two labelled roots. -/
theorem centeredMatch_exact (u v : ℂ) :
    (∀ σ, centeredMatch u v  ≤  rootMatchCost u v σ) ∧
    ∃ σ, centeredMatch u v = rootMatchCost u v σ := by
  constructor
  · intro σ
    rcases perm_two_cases σ with rfl | rfl
    · rw [rootMatch_identity]; exact min_le_left _ _
    · rw [rootMatch_swap]; exact min_le_right _ _
  · by_cases h : ‖u-v‖  ≤  ‖u+v‖
    · exact ⟨Equiv.refl _, by rw [rootMatch_identity, centeredMatch, min_eq_left h]⟩
    · exact ⟨Equiv.swap 0 1, by rw [rootMatch_swap, centeredMatch, min_eq_right (le_of_not_ge h)]⟩

open Polynomial

def centeredPolynomial (w : ℂ) : ℂ[X] := X ^ 2 - C w

def quadraticOperator (f : ℂ[X]) : ℂ[X] :=
  f + C (1/2 : ℂ) * derivative (derivative f)

theorem operator_centered (w : ℂ) :
    quadraticOperator (centeredPolynomial w) = centeredPolynomial (w - 1) := by
  simp only [quadraticOperator, centeredPolynomial, derivative_C, sub_zero,
    derivative_X_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, derivative_C_mul_X,
    ← map_mul, map_sub]
  have h : (1/2 : ℂ) * 2 = 1 := by norm_num
  rw [h, map_one]
  ring

theorem centered_factors (w u : ℂ) (h : u ^ 2 = w) :
    centeredPolynomial w = (X - C u) * (X - C (-u)) := by
  rw [← h]
  simp only [centeredPolynomial, map_pow, map_neg]
  ring

theorem realizing_polynomials (s : ℝ) (hs : 0  ≤  s) (ht : s  ≤  1) :
    ∃ f : ℂ[X],
      f = (X - C (inputRoot s)) * (X - C (-(inputRoot s))) ∧
      quadraticOperator f = (X - C (outputRoot s)) * (X - C (-(outputRoot s))) ∧
      (∀ σ, 1  ≤  rootMatchCost (inputRoot s) (outputRoot s) σ) ∧
      (∃ σ, 1 = rootMatchCost (inputRoot s) (outputRoot s) σ) := by
  refine ⟨centeredPolynomial (s : ℂ), centered_factors _ _ (inputRoot_sq s hs), ?_, ?_⟩
  · rw [operator_centered]
    exact centered_factors _ _ (outputRoot_sq s ht)
  · simpa only [attaining s hs ht] using centeredMatch_exact (inputRoot s) (outputRoot s)

def translatedMatchCost (c u v : ℂ) (σ : Equiv.Perm (Fin 2)) : ℝ :=
  max ‖(c + rootPair u 0) - (c + rootPair v (σ 0))‖
      ‖(c + rootPair u 1) - (c + rootPair v (σ 1))‖

theorem translatedMatchCost_eq (c u v : ℂ) (σ : Equiv.Perm (Fin 2)) :
    translatedMatchCost c u v σ = rootMatchCost u v σ := by
  simp [translatedMatchCost, rootMatchCost]

theorem coeff_quad_form (f : ℂ[X]) (hf : f.natDegree = 2) :
    ∃ a c w : ℂ, a ≠ 0 ∧ f = C a * ((X - C c)^2 - C w) := by
  let a := f.coeff 2
  let b := f.coeff 1
  let d := f.coeff 0
  let c := -b / (2*a)
  let w := c^2 - d/a
  have ha : a ≠ 0 := by
    have hn : f ≠ 0 := by rintro rfl; simp at hf
    unfold a
    rw [← hf]
    exact leadingCoeff_ne_zero.mpr hn
  have hc : b = -(2*a*c) := by
    dsimp [c]
    field_simp [ha]
  have hd : d = a * (c^2-w) := by
    dsimp [w]
    field_simp [ha]
    ring
  have hf' : f = C a * X^2 + C b * X + C d := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hf]
    simp [Finset.sum_range_succ, a, b, d]
    ring
  refine ⟨a,c,w,ha,?_⟩
  rw [hf', hc, hd]
  simp only [map_neg, map_mul, map_ofNat, map_sub, map_pow]
  ring

theorem operator_translated (a c w : ℂ) :
    quadraticOperator (C a * ((X - C c)^2 - C w)) =
      C a * ((X - C c)^2 - C (w-1)) := by
  have ht : C (1/2 : ℂ) * (2 : ℂ[X]) = 1 := by
    rw [show (2 : ℂ[X]) = C (2:ℂ) from (map_ofNat C 2).symm, ← map_mul]
    have hc : (1/2:ℂ) * 2 = 1 := by norm_num
    rw [hc, map_one]
  simp [quadraticOperator, pow_two, derivative_mul, map_sub]
  ring_nf
  have hc : C a * C (1/2 : ℂ) * (2 : ℂ[X]) = C a := by rw [mul_assoc, ht, mul_one]
  rw [hc]
  ring

theorem translated_factors (a c w u : ℂ) (hu : u^2 = w) :
    C a * ((X - C c)^2 - C w) =
      C a * (X - C (c+u)) * (X - C (c-u)) := by
  rw [← hu]
  simp only [map_add, map_sub, map_pow]
  ring

/-- Every degree-two complex polynomial and its image admit root labellings
with an actual permutation of the two labels of bottleneck cost at most one. -/
theorem arbitrary_quadratic_matching (f : ℂ[X]) (hf : f.natDegree = 2) :
    ∃ a c u v : ℂ, a ≠ 0 ∧
      f = C a * (X - C (c+u)) * (X - C (c-u)) ∧
      quadraticOperator f = C a * (X - C (c+v)) * (X - C (c-v)) ∧
      ∃ σ, translatedMatchCost c u v σ  ≤  1 := by
  obtain ⟨a,c,w,ha,rfl⟩ := coeff_quad_form f hf
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (w-1) (by decide : 0 < 2)
  have h : u^2-v^2 = 1 := by rw [hu, hv]; ring
  obtain ⟨σ,hσ⟩ := (centeredMatch_exact u v).2
  refine ⟨a,c,u,v,ha,translated_factors _ _ _ _ hu,?_,σ,?_⟩
  · rw [operator_translated]
    exact translated_factors _ _ _ _ hv
  · rw [translatedMatchCost_eq, ← hσ]
    exact centeredMatch_le u v h

theorem operator_linear_unchanged (f : ℂ[X]) (hf : f.natDegree  ≤  1) :
    quadraticOperator f = f := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hf
  simp [quadraticOperator]

theorem roots_of_factored_quad (a r s : ℂ) (ha : a ≠ 0) :
    (C a * (X - C r) * (X - C s)).roots = ({r} : Multiset ℂ) + {s} := by
  rw [mul_assoc, roots_C_mul _ ha, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]

theorem arbitrary_quadratic_root_bound (f : ℂ[X]) (hf : f.natDegree = 2) :
    ∃ c u v : ℂ,
      f.roots = ({c+u} : Multiset ℂ) + {c-u} ∧
      (quadraticOperator f).roots = ({c+v} : Multiset ℂ) + {c-v} ∧
      ∃ σ, translatedMatchCost c u v σ  ≤  1 := by
  obtain ⟨a,c,u,v,ha,hf',hTf,σ,hσ⟩ := arbitrary_quadratic_matching f hf
  refine ⟨c,u,v,?_,?_,σ,hσ⟩
  · rw [hf']
    exact roots_of_factored_quad _ _ _ ha
  · rw [hTf]
    exact roots_of_factored_quad _ _ _ ha

/-- Sharp matching cost and multiplicities for each member of the interval family. -/
theorem interval_root_extremizers (s : ℝ) (hs : 0  ≤  s) (ht : s  ≤  1) :
    let f := centeredPolynomial (s : ℂ)
    f.roots = ({inputRoot s} : Multiset ℂ) + {-(inputRoot s)} ∧
    (quadraticOperator f).roots = ({outputRoot s} : Multiset ℂ) + {-(outputRoot s)} ∧
    (∀ σ, 1  ≤  rootMatchCost (inputRoot s) (outputRoot s) σ) ∧
    (∃ σ, 1 = rootMatchCost (inputRoot s) (outputRoot s) σ) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [centered_factors _ _ (inputRoot_sq s hs)]
    simpa only [map_one, one_mul] using roots_of_factored_quad 1 (inputRoot s) (-inputRoot s) one_ne_zero
  · rw [operator_centered, centered_factors _ _ (outputRoot_sq s ht)]
    simpa only [map_one, one_mul] using roots_of_factored_quad 1 (outputRoot s) (-outputRoot s) one_ne_zero
  · simpa only [attaining s hs ht] using centeredMatch_exact (inputRoot s) (outputRoot s)

theorem degree_centered (w : ℂ) : (centeredPolynomial w).natDegree = 2 := by
  have hform : centeredPolynomial w = C (1:ℂ) * X^2 + C (0:ℂ) * X + C (-w) := by
    simp [centeredPolynomial, sub_eq_add_neg]
  rw [hform]
  exact natDegree_quadratic one_ne_zero

theorem no_isometric_relabelling {s t : ℝ} (hs : 0  ≤  s) (ht : 0  ≤  t) (hne : s ≠ t)
    (g : ℂ → ℂ) (hg : Isometry g) (σ : Equiv.Perm (Fin 2)) :
    ¬ ∀ i, g (rootPair (inputRoot s) i) = rootPair (inputRoot t) (σ i) := by
  intro h
  have he := hg.dist_eq (rootPair (inputRoot s) 0) (rootPair (inputRoot s) 1)
  rw [h 0, h 1] at he
  apply distinct_diameters hs ht hne
  rcases perm_two_cases σ with rfl | rfl
  · simpa [Complex.dist_eq, rootPair] using he.symm
  · have hz : dist (-inputRoot t) (inputRoot t) = dist (inputRoot t) (-inputRoot t) :=
      dist_comm _ _
    have hdist : dist (-inputRoot t) (inputRoot t) = dist (inputRoot s) (-inputRoot s) := by
      simpa [rootPair] using he
    rw [hz] at hdist
    simpa only [Complex.dist_eq] using hdist.symm

end

end CurgusMascioniQuadratic


/-!
# Extremizers for the Ćurgus–Mascioni root-matching distance

Let `T = a₀ + a₁ D + ⋯ + aₙ Dⁿ` with `a₀ ≠ 0`, acting on complex polynomials. B. Ćurgus and
V. Mascioni (*Perturbations of roots under linear transformations of polynomials*, Example 12.3)
ask whether the supremum of the bottleneck distances between the roots of `f` and of `T f`, over
`1  ≤  deg f  ≤  n`, is attained, and whether the extremizer is unique. This module proves the four
results of `results/curgus-mascioni-frechet/PROOF.md`.

* `attainment`: for `n  ≥  1` the supremum is attained.
* `loss_at_infinity`: for `n  ≥  2`, the supremum over the polynomials of degree exactly `n` whose
  root diameter is at least `R` tends, as `R → ∞`, to the maximum over `1  ≤  deg f  ≤  n - 1`.
* `quadratic_nonuniqueness`: for `T = I + D²/2` and `n = 2` the maximum is `1`, attained by every
  `X² - w` with `0  ≤  w  ≤  1`; these have root diameter `2√w`.
* `cubic_example`: for `T = I + (2/3)D + (2/9)D² - (4/27)D³` and `n = 3` the maximum is `2`, attained
  exactly by the polynomials `c (X - b - 1)² (X - b + 1)` with `c ≠ 0`.

The written proof uses subsequences and Rouché's theorem. Here limits are taken along an
ultrafilter, and `limit_eq` recovers the roots of a coefficientwise limit by dividing each linear
factor whose root tends to infinity by minus that root. The remaining roots split into clusters;
`exists_matching` glues matchings of the clusters, and `cluster_le` restricts a matching to one.
-/

namespace CurgusMascioniExtremizer

open Prove2MeCurgusMascioniFrechet

noncomputable section

open Polynomial Filter
open scoped BigOperators Topology

/-! ## The operator -/

theorem differential_C_mul {n : ℕ} (a : Fin (n + 1) → ℂ) (c : ℂ) (f : ℂ[X]) :
    differential a (C c * f) = C c * differential a f := by
  simp only [differential, Finset.mul_sum, iterate_derivative_C_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem iterate_derivative_translate (f : ℂ[X]) (c : ℂ) (k : ℕ) :
    derivative^[k] (f.comp (X + C c)) = (derivative^[k] f).comp (X + C c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp]
    simp

/-- The operator commutes with translations. -/
theorem differential_translate {n : ℕ} (a : Fin (n + 1) → ℂ) (c : ℂ) (f : ℂ[X]) :
    differential a (f.comp (X + C c)) = (differential a f).comp (X + C c) := by
  simp only [differential, iterate_derivative_translate]
  rw [← coe_compRingHom_apply, map_sum]
  simp only [coe_compRingHom_apply, mul_comp, C_comp]

theorem differential_coeff_natDegree {n : ℕ} (a : Fin (n + 1) → ℂ) (f : ℂ[X]) :
    (differential a f).coeff f.natDegree = a 0 * f.leadingCoeff := by
  rw [differential, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have hj' : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
    rw [coeff_C_mul, coeff_iterate_derivative, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  · simp

theorem differential_ne_zero {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {f : ℂ[X]}
    (hf : f ≠ 0) : differential a f ≠ 0 := by
  intro h
  have := differential_coeff_natDegree a f
  rw [h, coeff_zero] at this
  exact mul_ne_zero ha (leadingCoeff_ne_zero.mpr hf) this.symm

theorem differential_natDegree {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) (f : ℂ[X]) :
    (differential a f).natDegree = f.natDegree := by
  by_cases hf : f = 0
  · subst hf; simp [differential]
  apply le_antisymm
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans ?_)
    omega
  · apply le_natDegree_of_ne_zero
    rw [differential_coeff_natDegree]
    exact mul_ne_zero ha (leadingCoeff_ne_zero.mpr hf)

theorem differential_leadingCoeff {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) (f : ℂ[X]) :
    (differential a f).leadingCoeff = a 0 * f.leadingCoeff := by
  rw [leadingCoeff, differential_natDegree ha, differential_coeff_natDegree]

/-! ## Enumerated roots and matchings -/

/-- The multiset of values of a finite family. -/
abbrev values {I : Type*} [Fintype I] (x : I → ℂ) : Multiset ℂ := Finset.univ.val.map x

theorem values_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (y : J → ℂ) :
    values (y ∘ e) = values y := by
  rw [values, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem exists_values {I : Type*} [Fintype I] (B : Multiset ℂ) (h : B.card = Fintype.card I) :
    ∃ x : I → ℂ, values x = B := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep B
  have hl : Fintype.card I = l.length := h.symm
  refine ⟨l.get ∘ Fintype.equivFinOfCardEq hl, ?_⟩
  rw [values_equiv, values, Fin.univ_val_map, List.ofFn_get]
  rfl

theorem prod_values {I : Type*} [Fintype I] (x : I → ℂ) :
    ((values x).map fun z => X - C z).prod = ∏ i, (X - C (x i)) := by
  rw [Multiset.map_map]; rfl

theorem roots_of_prod {I : Type*} [Fintype I] {c : ℂ} (hc : c ≠ 0) (x : I → ℂ) :
    (C c * ∏ i, (X - C (x i))).roots = values x := by
  rw [roots_C_mul _ hc, ← prod_values, roots_multiset_prod_X_sub_C]

theorem eq_prod_of_roots {I : Type*} [Fintype I] {f : ℂ[X]} {x : I → ℂ}
    (hx : f.roots = values x) : f = C f.leadingCoeff * ∏ i, (X - C (x i)) := by
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, hx]
  rw [← prod_values]

/-- If `x` enumerates the roots of `f` and `y` those of `T f`, then
`T ∏ (X - xᵢ) = a₀ ∏ (X - yᵢ)`. -/
theorem differential_prod {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {I J : Type*} [Fintype I]
    [Fintype J] {f : ℂ[X]} (hf : f ≠ 0) {x : I → ℂ} {y : J → ℂ} (hx : f.roots = values x)
    (hy : (differential a f).roots = values y) :
    differential a (∏ i, (X - C (x i))) = C (a 0) * ∏ i, (X - C (y i)) := by
  have h1 := eq_prod_of_roots hy
  rw [differential_leadingCoeff ha] at h1
  conv_lhs at h1 => rw [eq_prod_of_roots hx, differential_C_mul]
  have hc : C f.leadingCoeff ≠ (0 : ℂ[X]) := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  apply mul_left_cancel₀ hc
  rw [h1, C_mul]; ring

theorem exists_pairs {α β : Type*} {r : α → β → Prop} {A : Multiset α} {B : Multiset β}
    (h : Multiset.Rel r A B) :
    ∃ P : Multiset (α × β), P.map Prod.fst = A ∧ P.map Prod.snd = B ∧ ∀ p ∈ P, r p.1 p.2 := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | @cons a b as bs hab _ ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    refine ⟨(a, b) ::ₘ P, by simp [h1], by simp [h2], ?_⟩
    intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact hab
    · exact h3 p hp

/-- Two enumerations are related by `Multiset.Rel r` exactly when a bijection of the index types
relates them. -/
theorem rel_values_iff {I J : Type*} [Fintype I] [Fintype J] (r : ℂ → ℂ → Prop) (x : I → ℂ)
    (y : J → ℂ) : Multiset.Rel r (values x) (values y) ↔ ∃ e : I ≃ J, ∀ i, r (x i) (y (e i)) := by
  constructor
  · intro h
    have hcard : Fintype.card I = Fintype.card J := by
      simpa using Multiset.card_eq_card_of_rel h
    obtain ⟨P, h1, h2, h3⟩ := exists_pairs (Multiset.rel_map.mp h)
    have hex : ∀ i : I, ∃ p ∈ P, p.1 = i := fun i => by
      have : i ∈ P.map Prod.fst := by rw [h1]; exact Finset.mem_univ i
      simpa only [Multiset.mem_map] using this
    choose p hp hpi using hex
    have hinj : Function.Injective fun i => (p i).2 := by
      intro i j hij
      have hn : (P.map Prod.snd).Nodup := by rw [h2]; exact Finset.univ.nodup
      have := Multiset.inj_on_of_nodup_map hn _ (hp i) _ (hp j) hij
      rw [← hpi i, ← hpi j, this]
    refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, hcard⟩), fun i => ?_⟩
    have := h3 _ (hp i)
    rwa [hpi i] at this
  · rintro ⟨e, he⟩
    rw [← values_equiv e y, Multiset.rel_map]
    exact Multiset.rel_refl_of_refl_on fun i _ => he i

theorem card_roots_eq (f : ℂ[X]) : f.roots.card = f.natDegree :=
  IsAlgClosed.card_roots_eq_natDegree

/-- For polynomials of the same positive degree, the bottleneck distance is the minimum, over the
bijections between any two enumerations of the roots, of the largest distance of matched roots. -/
theorem bottleneck_le_iff {f g : ℂ[X]} (hd : 0 < f.natDegree) (hg : g.natDegree = f.natDegree)
    {I J : Type*} [Fintype I] [Fintype J] {x : I → ℂ} {y : J → ℂ} (hx : f.roots = values x)
    (hy : g.roots = values y) (K : ℝ) :
    bottleneck f g  ≤  K ↔ ∃ e : I ≃ J, ∀ i, ‖x i - y (e i)‖  ≤  K := by
  have hI : Fintype.card I = f.natDegree := by
    rw [← card_roots_eq, hx]; simp
  have : Nonempty (Fin f.natDegree) := ⟨⟨0, hd⟩⟩
  set N : Set ℝ := {r : ℝ | ∃ u v : Fin f.natDegree → ℂ,
    (List.ofFn u : Multiset ℂ) = f.roots ∧ (List.ofFn v : Multiset ℂ) = g.roots ∧
    r = sSup (Set.range fun i => ‖u i - v i‖)} with hN
  have hfin (B : Multiset ℂ) :
      {u : Fin f.natDegree → ℂ | (List.ofFn u : Multiset ℂ) = B}.Finite := by
    classical
    refine (Set.Finite.pi' (t := fun _ => (B.toFinset : Set ℂ))
      fun _ => B.toFinset.finite_toSet).subset ?_
    intro u hu i
    rw [Finset.mem_coe, Multiset.mem_toFinset, ← hu]
    simp
  have hNfin : N.Finite := by
    refine (((hfin f.roots).prod (hfin g.roots)).image
      fun p => sSup (Set.range fun i => ‖p.1 i - p.2 i‖)).subset ?_
    rintro r ⟨u, v, hu, hv, rfl⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  have hbdd (u v : Fin f.natDegree → ℂ) : BddAbove (Set.range fun i => ‖u i - v i‖) :=
    (Set.finite_range _).bddAbove
  constructor
  · intro h
    have hne : N.Nonempty := by
      obtain ⟨u, hu⟩ := exists_values (I := Fin f.natDegree) f.roots (by simp [card_roots_eq])
      obtain ⟨v, hv⟩ := exists_values (I := Fin f.natDegree) g.roots
        (by simp [card_roots_eq, hg])
      exact ⟨_, u, v, by rw [← hu, values, Fin.univ_val_map], by
        rw [← hv, values, Fin.univ_val_map], rfl⟩
    obtain ⟨u, v, hu, hv, hr⟩ := hne.csInf_mem hNfin
    rw [← Fin.univ_val_map] at hu hv
    rw [← rel_values_iff (fun a b => ‖a - b‖  ≤  K), ← hx, ← hy, ← hu, ← hv]
    refine (rel_values_iff _ u v).mpr ⟨Equiv.refl _, fun i => ?_⟩
    refine (le_csSup (hbdd u v) ⟨i, rfl⟩).trans ?_
    rw [← hr]; exact h
  · rintro ⟨e, he⟩
    let φ : Fin f.natDegree ≃ I := (Fintype.equivFinOfCardEq hI).symm
    refine (csInf_le hNfin.bddBelow ⟨x ∘ φ, y ∘ (φ.trans e), ?_, ?_, rfl⟩).trans ?_
    · rw [← Fin.univ_val_map, hx]; exact values_equiv φ x
    · rw [← Fin.univ_val_map, hy]; exact values_equiv (φ.trans e) y
    · apply ciSup_le
      intro i
      exact he (φ i)

theorem bottleneck_lt_iff {f g : ℂ[X]} (hd : 0 < f.natDegree) (hg : g.natDegree = f.natDegree)
    {I J : Type*} [Fintype I] [Fintype J] {x : I → ℂ} {y : J → ℂ} (hx : f.roots = values x)
    (hy : g.roots = values y) (K : ℝ) :
    bottleneck f g < K ↔ ∃ e : I ≃ J, ∀ i, ‖x i - y (e i)‖ < K := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := (bottleneck_le_iff hd hg hx hy _).mp le_rfl
    exact ⟨e, fun i => (he i).trans_lt h⟩
  · rintro ⟨e, he⟩
    have hI : Fintype.card I = f.natDegree := by rw [← card_roots_eq, hx]; simp
    have : Nonempty I := Fintype.card_pos_iff.mp (hI ▸ hd)
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x i - y (e i)‖
    exact ((bottleneck_le_iff hd hg hx hy _).mpr ⟨e, hi⟩).trans_lt (he i)

/-! ## Limits along an ultrafilter

The coefficientwise limits below follow `CurgusMascioniLocalPolynomial` on the research branch of
this repository (`CoeffTendsto`, `coeffTendsto_mul`, `coeffTendsto_prod`, `coeffTendsto_X_add_C`,
`coeffTendsto_far_factor`, `coeffTendsto_derivative` and its iterate), restated for an arbitrary
filter. -/

section Limits

variable {ι : Type*}

/-- Coefficientwise convergence of polynomials along a filter. -/
def CoeffTendsto (l : Filter ι) (p : ι → ℂ[X]) (q : ℂ[X]) : Prop :=
  ∀ k : ℕ, Tendsto (fun t => (p t).coeff k) l (𝓝 (q.coeff k))

theorem CoeffTendsto.mul {l : Filter ι} {p q : ι → ℂ[X]} {p₀ q₀ : ℂ[X]}
    (hp : CoeffTendsto l p p₀) (hq : CoeffTendsto l q q₀) :
    CoeffTendsto l (fun t => p t * q t) (p₀ * q₀) := by
  intro k
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun i _ => (hp i.1).mul (hq i.2)

theorem CoeffTendsto.const (l : Filter ι) (p : ℂ[X]) : CoeffTendsto l (fun _ => p) p :=
  fun _ => tendsto_const_nhds

theorem CoeffTendsto.C {l : Filter ι} {c : ι → ℂ} {b : ℂ} (h : Tendsto c l (𝓝 b)) :
    CoeffTendsto l (fun t => C (c t)) (C b) := by
  intro k
  by_cases hk : k = 0
  · subst hk; simpa using h
  · simpa [coeff_C, hk] using tendsto_const_nhds

theorem CoeffTendsto.sub {l : Filter ι} {p q : ι → ℂ[X]} {p₀ q₀ : ℂ[X]}
    (hp : CoeffTendsto l p p₀) (hq : CoeffTendsto l q q₀) :
    CoeffTendsto l (fun t => p t - q t) (p₀ - q₀) := by
  intro k
  simp only [coeff_sub]
  exact (hp k).sub (hq k)

theorem CoeffTendsto.prod {l : Filter ι} {I : Type*} (s : Finset I) {p : I → ι → ℂ[X]}
    {p₀ : I → ℂ[X]} (h : ∀ i ∈ s, CoeffTendsto l (p i) (p₀ i)) :
    CoeffTendsto l (fun t => ∏ i ∈ s, p i t) (∏ i ∈ s, p₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffTendsto.const l 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem CoeffTendsto.differential {l : Filter ι} {p : ι → ℂ[X]} {q : ℂ[X]}
    (h : CoeffTendsto l p q) {n : ℕ} (a : Fin (n + 1) → ℂ) :
    CoeffTendsto l (fun t => differential a (p t)) (differential a q) := by
  intro k
  simp only [Prove2MeCurgusMascioniFrechet.differential, finsetSum_coeff, coeff_C_mul,
    coeff_iterate_derivative]
  exact tendsto_finsetSum _ fun j _ => ((h _).const_smul _).const_mul _

theorem CoeffTendsto.unique {l : Filter ι} [l.NeBot] {p : ι → ℂ[X]} {q q' : ℂ[X]}
    (h : CoeffTendsto l p q) (h' : CoeffTendsto l p q') : q = q' :=
  Polynomial.ext fun k => tendsto_nhds_unique (h k) (h' k)

theorem CoeffTendsto.congr' {l : Filter ι} {p p' : ι → ℂ[X]} {q : ℂ[X]}
    (h : CoeffTendsto l p q) (hp : p =ᶠ[l] p') : CoeffTendsto l p' q :=
  fun k => (h k).congr' (hp.mono fun t ht => by simp only [ht])

variable (U : Ultrafilter ι)

/-- A function that is bounded along an ultrafilter converges. -/
theorem exists_tendsto_of_bounded {x : ι → ℂ} {R : ℝ} (h : ∀ᶠ t in U, ‖x t‖  ≤  R) :
    ∃ w, Tendsto x U (𝓝 w) := by
  obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds (U.map x)
    (by
      rw [le_principal_iff]
      change ∀ᶠ t in U, x t ∈ Metric.closedBall 0 R
      simpa using h)
  exact ⟨w, hw⟩

/-- A function that does not converge along an ultrafilter tends to infinity. -/
theorem tendsto_cobounded {x : ι → ℂ} (h : ¬ ∃ w, Tendsto x U (𝓝 w)) :
    Tendsto x U (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
  intro R
  by_contra hR
  rw [← Ultrafilter.eventually_not] at hR
  exact h (exists_tendsto_of_bounded U (hR.mono fun t ht => (not_le.mp ht).le))

theorem eventually_bounded {x : ι → ℂ} (h : ∃ w, Tendsto x U (𝓝 w)) :
    ∃ R, ∀ᶠ t in U, ‖x t‖  ≤  R := by
  obtain ⟨w, hw⟩ := h
  exact ⟨‖w‖ + 1, (hw.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩

variable {I J : Type*} [Fintype I] [Fintype J]

open scoped Classical in
/-- The indices whose member of the family converges along `U`. -/
def near (x : I → ι → ℂ) : Finset I :=
  Finset.univ.filter fun i => ∃ w, Tendsto (x i) U (𝓝 w)

/-- The limit along `U` of a member of the family (meaningful for indices in `near U x`). -/
def lim (x : I → ι → ℂ) (i : I) : ℂ := limUnder (U : Filter ι) (x i)

/-- The monic polynomial whose roots are the limits of the convergent members. -/
def limitPoly (x : I → ι → ℂ) : ℂ[X] := ∏ i : near U x, (X - C (lim U x i))

variable {U}

theorem mem_near {x : I → ι → ℂ} {i : I} : i ∈ near U x ↔ ∃ w, Tendsto (x i) U (𝓝 w) := by
  simp [near]

theorem tendsto_lim {x : I → ι → ℂ} {i : I} (h : i ∈ near U x) :
    Tendsto (x i) U (𝓝 (lim U x i)) :=
  tendsto_nhds_limUnder (mem_near.mp h)

theorem limitPoly_eq (x : I → ι → ℂ) :
    limitPoly U x = ∏ i ∈ near U x, (X - C (lim U x i)) :=
  Finset.prod_coe_sort (near U x) fun i => X - C (lim U x i)

theorem limitPoly_monic (x : I → ι → ℂ) : (limitPoly U x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem limitPoly_natDegree (x : I → ι → ℂ) : (limitPoly U x).natDegree = (near U x).card := by
  rw [limitPoly_eq, natDegree_finsetProd_X_sub_C_eq_card]

/-- After scaling, a product of linear factors converges to the product over the convergent
roots: each factor whose root tends to infinity is divided by minus that root. The scaling is the
one of `normalize_product` in `CurgusMascioniLocalPolynomial` on the research branch. -/
theorem exists_scaling (x : I → ι → ℂ) : ∃ d : ι → ℂ, (∀ᶠ t in U, d t ≠ 0) ∧
    CoeffTendsto U (fun t => C (d t) * ∏ i, (X - C (x i t))) (limitPoly U x) := by
  classical
  have hfar (i : I) (hi : i ∈ (near U x)ᶜ) : Tendsto (x i) U (Bornology.cobounded ℂ) :=
    tendsto_cobounded U fun h => Finset.mem_compl.mp hi (mem_near.mpr h)
  have hne : ∀ᶠ t in U, ∀ i ∈ (near U x)ᶜ, x i t ≠ 0 :=
    (Finset.eventually_all _).mpr fun i hi => (hfar i hi).eventually_ne_cobounded 0
  refine ⟨fun t => ∏ i ∈ (near U x)ᶜ, (-(x i t)⁻¹), ?_, ?_⟩
  · filter_upwards [hne] with t ht
    exact Finset.prod_ne_zero_iff.mpr fun i hi => neg_ne_zero.mpr (inv_ne_zero (ht i hi))
  · have h1 : CoeffTendsto U (fun t => ∏ i ∈ near U x, (X - C (x i t))) (limitPoly U x) := by
      rw [limitPoly_eq]
      exact CoeffTendsto.prod _ fun i hi =>
        (CoeffTendsto.const _ _).sub (CoeffTendsto.C (tendsto_lim hi))
    have h2 : CoeffTendsto U (fun t => ∏ i ∈ (near U x)ᶜ, (1 - C ((x i t)⁻¹) * X)) 1 := by
      have := CoeffTendsto.prod (l := U) (near U x)ᶜ (p := fun i t => 1 - C ((x i t)⁻¹) * X)
        (p₀ := fun _ => 1) fun i hi => by
          have := (CoeffTendsto.const (U : Filter ι) 1).sub
            ((CoeffTendsto.C (tendsto_inv₀_cobounded.comp (hfar i hi))).mul
              (CoeffTendsto.const _ X))
          simpa using this
      simpa using this
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [hne] with t ht
    rw [← Finset.prod_mul_prod_compl (near U x), mul_left_comm, map_prod,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have : C ((x i t)⁻¹) * C (x i t) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ (ht i hi), C_1]
    rw [C_neg]
    linear_combination -this

/-- **Root lemma.** If multiples of `∏ (X - xᵢ)` converge coefficientwise to `G ≠ 0`, then `G` is a
nonzero multiple of the product over the convergent roots. -/
theorem limit_eq {x : I → ι → ℂ} {k : ι → ℂ} {G : ℂ[X]} (hG : G ≠ 0)
    (h : CoeffTendsto U (fun t => C (k t) * ∏ i, (X - C (x i t))) G) :
    ∃ c : ℂ, c ≠ 0 ∧ G = C c * limitPoly U x := by
  obtain ⟨d, hd, hlim⟩ := exists_scaling (U := U) x
  set H := limitPoly U x
  have hH : H.coeff H.natDegree = 1 := limitPoly_monic x
  have hk : Tendsto (fun t => k t / d t) U (𝓝 (G.coeff H.natDegree)) := by
    have := (h H.natDegree).div (hlim H.natDegree) (by rw [hH]; exact one_ne_zero)
    rw [hH, div_one] at this
    have hnz : ∀ᶠ t in U, (C (d t) * ∏ i, (X - C (x i t))).coeff H.natDegree ≠ 0 :=
      (hlim H.natDegree).eventually_ne (by rw [hH]; exact one_ne_zero)
    refine this.congr' ?_
    filter_upwards [hd, hnz] with t ht hn
    simp only [coeff_C_mul, Pi.div_apply] at hn ⊢
    exact mul_div_mul_right _ _ (right_ne_zero_of_mul hn)
  have hG' : G = C (G.coeff H.natDegree) * H := by
    refine h.unique (((CoeffTendsto.C hk).mul hlim).congr' ?_)
    filter_upwards [hd] with t ht
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ ht]
  refine ⟨_, fun h0 => hG ?_, hG'⟩
  rw [hG', h0, C_0, zero_mul]

/-- Adapted from `recenter_product` in `CurgusMascioniLocalPolynomial` on the research branch. -/
theorem prod_translate (x : I → ℂ) (c : ℂ) :
    (∏ i, (X - C (x i))).comp (X + C c) = ∏ i, (X - C (x i - c)) := by
  rw [prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, C_sub]
  ring

/-- **Cluster lemma.** Let `u` enumerate the roots of polynomials and `v` those of their images,
both recentred at `c`. The operator maps the limit polynomial of the convergent input roots to a
polynomial whose roots are the limits of the convergent output roots, with multiplicity, and there
are as many of the latter as of the former. -/
theorem differential_limitPoly {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {u : I → ι → ℂ}
    {v : J → ι → ℂ} (h : ∀ᶠ t in U, differential a (∏ i, (X - C (u i t))) =
      C (a 0) * ∏ j, (X - C (v j t))) (c : ι → ℂ) :
    (differential a (limitPoly U fun i t => u i t - c t)).roots =
        values (fun j : near U (fun j t => v j t - c t) => lim U (fun j t => v j t - c t) j) ∧
      (near U fun i t => u i t - c t).card = (near U fun j t => v j t - c t).card := by
  obtain ⟨d, -, hd⟩ := exists_scaling (U := U) fun i t => u i t - c t
  have hG : differential a (limitPoly U fun i t => u i t - c t) ≠ 0 :=
    differential_ne_zero ha (limitPoly_monic _).ne_zero
  have hlim : CoeffTendsto U (fun t => C (d t * a 0) * ∏ j, (X - C (v j t - c t)))
      (differential a (limitPoly U fun i t => u i t - c t)) := by
    refine (hd.differential a).congr' ?_
    filter_upwards [h] with t ht
    rw [differential_C_mul, ← prod_translate, differential_translate, ht, mul_comp, C_comp,
      prod_translate, C_mul, mul_assoc]
  obtain ⟨e, he, heq⟩ := limit_eq hG hlim
  constructor
  · rw [heq]; exact roots_of_prod he _
  · rw [← limitPoly_natDegree, ← limitPoly_natDegree, ← differential_natDegree ha, heq,
      natDegree_C_mul he]

theorem limitPoly_roots (x : I → ι → ℂ) :
    (limitPoly U x).roots = values fun i : near U x => lim U x i := by
  have := roots_of_prod one_ne_zero fun i : near U x => lim U x i
  rwa [C_1, one_mul] at this

/-- The bottleneck distance for a limit polynomial, as a minimum over bijections between the
convergent input and output roots. -/
theorem limitPoly_bottleneck_le_iff {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {u : I → ι → ℂ}
    {v : J → ι → ℂ} (h : ∀ᶠ t in U, differential a (∏ i, (X - C (u i t))) =
      C (a 0) * ∏ j, (X - C (v j t))) (c : ι → ℂ) (hne : (near U fun i t => u i t - c t).Nonempty)
    (K : ℝ) :
    bottleneck (limitPoly U fun i t => u i t - c t)
        (differential a (limitPoly U fun i t => u i t - c t))  ≤  K ↔
      ∃ e : near U (fun i t => u i t - c t) ≃ near U (fun j t => v j t - c t),
        ∀ i : near U (fun i t => u i t - c t),
          ‖lim U (fun i t => u i t - c t) i - lim U (fun j t => v j t - c t) (e i)‖  ≤  K :=
  bottleneck_le_iff (by rw [limitPoly_natDegree]; exact hne.card_pos)
    (differential_natDegree ha _) (limitPoly_roots _) (differential_limitPoly ha h c).1 K

/-- **Gluing.** If the limit polynomial of every cluster has bottleneck distance at most `K` from
its image, then one fixed permutation matches all roots, for each `ε > 0`, with cost at most `K + ε`
along `U`. -/
theorem exists_matching {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {u v : I → ι → ℂ}
    (h : ∀ᶠ t in U, differential a (∏ i, (X - C (u i t))) = C (a 0) * ∏ j, (X - C (v j t)))
    {K : ℝ} (hK : ∀ r, bottleneck (limitPoly U fun i t => u i t - u r t)
        (differential a (limitPoly U fun i t => u i t - u r t))  ≤  K) :
    ∃ s : Equiv.Perm I, ∀ ε > 0, ∀ᶠ t in U, ∀ i, ‖u i t - v (s i) t‖  ≤  K + ε := by
  have hself (i : I) : i ∈ near U fun j t => u j t - u i t :=
    mem_near.mpr ⟨0, by simp⟩
  let R : Setoid I :=
    { r := fun i j => ∃ w, Tendsto (fun t => u i t - u j t) U (𝓝 w)
      iseqv :=
        { refl := fun i => mem_near.mp (hself i)
          symm := fun {i j} ⟨w, hw⟩ => ⟨-w, by simpa using hw.neg⟩
          trans := fun {i j k} ⟨w, hw⟩ ⟨z, hz⟩ => ⟨w + z, by simpa using hw.add hz⟩ } }
  let rep : I → I := fun i => (Quotient.mk R i).out
  have hrep (i : I) : i ∈ near U fun j t => u j t - u (rep i) t :=
    mem_near.mpr (R.symm (Quotient.mk_out (s := R) i))
  have hrep' (i j : I) (hij : R.r (rep i) (rep j)) : rep i = rep j := by
    have : R.r i j :=
      R.trans (R.symm (Quotient.mk_out (s := R) i)) (R.trans hij (Quotient.mk_out (s := R) j))
    exact congrArg Quotient.out (Quotient.sound this)
  choose e he using fun r =>
    (limitPoly_bottleneck_le_iff ha h (u r) ⟨r, hself r⟩ K).mp (hK r)
  let s : I → I := fun i => (e (rep i) ⟨i, hrep i⟩).1
  have hs (i : I) : s i ∈ near U fun j t => v j t - u (rep i) t := (e (rep i) ⟨i, hrep i⟩).2
  have hinj : Function.Injective s := by
    intro i j hij
    have hr : rep i = rep j := by
      apply hrep'
      obtain ⟨w, hw⟩ := mem_near.mp (hs i)
      obtain ⟨z, hz⟩ := mem_near.mp (hs j)
      rw [← hij] at hz
      exact ⟨z - w, by simpa using hz.sub hw⟩
    have key : ∀ (r r' : I), r = r' → ∀ (hi : i ∈ near U fun k t => u k t - u r t)
        (hj : j ∈ near U fun k t => u k t - u r' t),
        (e r ⟨i, hi⟩).1 = (e r' ⟨j, hj⟩).1 → i = j := by
      rintro r _ rfl hi hj hh
      exact congrArg Subtype.val ((e r).injective (Subtype.ext hh))
    exact key _ _ hr (hrep i) (hrep j) hij
  refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hinj), fun ε hε => ?_⟩
  rw [eventually_all]
  intro i
  have h1 : Tendsto (fun t => u i t - v (s i) t) U
      (𝓝 (lim U (fun j t => u j t - u (rep i) t) i -
        lim U (fun j t => v j t - u (rep i) t) (s i))) := by
    simpa using (tendsto_lim (hrep i)).sub (tendsto_lim (hs i))
  refine h1.norm.eventually (Iic_mem_nhds ?_)
  exact (he (rep i) ⟨i, hrep i⟩).trans_lt (lt_add_of_pos_right _ hε)

/-- If a fixed permutation matches the roots with cost at most `K` along `U`, then the limit
polynomial of the roots that converge relative to `c`, if there are any, has bottleneck distance at
most `K` from its image. -/
theorem cluster_le {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {u v : I → ι → ℂ}
    (h : ∀ᶠ t in U, differential a (∏ i, (X - C (u i t))) = C (a 0) * ∏ j, (X - C (v j t)))
    {K : ℝ} (s : Equiv.Perm I) (hs : ∀ᶠ t in U, ∀ i, ‖u i t - v (s i) t‖  ≤  K) (c : ι → ℂ)
    (hne : (near U fun i t => u i t - c t).Nonempty) :
    bottleneck (limitPoly U fun i t => u i t - c t)
        (differential a (limitPoly U fun i t => u i t - c t))  ≤  K := by
  rw [limitPoly_bottleneck_le_iff ha h c hne]
  have hmem (i : I) (hi : i ∈ near U fun i t => u i t - c t) :
      s i ∈ near U fun j t => v j t - c t := by
    obtain ⟨w, hw⟩ := exists_tendsto_of_bounded U (hs.mono fun t ht => ht i)
    exact mem_near.mpr ⟨_, by simpa using (tendsto_lim hi).sub hw⟩
  let e : near U (fun i t => u i t - c t) → near U (fun j t => v j t - c t) :=
    fun i => ⟨s i, hmem i i.2⟩
  have he : Function.Bijective e := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j hij => Subtype.ext (s.injective (congrArg Subtype.val hij)), by
      simpa using (differential_limitPoly ha h c).2⟩
  refine ⟨Equiv.ofBijective e he, fun i => ?_⟩
  have h1 : Tendsto (fun t => u i t - v (s i) t) U
      (𝓝 (lim U (fun i t => u i t - c t) i - lim U (fun j t => v j t - c t) (s i))) := by
    simpa using (tendsto_lim i.2).sub (tendsto_lim (hmem i i.2))
  exact le_of_tendsto h1.norm (hs.mono fun t ht => ht i)

end Limits

/-! ## Attainment -/

/-- Along an ultrafilter, the bottleneck distances of polynomials of degree between `1` and `N` are
at most that of one limit polynomial `g` of such a degree, up to any `ε`. If `g` has degree `N`,
then the root diameters are bounded along the ultrafilter. -/
theorem exists_dominating {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {N : ℕ} {ι : Type*}
    (U : Ultrafilter ι) (f : ι → ℂ[X])
    (hf : ∀ᶠ t in U, 0 < (f t).natDegree ∧ (f t).natDegree  ≤  N) :
    ∃ g : ℂ[X], 0 < g.natDegree ∧ g.natDegree  ≤  N ∧
      (∀ ε > 0, ∀ᶠ t in U, bottleneck (f t) (differential a (f t))  ≤ 
        bottleneck g (differential a g) + ε) ∧
      (g.natDegree = N → ∃ R, ∀ᶠ t in U, diameter (f t)  ≤  R) := by
  obtain ⟨m, ⟨hm0, hmN⟩, hm⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
    (P := fun m t => (f t).natDegree = m) (Set.finite_Icc 1 N)).mp
      (hf.mono fun t ht => ⟨_, ⟨ht.1, ht.2⟩, rfl⟩)
  have h1 : ∀ t, ∃ x : Fin m → ℂ, (f t).natDegree = m → (f t).roots = values x := fun t => by
    by_cases h : (f t).natDegree = m
    · obtain ⟨x, hx⟩ := exists_values (I := Fin m) (f t).roots (by simp [card_roots_eq, h])
      exact ⟨x, fun _ => hx.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  have h2 : ∀ t, ∃ x : Fin m → ℂ, (f t).natDegree = m →
      (differential a (f t)).roots = values x := fun t => by
    by_cases h : (f t).natDegree = m
    · obtain ⟨x, hx⟩ := exists_values (I := Fin m) (differential a (f t)).roots
        (by simp [card_roots_eq, differential_natDegree ha, h])
      exact ⟨x, fun _ => hx.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose u hu using h1
  choose v hv using h2
  have hprod : ∀ᶠ t in U, differential a (∏ i, (X - C (u t i))) =
      C (a 0) * ∏ j, (X - C (v t j)) := hm.mono fun t ht =>
    differential_prod ha (ne_zero_of_natDegree_gt (n := 0) (by omega)) (hu t ht) (hv t ht)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let g : Fin m → ℂ[X] := fun r => limitPoly U fun i t => u t i - u t r
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => bottleneck (g r) (differential a (g r))
  have hdeg : (g r).natDegree = (near U fun i t => u t i - u t r).card := limitPoly_natDegree _
  have hcard : (near U fun i t => u t i - u t r).card  ≤  m := by
    simpa using Finset.card_le_univ (near U fun i t => u t i - u t r)
  refine ⟨g r, ?_, by omega, ?_, ?_⟩
  · rw [hdeg]
    exact Finset.card_pos.mpr ⟨r, mem_near.mpr ⟨0, by simp⟩⟩
  · intro ε hε
    obtain ⟨s, hs⟩ := exists_matching (U := U) ha (u := fun i t => u t i) (v := fun i t => v t i)
      hprod hr
    filter_upwards [hs ε hε, hm] with t ht htm
    exact (bottleneck_le_iff (by omega) (differential_natDegree ha _) (hu t htm) (hv t htm) _).mpr
      ⟨s, ht⟩
  · intro hN
    have huniv : near U (fun i t => u t i - u t r) = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).mp (by simp; omega)
    have hb : ∀ i, ∃ R, ∀ᶠ t in U, ‖u t i - u t r‖  ≤  R := fun i =>
      eventually_bounded U (mem_near.mp (huniv ▸ Finset.mem_univ i :
        i ∈ near U fun i t => u t i - u t r))
    choose R hR using hb
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max R
    refine ⟨R i₀ + R i₀, ?_⟩
    filter_upwards [eventually_all.mpr hR, hm] with t ht htm
    have hall (i : Fin m) : ‖u t i - u t r‖  ≤  R i₀ := (ht i).trans (hi₀ i)
    have h0 : 0  ≤  R i₀ := (norm_nonneg _).trans (hall r)
    refine Real.sSup_le ?_ (by linarith)
    rintro d ⟨x, hx, y, hy, rfl⟩
    rw [hu t htm] at hx hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hy
    calc ‖u t i - u t j‖ = ‖(u t i - u t r) - (u t j - u t r)‖ := by congr 1; ring
      _  ≤  _ := (norm_sub_le _ _).trans (add_le_add (hall i) (hall j))

/-- Some polynomial of degree between `1` and `N` has the largest bottleneck distance. -/
theorem exists_maximal {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {N : ℕ} (hN : 1  ≤  N) :
    ∃ g : ℂ[X], 0 < g.natDegree ∧ g.natDegree  ≤  N ∧
      ∀ f : ℂ[X], 0 < f.natDegree → f.natDegree  ≤  N →
        bottleneck f (differential a f)  ≤  bottleneck g (differential a g) := by
  let ι := {f : ℂ[X] // 0 < f.natDegree ∧ f.natDegree  ≤  N}
  let φ : ι → ℝ := fun f => bottleneck f.1 (differential a f.1)
  let _ : Nonempty ι := ⟨⟨X, by simp, by simpa using hN⟩⟩
  let _ : Preorder ι := Preorder.lift φ
  have : IsDirectedOrder ι := ⟨fun f g => (le_total (φ f) (φ g)).elim
    (fun h => ⟨g, h, le_refl (φ g)⟩) fun h => ⟨f, le_refl (φ f), h⟩⟩
  let U : Ultrafilter ι := Ultrafilter.of atTop
  obtain ⟨g, hg0, hgN, hg, -⟩ := exists_dominating ha U Subtype.val
    (Eventually.of_forall fun f : ι => f.2)
  refine ⟨g, hg0, hgN, fun f hf0 hfN => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have h1 : ∀ᶠ t in U, φ ⟨f, hf0, hfN⟩  ≤  φ t :=
    Ultrafilter.of_le atTop (eventually_ge_atTop (⟨f, hf0, hfN⟩ : ι))
  obtain ⟨t, ht1, ht2⟩ := (h1.and (hg ε hε)).exists
  exact ht1.trans ht2

theorem maxShift_isGreatest {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {N : ℕ} (hN : 1  ≤  N) :
    IsGreatest {r : ℝ | ∃ f : ℂ[X],
      0 < f.natDegree ∧ f.natDegree  ≤  N ∧ r = bottleneck f (differential a f)}
      (maxShift (differential a) N) := by
  obtain ⟨g, h0, h1, h2⟩ := exists_maximal ha hN
  have : IsGreatest {r : ℝ | ∃ f : ℂ[X],
      0 < f.natDegree ∧ f.natDegree  ≤  N ∧ r = bottleneck f (differential a f)}
      (bottleneck g (differential a g)) :=
    ⟨⟨g, h0, h1, rfl⟩, by rintro r ⟨f, hf0, hf1, rfl⟩; exact h2 f hf0 hf1⟩
  rw [maxShift, this.csSup_eq]
  exact this

/-- **Attainment.** For every operator `T = a₀ + a₁ D + ⋯ + aₙ Dⁿ` with `a₀ ≠ 0`, the supremum of
the bottleneck distances between the roots of `f` and those of `T f`, over all `f` with
`1  ≤  deg f  ≤  n`, is attained. -/
theorem attainment (n : ℕ) (_hn : 1  ≤  n) (a : Fin (n + 1) → ℂ) (_ha : a 0 ≠ 0) :
    ∃ f : ℂ[X], 0 < f.natDegree ∧ f.natDegree  ≤  n ∧
      bottleneck f (differential a f) = maxShift (differential a) n := by
  obtain ⟨f, h0, h1, h2⟩ := (maxShift_isGreatest _ha _hn).1
  exact ⟨f, h0, h1, h2.symm⟩

/-! ## The limit at infinity -/

theorem norm_sub_le_diameter {f : ℂ[X]} {x y : ℂ} (hx : x ∈ f.roots) (hy : y ∈ f.roots) :
    ‖x - y‖  ≤  diameter f := by
  classical
  refine le_csSup (Set.Finite.bddAbove ?_) ⟨x, hx, y, hy, rfl⟩
  refine ((f.roots.toFinset.finite_toSet.prod f.roots.toFinset.finite_toSet).image
    fun p => ‖p.1 - p.2‖).subset ?_
  rintro d ⟨u, hu, v, hv, rfl⟩
  exact ⟨(u, v), ⟨Multiset.mem_toFinset.mpr hu, Multiset.mem_toFinset.mpr hv⟩, rfl⟩

/-- Appending to `g` a root of multiplicity `N - deg g` far away gives polynomials of degree `N`
with arbitrarily large root diameter whose bottleneck distance is at least that of `g`, up to any
`ε`. -/
theorem exists_far {n : ℕ} {a : Fin (n + 1) → ℂ} (ha : a 0 ≠ 0) {N : ℕ} {g : ℂ[X]}
    (hg0 : 0 < g.natDegree) (hgN : g.natDegree < N) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ[X], f.natDegree = N ∧ R  ≤  diameter f ∧
      bottleneck g (differential a g) - ε  ≤  bottleneck f (differential a f) := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hg : g ≠ 0 := ne_zero_of_natDegree_gt hg0
  let f : ℕ → ℂ[X] := fun l => g * (X - C (l : ℂ)) ^ (N - g.natDegree)
  have hpow (l : ℕ) : (X - C (l : ℂ)) ^ (N - g.natDegree) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hf (l : ℕ) : f l ≠ 0 := mul_ne_zero hg (hpow l)
  have hdeg (l : ℕ) : (f l).natDegree = N := by
    rw [natDegree_mul hg (hpow l), natDegree_pow, natDegree_X_sub_C]; omega
  let I := Fin g.natDegree ⊕ Fin (N - g.natDegree)
  obtain ⟨x, hx⟩ := exists_values (I := Fin g.natDegree) g.roots (by simp [card_roots_eq])
  let u : I → ℕ → ℂ := Sum.elim (fun i _ => x i) fun _ l => (l : ℂ)
  have hroots (l : ℕ) : (f l).roots = values fun i => u i l := by
    have h1 : f l = C g.leadingCoeff * ∏ i, (X - C (u i l)) := by
      have h2 : ∏ i, (X - C (u i l)) =
          (∏ i, (X - C (x i))) * (X - C (l : ℂ)) ^ (N - g.natDegree) := by
        simp [u, I, Fintype.prod_sum_type]
      rw [h2, ← mul_assoc, ← eq_prod_of_roots hx.symm]
    rw [h1, roots_of_prod (leadingCoeff_ne_zero.mpr hg)]
  have hv : ∀ l, ∃ y : I → ℂ, (differential a (f l)).roots = values y := fun l => by
    obtain ⟨y, hy⟩ := exists_values (I := I) (differential a (f l)).roots (by
      simp [card_roots_eq, differential_natDegree ha, hdeg, I]; omega)
    exact ⟨y, hy.symm⟩
  choose v hv using hv
  have hprod : ∀ᶠ l in U, differential a (∏ i, (X - C (u i l))) =
      C (a 0) * ∏ j, (X - C (v l j)) :=
    Eventually.of_forall fun l => differential_prod ha (hf l) (hroots l) (hv l)
  have hdiam : ∀ᶠ l in U, R  ≤  diameter (f l) := by
    refine Ultrafilter.of_le atTop ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (R + ‖x ⟨0, hg0⟩‖)] with l hl
    have h1 : u (Sum.inr ⟨0, by omega⟩) l ∈ (f l).roots := by
      rw [hroots]; exact Multiset.mem_map_of_mem (fun i => u i l) (Finset.mem_univ_val _)
    have h2 : u (Sum.inl ⟨0, hg0⟩) l ∈ (f l).roots := by
      rw [hroots]; exact Multiset.mem_map_of_mem (fun i => u i l) (Finset.mem_univ_val _)
    refine le_trans ?_ (norm_sub_le_diameter h1 h2)
    have h3 := norm_sub_norm_le (l : ℂ) (x ⟨0, hg0⟩)
    rw [Complex.norm_natCast] at h3
    exact (by linarith : R  ≤  _).trans h3
  have hinl (i : Fin g.natDegree) : Tendsto (fun l => u (Sum.inl i) l - 0) U (𝓝 (x i)) := by
    simp [u]
  have hinr (i : Fin (N - g.natDegree)) :
      Sum.inr i ∉ near U fun i l => u i l - (fun _ => (0 : ℂ)) l := by
    intro h
    obtain ⟨B, hB⟩ := eventually_bounded U (mem_near.mp h)
    have h1 : ∀ᶠ l : ℕ in U, B < l :=
      Ultrafilter.of_le atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop B)
    obtain ⟨l, hl1, hl2⟩ := (hB.and h1).exists
    simp only [u, Sum.elim_inr, sub_zero, Complex.norm_natCast] at hl1
    linarith
  have hlim : limitPoly U (fun i l => u i l - (fun _ => (0 : ℂ)) l) = ∏ i, (X - C (x i)) := by
    have hnear : near U (fun i l => u i l - (fun _ => (0 : ℂ)) l) =
        Finset.univ.map Function.Embedding.inl := by
      ext i
      rcases i with i | i
      · exact iff_of_true (mem_near.mpr ⟨x i, hinl i⟩)
          (Finset.mem_map_of_mem _ (Finset.mem_univ i))
      · refine iff_of_false (hinr i) fun h => ?_
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp h
        exact Sum.inl_ne_inr h
    rw [limitPoly_eq, hnear, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : lim U (fun i l => u i l - (fun _ => (0 : ℂ)) l) (Sum.inl i) = x i :=
      (hinl i).limUnder_eq
    rw [Function.Embedding.inl_apply, this]
  suffices h : ∀ᶠ l in U,
      bottleneck g (differential a g) - ε  ≤  bottleneck (f l) (differential a (f l)) by
    obtain ⟨l, h1, h2⟩ := (hdiam.and h).exists
    exact ⟨f l, hdeg l, h1, h2⟩
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hperm : ∀ᶠ l in U, ∃ s : Equiv.Perm I, ∀ i,
      ‖u i l - v l (s i)‖  ≤  bottleneck g (differential a g) - ε := by
    filter_upwards [hcon] with l hl
    exact (bottleneck_le_iff (by rw [hdeg]; omega) (differential_natDegree ha _) (hroots l)
      (hv l) _).mp (not_le.mp hl).le
  obtain ⟨s, hs⟩ := Ultrafilter.eventually_exists_iff.mp hperm
  have key := cluster_le (U := U) ha (v := fun j l => v l j) hprod s hs (fun _ => 0)
    ⟨Sum.inl ⟨0, hg0⟩, mem_near.mpr ⟨_, hinl _⟩⟩
  rw [hlim] at key
  have hc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  have hd0 : (∏ i, (X - C (x i))).natDegree = g.natDegree := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]; simp
  obtain ⟨y, hy⟩ := exists_values (I := Fin g.natDegree) (differential a g).roots
    (by simp [card_roots_eq, differential_natDegree ha])
  have hr1 : (∏ i, (X - C (x i))).roots = values x := by
    simpa using roots_of_prod one_ne_zero x
  have hr2 : (differential a (∏ i, (X - C (x i)))).roots = values y := by
    rw [differential_prod ha hg hx.symm hy.symm, roots_of_prod ha]
  rw [bottleneck_le_iff (by omega) (differential_natDegree ha _) hr1 hr2,
    ← bottleneck_le_iff hg0 (differential_natDegree ha _) hx.symm hy.symm] at key
  linarith

/-- **Loss at infinity.** For `n  ≥  2`, the supremum of the bottleneck distances over the
polynomials of degree exactly `n` with root diameter at least `R` tends, as `R → ∞`, to the maximum
over the polynomials of degree between `1` and `n - 1`. -/
theorem loss_at_infinity (n : ℕ) (_hn : 2  ≤  n) (a : Fin (n + 1) → ℂ) (_ha : a 0 ≠ 0) :
    Tendsto (fun R : ℝ => sSup
      {d : ℝ | ∃ f : ℂ[X], f.natDegree = n ∧ R  ≤  diameter f ∧
        d = bottleneck f (differential a f)}) atTop
      (𝓝 (maxShift (differential a) (n - 1))) := by
  have hmax := maxShift_isGreatest _ha (show 1  ≤  n - 1 by omega)
  have hbdd := (maxShift_isGreatest _ha (show 1  ≤  n by omega)).bddAbove
  obtain ⟨g, hg0, hg1, hg⟩ := hmax.1
  have hB (R : ℝ) : BddAbove {d : ℝ | ∃ f : ℂ[X], f.natDegree = n ∧ R  ≤  diameter f ∧
      d = bottleneck f (differential a f)} := by
    refine hbdd.mono ?_
    rintro d ⟨f, hf, -, rfl⟩
    exact ⟨f, by omega, by omega, rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hup : ∀ᶠ R : ℝ in atTop, ∀ f : ℂ[X], f.natDegree = n → R  ≤  diameter f →
      bottleneck f (differential a f)  ≤  maxShift (differential a) (n - 1) + ε / 2 := by
    by_contra hcon
    have hfreq : ∀ R : ℝ, ∃ f : ℂ[X], f.natDegree = n ∧ R  ≤  diameter f ∧
        maxShift (differential a) (n - 1) + ε / 2 < bottleneck f (differential a f) := by
      intro R
      rw [eventually_atTop] at hcon
      push Not at hcon
      obtain ⟨R', hR', f, h1, h2, h3⟩ := hcon R
      exact ⟨f, h1, hR'.trans h2, h3⟩
    choose f hf1 hf2 hf3 using hfreq
    obtain ⟨h, hh0, hhn, hh, hhd⟩ := exists_dominating _ha (N := n)
      (Ultrafilter.of (atTop : Filter ℝ)) f
      (Eventually.of_forall fun t => ⟨by rw [hf1]; omega, (hf1 t).le⟩)
    have hlt : h.natDegree  ≤  n - 1 := by
      by_contra hc
      obtain ⟨R, hR⟩ := hhd (by omega)
      obtain ⟨t, ht1, ht2⟩ :=
        (hR.and (Ultrafilter.of_le atTop (eventually_gt_atTop R))).exists
      exact absurd ((hf2 t).trans ht1) (not_le.mpr ht2)
    obtain ⟨t, ht⟩ := (hh (ε / 2) (by linarith)).exists
    have := hmax.2 ⟨h, hh0, hlt, rfl⟩
    linarith [hf3 t]
  filter_upwards [hup] with R hR
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_far _ha hg0 (show g.natDegree < n by omega) R
    (half_pos hε)
  rw [← hg] at hf3
  have h1 := le_csSup (hB R) ⟨f, hf1, hf2, rfl⟩
  have h2 : sSup {d : ℝ | ∃ f : ℂ[X], f.natDegree = n ∧ R  ≤  diameter f ∧
      d = bottleneck f (differential a f)}  ≤  maxShift (differential a) (n - 1) + ε / 2 := by
    refine csSup_le ⟨_, f, hf1, hf2, rfl⟩ ?_
    rintro d ⟨p, hp1, hp2, rfl⟩
    exact hR p hp1 hp2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## The quadratic example

The computations for `I + D²/2` are those of `Conjectures.CurgusMascioniQuadratic`; this section
transfers them to `differential`, `bottleneck` and `maxShift`. -/

section Quadratic

open CurgusMascioniQuadratic

theorem differential_eq_quadraticOperator (f : ℂ[X]) :
    differential (n := 2) ![(1 : ℂ), 0, 1 / 2] f = quadraticOperator f := by
  simp [differential, quadraticOperator, Fin.sum_univ_three]

theorem values_pair (c u : ℂ) :
    values (fun i => c + rootPair u i) = ({c + u} : Multiset ℂ) + {c - u} := by
  simp [values, Fin.univ_val_map, rootPair, sub_eq_add_neg]
  rfl

theorem quadratic_bottleneck_le (f : ℂ[X]) (h0 : 0 < f.natDegree) (h2 : f.natDegree  ≤  2) :
    bottleneck f (differential (n := 2) ![(1 : ℂ), 0, 1 / 2] f)  ≤  1 := by
  have hdeg := differential_natDegree (n := 2) (a := ![(1 : ℂ), 0, 1 / 2]) (by simp) f
  rcases Nat.lt_or_ge f.natDegree 2 with h | h
  · rw [differential_eq_quadraticOperator, operator_linear_unchanged f (by omega)]
    obtain ⟨x, hx⟩ := exists_values (I := Fin f.natDegree) f.roots (by simp [card_roots_eq])
    exact (bottleneck_le_iff h0 rfl hx.symm hx.symm 1).mpr ⟨Equiv.refl _, by simp⟩
  · obtain ⟨c, u, v, hu, hv, σ, hσ⟩ := arbitrary_quadratic_root_bound f (by omega)
    rw [← differential_eq_quadraticOperator, ← values_pair] at hv
    rw [← values_pair] at hu
    refine (bottleneck_le_iff h0 hdeg hu hv 1).mpr ⟨σ, fun i => ?_⟩
    have := max_le_iff.mp hσ
    fin_cases i
    · exact this.1
    · exact this.2

theorem quadratic_family (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    bottleneck (X ^ 2 - C (w : ℂ))
      (differential (n := 2) ![(1 : ℂ), 0, 1 / 2] (X ^ 2 - C (w : ℂ))) = 1 := by
  obtain ⟨hu, hv, hlow, -⟩ := interval_root_extremizers w hw.1 hw.2
  have hd : (centeredPolynomial (w : ℂ)).natDegree = 2 := degree_centered _
  have hdeg := differential_natDegree (n := 2) (a := ![(1 : ℂ), 0, 1 / 2]) (by simp)
    (centeredPolynomial (w : ℂ))
  change bottleneck (centeredPolynomial (w : ℂ)) (differential (n := 2) ![(1 : ℂ), 0, 1 / 2]
    (centeredPolynomial (w : ℂ))) = 1
  apply le_antisymm (quadratic_bottleneck_le _ (by omega) (by omega))
  have hpair (u : ℂ) : ({u} : Multiset ℂ) + {-u} = values (rootPair u) := by
    simpa using (values_pair 0 u).symm
  rw [hpair] at hu hv
  rw [← differential_eq_quadraticOperator] at hv
  obtain ⟨σ, hσ⟩ := (bottleneck_le_iff (by omega) hdeg hu hv _).mp le_rfl
  exact (hlow σ).trans (max_le (hσ 0) (hσ 1))

theorem quadratic_diameter (w : ℝ) (hw : 0  ≤  w) (hw' : w  ≤  1) :
    diameter (X ^ 2 - C (w : ℂ)) = 2 * Real.sqrt w := by
  obtain ⟨hu, -⟩ := interval_root_extremizers w hw hw'
  change (X ^ 2 - C (w : ℂ)).roots = _ at hu
  have hn : ‖inputRoot w - -inputRoot w‖ = 2 * Real.sqrt w := by
    have h : inputRoot w - -inputRoot w = ((2 * Real.sqrt w : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [inputRoot]
      ring
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpos : 0  ≤  2 * Real.sqrt w := by positivity
  apply le_antisymm
  · refine Real.sSup_le ?_ hpos
    rintro d ⟨x, hx, y, hy, rfl⟩
    rw [hu] at hx hy
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact hn.le
    · rw [norm_sub_rev]; exact hn.le
    · simp
  · rw [← hn]
    exact norm_sub_le_diameter (by rw [hu]; simp) (by rw [hu]; simp)

/-- **Nonuniqueness.** For `T = I + D²/2` the maximum over the degrees `1` and `2` is `1`. It is
attained by every `X² - w` with `0  ≤  w  ≤  1`, whose root diameter is `2√w`. -/
theorem quadratic_nonuniqueness :
    let T := differential (n := 2) ![(1 : ℂ), 0, 1 / 2]
    maxShift T 2 = 1 ∧
    ∀ w ∈ Set.Icc (0 : ℝ) 1,
      let f : ℂ[X] := X ^ 2 - C (w : ℂ)
      bottleneck f (T f) = 1 ∧ diameter f = 2 * Real.sqrt w := by
  refine ⟨IsGreatest.csSup_eq ⟨⟨X ^ 2 - C ((0 : ℝ) : ℂ), ?_, ?_, ?_⟩, ?_⟩, fun w hw =>
    ⟨quadratic_family w hw, quadratic_diameter w hw.1 hw.2⟩⟩
  · rw [natDegree_X_pow_sub_C]; norm_num
  · rw [natDegree_X_pow_sub_C]
  · exact (quadratic_family 0 ⟨le_rfl, zero_le_one⟩).symm
  · rintro r ⟨f, h0, h2, rfl⟩
    exact quadratic_bottleneck_le f h0 h2

end Quadratic

/-! ## The cubic example -/

section Cubic

/-- A relation on `Fin 3` with an entry in every row and column contains a permutation, or avoids
a two-by-two submatrix. -/
theorem three_by_three : ∀ M : Fin 3 → Fin 3 → Bool, (∀ i, ∃ j, M i j) → (∀ j, ∃ i, M i j) →
    (∃ σ : Equiv.Perm (Fin 3), ∀ i, M i (σ i)) ∨
      ∃ α β : Equiv.Perm (Fin 3), ∀ i j, i ≠ 2 → j ≠ 2 → M (α i) (β j) = false := by
  decide +kernel

/-- Two complex numbers of norm at most `1` at distance at least `2` are opposite unit vectors. -/
theorem eq_neg_of_far {p q : ℂ} (hp : ‖p‖  ≤  1) (hq : ‖q‖  ≤  1) (h : 2  ≤  ‖p - q‖) :
    p = -q ∧ ‖p‖ = 1 := by
  have h1 := parallelogram_law_with_norm ℂ p q
  have h2 : ‖p‖ ^ 2  ≤  1 := by nlinarith [norm_nonneg p]
  have h3 : ‖q‖ ^ 2  ≤  1 := by nlinarith [norm_nonneg q]
  have h4 : 4  ≤  ‖p - q‖ ^ 2 := by nlinarith
  constructor
  · have : ‖p + q‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p + q‖]
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
  · nlinarith [sq_nonneg ‖p + q‖, norm_nonneg p]

/-- The equality case: if two roots of `F` are at distance at least `2` from two roots of `F - 4`,
then the two root triples are `z + (a, a, 4a)` and `z + (3a, 3a, 0)` with `a³ = -1`. -/
theorem cubic_far {x y : Fin 3 → ℂ} (h : ∀ s, ∏ j, (s - y j) = ∏ i, (s - x i) - 4)
    (hfar : ∀ i j, i ≠ 2 → j ≠ 2 → 2  ≤  ‖x i - y j‖) :
    ∃ a : ℂ, a ^ 3 = -1 ∧ x 0 = y 2 + a ∧ x 1 = y 2 + a ∧ x 2 = y 2 + 4 * a ∧
      y 0 = y 2 + 3 * a ∧ y 1 = y 2 + 3 * a := by
  simp only [Fin.prod_univ_three] at h
  have hsum : x 0 + x 1 + x 2 = y 0 + y 1 + y 2 := by
    linear_combination (1 / 2) * h 1 + (1 / 2) * h (-1) - h 0
  have h00 := hfar 0 0 (by decide) (by decide)
  have h01 := hfar 0 1 (by decide) (by decide)
  have h10 := hfar 1 0 (by decide) (by decide)
  have h11 := hfar 1 1 (by decide) (by decide)
  have small {p q r : ℂ} (hpq : ‖p * q * r‖ = 4) (hp : 2  ≤  ‖p‖) (hq : 2  ≤  ‖q‖) : ‖r‖  ≤  1 := by
    rw [norm_mul, norm_mul] at hpq
    nlinarith [mul_le_mul hp hq (by norm_num) (norm_nonneg p), norm_nonneg r]
  have ha : ‖x 0 - y 2‖  ≤  1 := small (by rw [h (x 0)]; simp) h00 h01
  have hb : ‖x 1 - y 2‖  ≤  1 := small (by rw [h (x 1)]; simp) h10 h11
  have hp : ‖y 0 - x 2‖  ≤  1 := by
    have h4 : (y 0 - x 0) * (y 0 - x 1) * (y 0 - x 2) = 4 := by linear_combination -h (y 0)
    exact small (by rw [h4]; simp) (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
  have hq : ‖y 1 - x 2‖  ≤  1 := by
    have h4 : (y 1 - x 0) * (y 1 - x 1) * (y 1 - x 2) = 4 := by linear_combination -h (y 1)
    exact small (by rw [h4]; simp) (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
  have e1 := (eq_neg_of_far hq hb (by
    rwa [show y 1 - x 2 - (x 1 - y 2) = x 0 - y 0 by linear_combination -hsum])).1
  have e2 := (eq_neg_of_far hp hb (by
    rwa [show y 0 - x 2 - (x 1 - y 2) = x 0 - y 1 by linear_combination -hsum])).1
  have e3 := (eq_neg_of_far hq ha (by
    rwa [show y 1 - x 2 - (x 0 - y 2) = x 1 - y 0 by linear_combination -hsum])).1
  have f1 : x 1 = y 2 + (x 0 - y 2) := by linear_combination e1 - e3
  have f2 : x 2 = y 2 + 4 * (x 0 - y 2) := by linear_combination -hsum - e1 - e2 + 3 * f1
  have f3 : y 0 = y 2 + 3 * (x 0 - y 2) := by linear_combination e2 + f2 - f1
  have f4 : y 1 = y 2 + 3 * (x 0 - y 2) := by linear_combination e1 + f2 - f1
  refine ⟨x 0 - y 2, ?_, by ring, f1, f2, f3, f4⟩
  have := h (x 0)
  rw [f3, f4] at this
  linear_combination (1 / 4) * this

/-- For monic cubics `F` with roots `x` and `F - 4` with roots `y`, the roots `x` and `y - 1` have a
matching of cost less than `3`, unless `x` is a translate of `(-1, -1, -4)`. -/
theorem cubic_matching {x y : Fin 3 → ℂ} (h : ∀ s, ∏ j, (s - y j) = ∏ i, (s - x i) - 4) :
    (∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖x i - (y (σ i) - 1)‖ < 3) ∨
      ∃ (α : Equiv.Perm (Fin 3)) (z : ℂ), x (α 0) = z - 1 ∧ x (α 1) = z - 1 ∧
        x (α 2) = z - 4 := by
  classical
  have small {p q r : ℂ} (hpq : p * q * r = 4 ∨ p * q * r = -4) :
      ‖p‖ < 2 ∨ ‖q‖ < 2 ∨ ‖r‖ < 2 := by
    by_contra! hc
    obtain ⟨hp, hq, hr⟩ := hc
    have hn : ‖p‖ * ‖q‖ * ‖r‖ = 4 := by
      rw [← norm_mul, ← norm_mul]
      rcases hpq with hpq | hpq <;> rw [hpq] <;> simp
    nlinarith [mul_le_mul hp hq (by norm_num) (norm_nonneg p), norm_nonneg r]
  have hrow (i : Fin 3) : ∃ j, decide (‖x i - y j‖ < 2) = true := by
    have h4 : (x i - y 0) * (x i - y 1) * (x i - y 2) = -4 := by
      have := h (x i)
      rw [Finset.prod_eq_zero (f := fun k => x i - x k) (Finset.mem_univ i) (sub_self (x i)), Fin.prod_univ_three] at this
      rw [this]; ring
    rcases small (Or.inr h4) with hh | hh | hh
    exacts [⟨0, by simpa using hh⟩, ⟨1, by simpa using hh⟩, ⟨2, by simpa using hh⟩]
  have hcol (j : Fin 3) : ∃ i, decide (‖x i - y j‖ < 2) = true := by
    have h4 : (y j - x 0) * (y j - x 1) * (y j - x 2) = 4 := by
      have := h (y j)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (y j)), Fin.prod_univ_three] at this
      linear_combination -this
    rcases small (Or.inl h4) with hh | hh | hh
    exacts [⟨0, by simpa [norm_sub_rev] using hh⟩, ⟨1, by simpa [norm_sub_rev] using hh⟩,
      ⟨2, by simpa [norm_sub_rev] using hh⟩]
  rcases three_by_three (fun i j => decide (‖x i - y j‖ < 2)) hrow hcol with
    ⟨σ, hσ⟩ | ⟨α, β, hαβ⟩
  · refine Or.inl ⟨σ, fun i => ?_⟩
    have h1 : ‖x i - y (σ i)‖ < 2 := by simpa using hσ i
    calc ‖x i - (y (σ i) - 1)‖ = ‖(x i - y (σ i)) + 1‖ := by congr 1; ring
      _  ≤  ‖x i - y (σ i)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ < 3 := by rw [norm_one]; linarith
  · have h' : ∀ s, ∏ j, (s - (y ∘ β) j) = ∏ i, (s - (x ∘ α) i) - 4 := fun s => by
      have e1 := Equiv.prod_comp β fun j => s - y j
      have e2 := Equiv.prod_comp α fun i => s - x i
      simp only [Function.comp_apply]
      rw [e1, e2, h s]
    obtain ⟨a, ha, h0, h1, h2, h3, h4⟩ := cubic_far h' fun i j hi hj => by
      simpa using hαβ i j hi hj
    simp only [Function.comp_apply] at h0 h1 h2 h3 h4
    by_cases ha1 : a = -1
    · subst ha1
      exact Or.inr ⟨α, y (β 2), by rw [h0]; ring, by rw [h1]; ring, by rw [h2]; ring⟩
    · left
      have hn : ‖a‖ = 1 := by
        have : ‖a‖ ^ 3 = 1 := by rw [← norm_pow, ha]; simp
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num)).mp this
      have hsq : a.re ^ 2 + a.im ^ 2 = 1 := by
        have := Complex.sq_norm a
        rw [hn, Complex.normSq_apply] at this
        nlinarith
      have c1 : ‖a + 1‖ < 3 := (norm_add_le _ _).trans_lt (by rw [hn, norm_one]; norm_num)
      have c2 : ‖1 - 2 * a‖ < 3 := by
        have hre : -1 < a.re := by
          by_contra hc
          have h5 : a.re = -1 := by nlinarith [sq_nonneg a.im, sq_nonneg (a.re + 1)]
          have h6 : a.im = 0 := by
            rw [h5] at hsq; exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
          exact ha1 (Complex.ext (by simpa using h5) (by simpa using h6))
        have h7 : ‖1 - 2 * a‖ ^ 2 < 9 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp
          nlinarith
        nlinarith [norm_nonneg (1 - 2 * a)]
      let τ : Equiv.Perm (Fin 3) := finRotate 3 * finRotate 3
      refine ⟨(α.symm.trans τ).trans β, fun i => ?_⟩
      obtain ⟨k, rfl⟩ := α.surjective i
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      have t0 : τ 0 = 2 := by decide
      have t1 : τ 1 = 0 := by decide
      have t2 : τ 2 = 1 := by decide
      fin_cases k
      · change ‖x (α 0) - (y (β (τ 0)) - 1)‖ < 3
        rw [t0, h0]; convert c1 using 2; ring
      · change ‖x (α 1) - (y (β (τ 1)) - 1)‖ < 3
        rw [t1, h1, h3]; convert c2 using 2; ring
      · change ‖x (α 2) - (y (β (τ 2)) - 1)‖ < 3
        rw [t2, h2, h4]; convert c1 using 2; ring

/-- The coefficients of the operator `I + (2/3)D + (2/9)D² - (4/27)D³`. -/
def cubicCoeff : Fin (3 + 1) → ℂ := ![(1 : ℂ), 2 / 3, 2 / 9, -4 / 27]

/-- On `k X³ + p X² + q X + r` the operator is the translation by `2/3` minus `32k/27`. -/
theorem cubic_eval (k p q r s : ℂ) :
    (differential cubicCoeff (C k * X ^ 3 + C p * X ^ 2 + C q * X + C r)).eval s =
      (C k * X ^ 3 + C p * X ^ 2 + C q * X + C r).eval (s + 2 / 3) - 32 / 27 * k := by
  simp [differential, cubicCoeff, Fin.sum_univ_four]
  ring

theorem cubic_eval_prod (x : Fin 3 → ℂ) (s : ℂ) :
    (differential cubicCoeff (∏ i, (X - C (x i)))).eval s =
      ∏ i, (s + 2 / 3 - x i) - 32 / 27 := by
  have h : ∏ i, (X - C (x i)) = C 1 * X ^ 3 + C (-(x 0 + x 1 + x 2)) * X ^ 2 +
      C (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) * X + C (-(x 0 * x 1 * x 2)) := by
    simp only [Fin.prod_univ_three, C_neg, C_add, C_mul, C_1]
    ring
  rw [h, cubic_eval]
  simp only [Fin.prod_univ_three, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem cubicCoeff_zero : cubicCoeff 0 = 1 := rfl

theorem cubicCoeff_ne : cubicCoeff 0 ≠ 0 := by rw [cubicCoeff_zero]; exact one_ne_zero

/-- In degrees `1` and `2` the operator is a translation by `2/3`, so the distance is below `2`. -/
theorem low_degree_lt (f : ℂ[X]) (h0 : 0 < f.natDegree) (h2 : f.natDegree  ≤  2) :
    bottleneck f (differential cubicCoeff f) < 2 := by
  have hT : differential cubicCoeff f = f.comp (X + C (2 / 3)) := by
    have hf : f = C 0 * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
      conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (show f.natDegree < 3 by omega)]
      simp [Finset.sum_range_succ]
      ring
    apply Polynomial.funext
    intro s
    rw [eval_comp, hf, cubic_eval]
    simp
  obtain ⟨x, hx⟩ := exists_values (I := Fin f.natDegree) f.roots (by simp [card_roots_eq])
  have hy : (differential cubicCoeff f).roots = values fun i => x i - 2 / 3 := by
    have h := congrArg (fun p : ℂ[X] => (p.comp (X + C (2 / 3))).roots) (eq_prod_of_roots hx.symm)
    rw [hT]
    refine h.trans ?_
    simp only [mul_comp, C_comp, prod_translate]
    exact roots_of_prod (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h0)) _
  refine (bottleneck_lt_iff h0 (differential_natDegree cubicCoeff_ne f) hx.symm hy 2).mpr
    ⟨Equiv.refl _, fun i => ?_⟩
  simp only [Equiv.refl_apply, sub_sub_cancel]
  norm_num

/-- A cubic has distance below `2`, or it is the extremal cubic up to translation and scaling. -/
theorem cubic_lt_or (f : ℂ[X]) (h3 : f.natDegree = 3) :
    bottleneck f (differential cubicCoeff f) < 2 ∨ ∃ c b : ℂ, c ≠ 0 ∧
      f = C c * ((X - C b - 1) ^ 2 * (X - C b + 1)) := by
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hdeg := differential_natDegree cubicCoeff_ne f
  obtain ⟨x, hx⟩ := exists_values (I := Fin 3) f.roots (by simp [card_roots_eq, h3])
  obtain ⟨y, hy⟩ := exists_values (I := Fin 3) (differential cubicCoeff f).roots
    (by simp [card_roots_eq, hdeg, h3])
  have hprod := differential_prod cubicCoeff_ne hf hx.symm hy.symm
  have hxy : ∀ s : ℂ, ∏ j, (s - (3 / 2 * y j + 1)) = ∏ i, (s - 3 / 2 * x i) - 4 := fun s => by
    have := congrArg (eval ((2 / 3) * (s - 1))) hprod
    rw [cubic_eval_prod, cubicCoeff_zero, C_1, one_mul, eval_prod] at this
    simp only [Fin.prod_univ_three, eval_sub, eval_X, eval_C] at this ⊢
    linear_combination -(27 / 8) * this
  rcases cubic_matching hxy with ⟨σ, hσ⟩ | ⟨α, z, h0, h1, h2⟩
  · left
    refine (bottleneck_lt_iff (by omega) hdeg hx.symm hy.symm 2).mpr ⟨σ, fun i => ?_⟩
    have h := hσ i
    rw [show 3 / 2 * x i - (3 / 2 * y (σ i) + 1 - 1) = (3 / 2 : ℂ) * (x i - y (σ i)) by ring,
      norm_mul] at h
    norm_num at h
    linarith
  · right
    refine ⟨f.leadingCoeff, 2 / 3 * z - 5 / 3, leadingCoeff_ne_zero.mpr hf, ?_⟩
    conv_lhs => rw [eq_prod_of_roots hx.symm]
    have e0 : x (α 0) = 2 / 3 * z - 5 / 3 + 1 := by linear_combination (2 / 3) * h0
    have e1 : x (α 1) = 2 / 3 * z - 5 / 3 + 1 := by linear_combination (2 / 3) * h1
    have e2 : x (α 2) = 2 / 3 * z - 5 / 3 - 1 := by linear_combination (2 / 3) * h2
    rw [← Equiv.prod_comp α fun i => X - C (x i), Fin.prod_univ_three, e0, e1, e2]
    simp only [C_add, C_sub, C_1]
    ring

theorem extremal_natDegree {c : ℂ} (hc : c ≠ 0) (b : ℂ) :
    (C c * ((X - C b - 1) ^ 2 * (X - C b + 1))).natDegree = 3 := by
  have h : (X - C b - 1) ^ 2 * (X - C b + 1) =
      ∏ i, (X - C ((![b + 1, b + 1, b - 1] : Fin 3 → ℂ) i)) := by
    simp [Fin.prod_univ_three]
    ring
  rw [natDegree_C_mul hc, h, natDegree_finsetProd_X_sub_C_eq_card]
  rfl

theorem extremal_bottleneck {c : ℂ} (hc : c ≠ 0) (b : ℂ) :
    bottleneck (C c * ((X - C b - 1) ^ 2 * (X - C b + 1)))
      (differential cubicCoeff (C c * ((X - C b - 1) ^ 2 * (X - C b + 1)))) = 2 := by
  have h3 := extremal_natDegree hc b
  set f := C c * ((X - C b - 1) ^ 2 * (X - C b + 1)) with hfdef
  let x : Fin 3 → ℂ := ![b + 1, b + 1, b - 1]
  let y : Fin 3 → ℂ := ![b - 1, b - 1, b + 1]
  have hf : f = C c * ∏ i, (X - C (x i)) := by
    simp [hfdef, x, Fin.prod_univ_three]
    ring_nf
    simp
  have hx : f.roots = values x := by rw [hf]; exact roots_of_prod hc x
  have hT : differential cubicCoeff f = C c * ∏ i, (X - C (y i)) := by
    rw [hf, differential_C_mul]
    congr 1
    apply Polynomial.funext
    intro s
    rw [cubic_eval_prod, eval_prod]
    simp [x, y, Fin.prod_univ_three]
    ring
  have hy : (differential cubicCoeff f).roots = values y := by rw [hT]; exact roots_of_prod hc y
  have hdeg := differential_natDegree cubicCoeff_ne f
  have hn : ‖b + 1 - (b - 1)‖ = 2 := by
    rw [show b + 1 - (b - 1) = 2 by ring]; simp
  apply le_antisymm
  · refine (bottleneck_le_iff (by omega) hdeg hx hy 2).mpr ⟨Equiv.refl _, fun i => ?_⟩
    fin_cases i
    · exact hn.le
    · exact hn.le
    · change ‖b - 1 - (b + 1)‖  ≤  2
      rw [norm_sub_rev]; exact hn.le
  · by_contra hlt
    obtain ⟨σ, hσ⟩ := (bottleneck_lt_iff (by omega) hdeg hx hy 2).mp (not_le.mp hlt)
    have hy2 : ∀ j : Fin 3, j ≠ 2 → y j = b - 1 := by
      intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact absurd rfl hj
    have h0 : σ 0 = 2 := by
      by_contra h
      have := hσ 0
      rw [hy2 _ h] at this
      exact absurd hn this.ne
    have h1 : σ 1 = 2 := by
      by_contra h
      have := hσ 1
      rw [hy2 _ h] at this
      exact absurd hn this.ne
    exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

/-- **The cubic example.** For `T = I + (2/3)D + (2/9)D² - (4/27)D³` the maximum over the degrees
`1`, `2` and `3` is `2`, and the extremizers are exactly the polynomials
`c (X - b - 1)² (X - b + 1)` with `c ≠ 0`. -/
theorem cubic_example :
    let T := differential (n := 3) ![(1 : ℂ), 2 / 3, 2 / 9, -4 / 27]
    maxShift T 3 = 2 ∧
    ∀ f : ℂ[X], 0 < f.natDegree → f.natDegree  ≤  3 →
      (bottleneck f (T f) = 2 ↔ ∃ c b : ℂ, c ≠ 0 ∧
        f = C c * ((X - C b - 1) ^ 2 * (X - C b + 1))) := by
  change maxShift (differential cubicCoeff) 3 = 2 ∧ ∀ f : ℂ[X], 0 < f.natDegree →
    f.natDegree  ≤  3 → (bottleneck f (differential cubicCoeff f) = 2 ↔ _)
  have key (f : ℂ[X]) (h0 : 0 < f.natDegree) (h3 : f.natDegree  ≤  3) :
      bottleneck f (differential cubicCoeff f) < 2 ∨ ∃ c b : ℂ, c ≠ 0 ∧
        f = C c * ((X - C b - 1) ^ 2 * (X - C b + 1)) := by
    rcases Nat.lt_or_ge f.natDegree 3 with h | h
    · exact Or.inl (low_degree_lt f h0 (by omega))
    · exact cubic_lt_or f (by omega)
  constructor
  · refine IsGreatest.csSup_eq ⟨⟨C 1 * ((X - C 0 - 1) ^ 2 * (X - C 0 + 1)), ?_, ?_, ?_⟩, ?_⟩
    · rw [extremal_natDegree one_ne_zero]; norm_num
    · rw [extremal_natDegree one_ne_zero]
    · exact (extremal_bottleneck one_ne_zero 0).symm
    · rintro r ⟨f, h0, h3, rfl⟩
      rcases key f h0 h3 with h | ⟨c, b, hc, rfl⟩
      · exact h.le
      · exact (extremal_bottleneck hc b).le
  · intro f h0 h3
    constructor
    · intro h
      exact (key f h0 h3).resolve_left (by rw [h]; exact lt_irrefl _)
    · rintro ⟨c, b, hc, rfl⟩
      exact extremal_bottleneck hc b

end Cubic

end

end CurgusMascioniExtremizer
theorem solution (n : ℕ) (_hn : 2 ≤ n) (a : Fin (n+1) → ℂ) (_ha : a 0 ≠ 0) :
    Filter.Tendsto (fun R : ℝ => sSup
      {d : ℝ | ∃ f : Polynomial ℂ, f.natDegree=n ∧ R ≤
        Prove2MeCurgusMascioniFrechet.diameter f ∧
        d=Prove2MeCurgusMascioniFrechet.bottleneck f
          (Prove2MeCurgusMascioniFrechet.differential a f)}) Filter.atTop
      (nhds (Prove2MeCurgusMascioniFrechet.maxShift
        (Prove2MeCurgusMascioniFrechet.differential a) (n-1))) :=
  CurgusMascioniExtremizer.loss_at_infinity n _hn a _ha
