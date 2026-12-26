import Definitions.Def_Prove2MeCurgusMascioniFrechet
import Mathlib

set_option autoImplicit false

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62,
file `lean/Conjectures/CurgusMascioniQuadratic.lean` (Lean formalization committed by
Cinna Davis; written proof in `results/curgus-mascioni-frechet/PROOF.md`, section
"Nonuniqueness without translation artifacts").
This file uses only the imports `Definitions.Def_Prove2MeCurgusMascioniFrechet` and `Mathlib`.

Modified for Prove2Me: the source module is copied unchanged (its fine-grained Mathlib
imports replaced by `import Mathlib`), and a new section `CurgusMascioniBridge`
(not in the source repository) connects the source's `quadraticOperator`, root
multisets and permutation costs with the platform's `differential`, `bottleneck`,
`maxShift` and `diameter`, and proves `solution`.

The source code is distributed under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

namespace CurgusMascioniQuadratic

noncomputable section

/-- The two possible bottleneck costs for the unordered pairs `{u,-u}`, `{v,-v}`. -/
def centeredMatch (u v : ℂ) : ℝ := min ‖u - v‖ ‖u + v‖

theorem centeredMatch_le (u v : ℂ) (h : u ^ 2 - v ^ 2 = 1) :
    centeredMatch u v ≤ 1 := by
  have hd : (u - v) * (u + v) = 1 := by
    calc (u-v)*(u+v) = u^2-v^2 := by ring
      _ = 1 := h
  have hm : ‖u - v‖ * ‖u + v‖ = 1 := by
    rw [← Complex.norm_mul, hd]
    rw [Complex.norm_def, Complex.normSq_one, Real.sqrt_one]
  change min ‖u - v‖ ‖u + v‖ ≤ 1
  by_contra! hn
  have ha := (lt_min_iff.mp hn).1
  have hb := (lt_min_iff.mp hn).2
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

def inputRoot (s : ℝ) : ℂ := ⟨Real.sqrt s, 0⟩
def outputRoot (s : ℝ) : ℂ := ⟨0, Real.sqrt (1-s)⟩

theorem inputRoot_sq (s : ℝ) (hs : 0 ≤ s) :
    inputRoot s ^ 2 = (s : ℂ) := by
  apply Complex.ext
  · rw [pow_two]
    change Real.sqrt s * Real.sqrt s - 0 * 0 = s
    nlinarith [Real.sq_sqrt hs]
  · rw [pow_two]
    change Real.sqrt s * 0 + 0 * Real.sqrt s = 0
    ring

theorem outputRoot_sq (s : ℝ) (hs : s ≤ 1) :
    outputRoot s ^ 2 = (s : ℂ) - 1 := by
  apply Complex.ext
  · rw [pow_two]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    change 0 * 0 - Real.sqrt (1-s) * Real.sqrt (1-s) = s - 1
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hs)]
  · rw [pow_two]
    simp [outputRoot, Complex.mul_im]

theorem attaining (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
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

theorem squared_diameter (s : ℝ) (hs : 0 ≤ s) :
    ‖inputRoot s - (-inputRoot s)‖ ^ 2 = 4*s := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, inputRoot, neg_zero, sub_zero, zero_mul, add_zero]
  nlinarith [Real.sq_sqrt hs]

theorem distinct_diameters {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≠ t) :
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
    (∀ σ, centeredMatch u v ≤ rootMatchCost u v σ) ∧
    ∃ σ, centeredMatch u v = rootMatchCost u v σ := by
  constructor
  · intro σ
    rcases perm_two_cases σ with rfl | rfl
    · rw [rootMatch_identity]; exact min_le_left _ _
    · rw [rootMatch_swap]; exact min_le_right _ _
  · by_cases h : ‖u-v‖ ≤ ‖u+v‖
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

theorem realizing_polynomials (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    ∃ f : ℂ[X],
      f = (X - C (inputRoot s)) * (X - C (-(inputRoot s))) ∧
      quadraticOperator f = (X - C (outputRoot s)) * (X - C (-(outputRoot s))) ∧
      (∀ σ, 1 ≤ rootMatchCost (inputRoot s) (outputRoot s) σ) ∧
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
      ∃ σ, translatedMatchCost c u v σ ≤ 1 := by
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

theorem operator_linear_unchanged (f : ℂ[X]) (hf : f.natDegree ≤ 1) :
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
      ∃ σ, translatedMatchCost c u v σ ≤ 1 := by
  obtain ⟨a,c,u,v,ha,hf',hTf,σ,hσ⟩ := arbitrary_quadratic_matching f hf
  refine ⟨c,u,v,?_,?_,σ,hσ⟩
  · rw [hf']
    exact roots_of_factored_quad _ _ _ ha
  · rw [hTf]
    exact roots_of_factored_quad _ _ _ ha

/-- Sharp matching cost and multiplicities for each member of the interval family. -/
theorem interval_root_extremizers (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    let f := centeredPolynomial (s : ℂ)
    f.roots = ({inputRoot s} : Multiset ℂ) + {-(inputRoot s)} ∧
    (quadraticOperator f).roots = ({outputRoot s} : Multiset ℂ) + {-(outputRoot s)} ∧
    (∀ σ, 1 ≤ rootMatchCost (inputRoot s) (outputRoot s) σ) ∧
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

theorem no_isometric_relabelling {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hne : s ≠ t)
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

/-! ## Bridge to the Prove2Me definitions (new code, not in the source repository) -/

namespace CurgusMascioniBridge

open Polynomial Prove2MeCurgusMascioniFrechet CurgusMascioniQuadratic

theorem differential_eq (f : ℂ[X]) :
    differential (n := 2) ![(1:ℂ), 0, 1/2] f = quadraticOperator f := by
  simp [differential, Fin.sum_univ_three, quadraticOperator]

theorem sSup_range_le_one {k : ℕ} (g : Fin k → ℝ) (h : ∀ i, g i ≤ 1) :
    sSup (Set.range g) ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨i, rfl⟩; exact h i) zero_le_one

theorem bottleneck_le (f g : ℂ[X]) (u v : Fin f.natDegree → ℂ)
    (hu : (List.ofFn u : Multiset ℂ) = f.roots) (hv : (List.ofFn v : Multiset ℂ) = g.roots) :
    bottleneck f g ≤ sSup (Set.range fun i => ‖u i - v i‖) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨u', v', -, -, rfl⟩
    exact Real.sSup_nonneg (by rintro _ ⟨i, rfl⟩; exact norm_nonneg _)
  · exact ⟨u, v, hu, hv, rfl⟩

theorem ofFn_cast {n m : ℕ} (h : n = m) (g : Fin m → ℂ) :
    List.ofFn (fun i : Fin n => g (Fin.cast h i)) = List.ofFn g := by
  subst h; rfl

theorem pair_coe (a b : ℂ) : (([a, b] : List ℂ) : Multiset ℂ) = {a} + {b} := by
  rw [Multiset.singleton_add]; rfl

theorem ofFn_two (g : Fin 2 → ℂ) : List.ofFn g = [g 0, g 1] := by
  simp [List.ofFn_succ]

theorem rootPair_labels (c u : ℂ) (σ : Equiv.Perm (Fin 2)) :
    ((List.ofFn (fun i : Fin 2 => c + rootPair u (σ i)) : List ℂ) : Multiset ℂ) =
      {c + u} + {c - u} := by
  rw [ofFn_two]
  rcases perm_two_cases σ with rfl | rfl
  · have h0 : rootPair u ((Equiv.refl (Fin 2)) 0) = u := rfl
    have h1 : rootPair u ((Equiv.refl (Fin 2)) 1) = -u := rfl
    rw [h0, h1, pair_coe, sub_eq_add_neg]
  · have h0 : rootPair u ((Equiv.swap (0 : Fin 2) 1) 0) = -u := by
      rw [Equiv.swap_apply_left]; rfl
    have h1 : rootPair u ((Equiv.swap (0 : Fin 2) 1) 1) = u := by
      rw [Equiv.swap_apply_right]; rfl
    rw [h0, h1, pair_coe, sub_eq_add_neg, add_comm ({c + -u} : Multiset ℂ)]

/-- Degree-two polynomials: some labelling has bottleneck cost at most one. -/
theorem quadratic_labels (f : ℂ[X]) (hf : f.natDegree = 2) :
    ∃ u v : Fin f.natDegree → ℂ,
      (List.ofFn u : Multiset ℂ) = f.roots ∧
      (List.ofFn v : Multiset ℂ) = (quadraticOperator f).roots ∧
      sSup (Set.range fun i => ‖u i - v i‖) ≤ 1 := by
  obtain ⟨c, u, v, hfr, hTr, σ, hσ⟩ := arbitrary_quadratic_root_bound f hf
  refine ⟨fun i => c + rootPair u (Equiv.refl _ (Fin.cast hf i)),
    fun i => c + rootPair v (σ (Fin.cast hf i)), ?_, ?_, ?_⟩
  · rw [ofFn_cast hf (fun i : Fin 2 => c + rootPair u (Equiv.refl _ i)), rootPair_labels, hfr]
  · rw [ofFn_cast hf (fun i : Fin 2 => c + rootPair v (σ i)), rootPair_labels, hTr]
  · apply sSup_range_le_one
    intro i
    refine le_trans ?_ hσ
    show ‖(c + rootPair u (Fin.cast hf i)) - (c + rootPair v (σ (Fin.cast hf i)))‖ ≤ _
    generalize Fin.cast hf i = j
    unfold translatedMatchCost
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem quadratic_bottleneck_le (f : ℂ[X]) (hf : f.natDegree = 2) :
    bottleneck f (quadraticOperator f) ≤ 1 := by
  obtain ⟨u, v, hu, hv, h⟩ := quadratic_labels f hf
  exact (bottleneck_le f _ u v hu hv).trans h

theorem linear_bottleneck_le (f : ℂ[X]) (hf : f.natDegree = 1) :
    bottleneck f (quadraticOperator f) ≤ 1 := by
  rw [operator_linear_unchanged f hf.le]
  have hcard : f.roots.card = 1 := by
    rw [← hf]
    exact IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hcard
  have hl : ((List.ofFn (fun _ : Fin f.natDegree => z) : List ℂ) : Multiset ℂ) = f.roots := by
    rw [List.ofFn_const, Multiset.coe_replicate, hf, Multiset.replicate_one, hz]
  refine (bottleneck_le f f _ _ hl hl).trans ?_
  apply sSup_range_le_one
  intro i
  simp

theorem norms_one (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖inputRoot s - outputRoot s‖ = 1 ∧ ‖inputRoot s + outputRoot s‖ = 1 := by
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
  constructor
  · nlinarith [norm_nonneg (inputRoot s - outputRoot s)]
  · nlinarith [norm_nonneg (inputRoot s + outputRoot s)]

theorem mem_pair {x a b : ℂ} (h : x ∈ ({a} : Multiset ℂ) + {b}) : x = a ∨ x = b := by
  simpa using h

theorem interval_bottleneck (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    bottleneck (X ^ 2 - C (w : ℂ)) (quadraticOperator (X ^ 2 - C (w : ℂ))) = 1 := by
  have hdeg : (X ^ 2 - C (w : ℂ)).natDegree = 2 := degree_centered (w : ℂ)
  obtain ⟨hfr, hTr, -, -⟩ := interval_root_extremizers w h0 h1
  obtain ⟨hn1, hn2⟩ := norms_one w h0 h1
  apply le_antisymm (quadratic_bottleneck_le _ hdeg)
  obtain ⟨u0, v0, hu0, hv0, -⟩ := quadratic_labels _ hdeg
  refine le_csInf ⟨sSup (Set.range fun i => ‖u0 i - v0 i‖), u0, v0, hu0, hv0, rfl⟩ ?_
  rintro r ⟨u, v, hu, hv, rfl⟩
  have hone : ∀ i, ‖u i - v i‖ = 1 := by
    intro i
    have hui : u i ∈ (X ^ 2 - C (w : ℂ)).roots := by
      rw [← hu]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hvi : v i ∈ (quadraticOperator (X ^ 2 - C (w : ℂ))).roots := by
      rw [← hv]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    change u i ∈ (centeredPolynomial (w : ℂ)).roots at hui
    change v i ∈ (quadraticOperator (centeredPolynomial (w : ℂ))).roots at hvi
    rw [hfr] at hui
    rw [hTr] at hvi
    rcases mem_pair hui with hu' | hu' <;> rcases mem_pair hvi with hv' | hv' <;> rw [hu', hv']
    · exact hn1
    · rw [sub_neg_eq_add]; exact hn2
    · rw [show -inputRoot w - outputRoot w = -(inputRoot w + outputRoot w) by ring, norm_neg]
      exact hn2
    · rw [show -inputRoot w - -outputRoot w = -(inputRoot w - outputRoot w) by ring, norm_neg]
      exact hn1
  have i0 : Fin (X ^ 2 - C (w : ℂ)).natDegree := ⟨0, by rw [hdeg]; norm_num⟩
  apply le_csSup_of_le (Set.finite_range _).bddAbove ⟨i0, rfl⟩
  rw [hone]

theorem interval_diameter (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    diameter (X ^ 2 - C (w : ℂ)) = 2 * Real.sqrt w := by
  obtain ⟨hfr, -, -, -⟩ := interval_root_extremizers w h0 h1
  change sSup {d : ℝ | ∃ u ∈ (centeredPolynomial (w : ℂ)).roots,
    ∃ v ∈ (centeredPolynomial (w : ℂ)).roots, d = ‖u - v‖} = _
  rw [hfr]
  have hsq := squared_diameter w h0
  have hD : ‖inputRoot w - -inputRoot w‖ = 2 * Real.sqrt w := by
    have hn : 0 ≤ 2 * Real.sqrt w := by positivity
    have : (2 * Real.sqrt w) ^ 2 = 4 * w := by
      rw [mul_pow, Real.sq_sqrt h0]; ring
    nlinarith [norm_nonneg (inputRoot w - -inputRoot w)]
  apply IsGreatest.csSup_eq
  refine ⟨⟨inputRoot w, by simp, -inputRoot w, by simp, hD.symm⟩, ?_⟩
  rintro d ⟨u, hu, v, hv, rfl⟩
  have hn : 0 ≤ 2 * Real.sqrt w := by positivity
  rcases mem_pair hu with rfl | rfl <;> rcases mem_pair hv with rfl | rfl
  · simp [hn]
  · exact hD.le
  · rw [show -inputRoot w - inputRoot w = -(inputRoot w - -inputRoot w) by ring, norm_neg]
    exact hD.le
  · simp [hn]

theorem maxShift_eq :
    maxShift (differential (n := 2) ![(1:ℂ), 0, 1/2]) 2 = 1 := by
  apply IsGreatest.csSup_eq
  constructor
  · have hd : (X ^ 2 - C (((1 : ℝ)) : ℂ)).natDegree = 2 := degree_centered _
    refine ⟨X ^ 2 - C ((1 : ℝ) : ℂ), ?_, ?_, ?_⟩
    · rw [hd]; norm_num
    · rw [hd]
    · rw [differential_eq, interval_bottleneck 1 zero_le_one le_rfl]
  · rintro r ⟨f, hpos, hle, rfl⟩
    rw [differential_eq]
    rcases (show f.natDegree = 1 ∨ f.natDegree = 2 by omega) with h | h
    · exact linear_bottleneck_le f h
    · exact quadratic_bottleneck_le f h

end CurgusMascioniBridge

theorem solution :
    let T := differential (n:=2) ![(1:ℂ), 0, 1/2]
    maxShift T 2=1 ∧
    ∀ w ∈ Set.Icc (0 : ℝ) 1,
      let f : Polynomial ℂ := Polynomial.X^2-Polynomial.C (w : ℂ)
      bottleneck f (T f)=1 ∧ diameter f=2*Real.sqrt w := by 
  intro T
  refine ⟨CurgusMascioniBridge.maxShift_eq, ?_⟩
  rintro w ⟨h0, h1⟩
  intro f
  refine ⟨?_, CurgusMascioniBridge.interval_diameter w h0 h1⟩
  change bottleneck f (differential (n := 2) ![(1:ℂ), 0, 1/2] f) = 1
  rw [CurgusMascioniBridge.differential_eq]
  exact CurgusMascioniBridge.interval_bottleneck w h0 h1
