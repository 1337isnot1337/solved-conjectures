import Conjectures.TaylorSeriesCentre.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Lemma 3: the points after a change of the centre

The relation `ξ₁ ξ₂ = ξ₃ ξ₄` between the moved points is a polynomial equation in `a` and
`conj a`. The zero set of a nonzero polynomial has area `0`.
-/

namespace TaylorSeriesCentre

open MeasureTheory ComplexConjugate Polynomial
open scoped Real

noncomputable section

/-- The zero set in the plane of a nonzero polynomial in two variables has area `0`. -/
lemma volume_zeros {Q : ℂ[X][X]} (hQ : Q ≠ 0) :
    volume {z : ℂ | Q.evalEval (z.re : ℂ) (z.im : ℂ) = 0} = 0 := by
  have hreal : ∀ p : ℂ[X], p ≠ 0 → volume {x : ℝ | p.eval (x : ℂ) = 0} = 0 := by
    intro p hp
    refine Set.Countable.measure_zero (Set.Finite.countable ?_) _
    have : {x : ℝ | p.eval (x : ℂ) = 0} = (fun x : ℝ => (x : ℂ)) ⁻¹' {x | p.IsRoot x} := rfl
    rw [this]
    exact (p.finite_setOfPred_isRoot hp).preimage (Complex.ofReal_injective.injOn)
  have hc : Continuous fun x : ℝ × ℝ => Q.evalEval (x.1 : ℂ) (x.2 : ℂ) := by
    have : ∀ x : ℝ × ℝ, Q.evalEval (x.1 : ℂ) (x.2 : ℂ) =
        ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k).eval (x.1 : ℂ) * (x.2 : ℂ) ^ k := by
      intro x
      rw [Polynomial.evalEval, Polynomial.eval_eq_sum_range (p := Q), Polynomial.eval_finsetSum]
      simp
    simp_rw [this]
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((Q.coeff k).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
      ((Complex.continuous_ofReal.comp continuous_snd).pow k)
  set S : Set (ℝ × ℝ) := {x | Q.evalEval (x.1 : ℂ) (x.2 : ℂ) = 0} with hS
  have hSm : MeasurableSet S := (isClosed_eq hc continuous_const).measurableSet
  have h0 : volume S = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hSm]
    obtain ⟨k, hk⟩ : ∃ k, Q.coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hQ (Polynomial.ext (by simpa using h))
    have h1 : ∀ᵐ x : ℝ, (Q.coeff k).eval (x : ℂ) ≠ 0 := by
      rw [ae_iff]; simpa using hreal _ hk
    filter_upwards [h1] with x hx
    have h2 : Q.map (Polynomial.evalRingHom (x : ℂ)) ≠ 0 := by
      intro h
      apply hx
      have := congrArg (fun p => p.coeff k) h
      simpa using this
    have h3 : Prod.mk x ⁻¹' S =
        {y : ℝ | (Q.map (Polynomial.evalRingHom (x : ℂ))).eval (y : ℂ) = 0} := by
      ext y
      simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [Polynomial.map_evalRingHom_eval]
    rw [h3]
    exact hreal _ h2
  have h4 := Complex.volume_preserving_equiv_real_prod.measure_preimage hSm.nullMeasurableSet
  rw [h0] at h4
  exact h4

/-- The relation between four points, written as a polynomial equation. -/
lemma volume_relation {ζ₁ ζ₂ ζ₃ ζ₄ : ℂ}
    (h : ¬((ζ₁ = ζ₃ ∧ ζ₂ = ζ₄) ∨ (ζ₁ = ζ₄ ∧ ζ₂ = ζ₃))) :
    volume {a : ℂ | (ζ₁ + a) * (ζ₂ + a) * ((1 + conj a * ζ₃) * (1 + conj a * ζ₄)) =
      (ζ₃ + a) * (ζ₄ + a) * ((1 + conj a * ζ₁) * (1 + conj a * ζ₂))} = 0 := by
  let A : ℂ[X][X] := C X + C (C Complex.I) * X
  let B : ℂ[X][X] := C X - C (C Complex.I) * X
  let k : ℂ → ℂ[X][X] := fun z => C (C z)
  let Q : ℂ[X][X] := (k ζ₁ + A) * (k ζ₂ + A) * ((1 + B * k ζ₃) * (1 + B * k ζ₄)) -
    (k ζ₃ + A) * (k ζ₄ + A) * ((1 + B * k ζ₁) * (1 + B * k ζ₂))
  have hev : ∀ x y : ℂ, Q.evalEval x y =
      (ζ₁ + (x + Complex.I * y)) * (ζ₂ + (x + Complex.I * y)) *
        ((1 + (x - Complex.I * y) * ζ₃) * (1 + (x - Complex.I * y) * ζ₄)) -
      (ζ₃ + (x + Complex.I * y)) * (ζ₄ + (x + Complex.I * y)) *
        ((1 + (x - Complex.I * y) * ζ₁) * (1 + (x - Complex.I * y) * ζ₂)) := by
    intro x y
    simp [Q, A, B, k, Polynomial.evalEval]
  have hQ : Q ≠ 0 := by
    intro h0
    have key : ∀ a : ℂ, (ζ₁ + a) * (ζ₂ + a) = (ζ₃ + a) * (ζ₄ + a) := by
      intro a
      have := hev (a / 2) (-(Complex.I * a) / 2)
      rw [h0] at this
      have e1 : a / 2 + Complex.I * (-(Complex.I * a) / 2) = a := by
        linear_combination (-a / 2) * Complex.I_mul_I
      have e2 : a / 2 - Complex.I * (-(Complex.I * a) / 2) = 0 := by
        linear_combination (a / 2) * Complex.I_mul_I
      rw [e1, e2] at this
      simp only [zero_mul, add_zero, mul_one, Polynomial.evalEval_zero] at this
      exact (sub_eq_zero.1 this.symm)
    have h1 := key (-ζ₁)
    have hs : ζ₁ + ζ₂ = ζ₃ + ζ₄ := by linear_combination key 1 - key 0
    have h2 : (ζ₃ - ζ₁) * (ζ₄ - ζ₁) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h (Or.inl ⟨by linear_combination -h3, by linear_combination hs + h3⟩)
    · exact h (Or.inr ⟨by linear_combination -h3, by linear_combination hs + h3⟩)
  refine measure_mono_null (fun a ha => ?_) (volume_zeros hQ)
  have e1 : (a.re : ℂ) + Complex.I * a.im = a := by rw [mul_comm]; exact Complex.re_add_im a
  have e2 : (a.re : ℂ) - Complex.I * a.im = conj a := by
    apply Complex.ext <;> simp
  rw [Set.mem_ofPred_eq, hev, e1, e2]
  exact sub_eq_zero.2 ha

lemma mob_neg_eq (a ζ : ℂ) : mob (-a) ζ = (ζ + a) / (1 + conj a * ζ) := by simp [mob]

/-- Lemma 3 for a finite family of different points of the unit circle. -/
lemma exists_null_of_injective {ι : Type*} [Finite ι] {ζ : ι → ℂ} (hinj : Function.Injective ζ)
    (hζ : ∀ i, ‖ζ i‖ = 1) :
    ∃ Z ⊆ disc, volume Z = 0 ∧ ∀ a ∈ disc \ Z, ∀ i₁ i₂ i₃ i₄ : ι,
      mob (-a) (ζ i₁) * mob (-a) (ζ i₂) = mob (-a) (ζ i₃) * mob (-a) (ζ i₄) →
        (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) := by
  classical
  let bad : ι × ι × ι × ι → Set ℂ := fun q =>
    if (q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1) then ∅ else
      {a | (ζ q.1 + a) * (ζ q.2.1 + a) * ((1 + conj a * ζ q.2.2.1) * (1 + conj a * ζ q.2.2.2)) =
        (ζ q.2.2.1 + a) * (ζ q.2.2.2 + a) * ((1 + conj a * ζ q.1) * (1 + conj a * ζ q.2.1))}
  refine ⟨disc ∩ ⋃ q, bad q, Set.inter_subset_left, ?_, ?_⟩
  · refine measure_mono_null Set.inter_subset_right (measure_iUnion_null fun q => ?_)
    by_cases h : (q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1)
    · simp [bad, h]
    · simp only [bad, h, ite_false]
      refine volume_relation fun h' => h ?_
      simpa only [hinj.eq_iff] using h'
  · intro a ha i₁ i₂ i₃ i₄ heq
    by_contra h
    refine ha.2 ⟨ha.1, Set.mem_iUnion.2 ⟨(i₁, i₂, i₃, i₄), ?_⟩⟩
    simp only [bad, h, ite_false, Set.mem_ofPred_eq]
    have hd : ∀ i, 1 + conj a * ζ i ≠ 0 := fun i => by
      simpa using den_ne_zero (neg_mem_disc ha.1) (hζ i).le
    simp only [mob_neg_eq] at heq
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero (hd _) (hd _))
      (mul_ne_zero (hd _) (hd _))] at heq
    exact heq

/-- The point `ζ_ε = exp(i ∑ ε_l λ_l)` for the address `ε` of length `j`. The letter `true` stands
for `1` and the letter `false` for `-1`. -/
def point (lam : ℕ → ℝ) (j : ℕ) (ε : Fin j → Bool) : ℂ :=
  Complex.exp (Complex.I * ((∑ l, (if ε l then 1 else -1) * lam l : ℝ) : ℂ))

lemma norm_point (lam : ℕ → ℝ) (j : ℕ) (ε : Fin j → Bool) : ‖point lam j ε‖ = 1 := by
  rw [point, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- If `λ₁, …, λ_j, π` are linearly independent over `ℚ`, then the points `ζ_ε` are different. -/
theorem point_injective {lam : ℕ → ℝ} {j : ℕ}
    (h : LinearIndependent ℚ fun o : Option (Fin j) => o.elim π fun l => lam l) :
    Function.Injective (point lam j) := by
  intro ε ε' he
  rw [point, point, Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨n, hn⟩ := he
  have h1 : (∑ l, (if ε l then 1 else -1) * lam l : ℝ) =
      ∑ l, (if ε' l then 1 else -1) * lam l + 2 * n * π := by
    have : Complex.I * ((∑ l, (if ε l then 1 else -1) * lam l : ℝ) : ℂ) =
        Complex.I * ((∑ l, (if ε' l then 1 else -1) * lam l + 2 * n * π : ℝ) : ℂ) := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero this
  have h2 := Fintype.linearIndependent_iff.1 h
    (fun o => o.elim (-(2 * n : ℚ)) fun l => (if ε l then 1 else -1) - (if ε' l then 1 else -1)) (by
      rw [Fintype.sum_option]
      simp only [Option.elim, Rat.smul_def]
      push_cast
      have e : ∑ l : Fin j, (((if ε l then (1 : ℚ) else -1 : ℚ) : ℝ) -
          ((if ε' l then (1 : ℚ) else -1 : ℚ) : ℝ)) * lam l =
          (∑ l, (if ε l then 1 else -1) * lam l : ℝ) - ∑ l, (if ε' l then 1 else -1) * lam l := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> push_cast <;> ring
      rw [e, h1]; ring)
  funext l
  have h3 := h2 (some l)
  simp only [Option.elim] at h3
  rcases Bool.eq_false_or_eq_true (ε l) with h4 | h4 <;>
    rcases Bool.eq_false_or_eq_true (ε' l) with h5 | h5 <;> simp [h4, h5] at h3 ⊢; norm_num at h3

/-- **Lemma 3.** If the points `ζ_ε` with `|ε| = j` are different, then outside a set of area `0`
the relation `ξ_{ε¹} ξ_{ε²} = ξ_{ε³} ξ_{ε⁴}` for `ξ_ε = φ_{-a}(ζ_ε)` holds only if the multisets
`{ε¹, ε²}` and `{ε³, ε⁴}` are equal. -/
theorem exists_null_set {lam : ℕ → ℝ} {j : ℕ} (hinj : Function.Injective (point lam j)) :
    ∃ Z ⊆ disc, volume Z = 0 ∧ ∀ a ∈ disc \ Z, ∀ ε₁ ε₂ ε₃ ε₄ : Fin j → Bool,
      mob (-a) (point lam j ε₁) * mob (-a) (point lam j ε₂) =
        mob (-a) (point lam j ε₃) * mob (-a) (point lam j ε₄) →
          ({ε₁, ε₂} : Multiset (Fin j → Bool)) = {ε₃, ε₄} := by
  obtain ⟨Z, h1, h2, h3⟩ := exists_null_of_injective hinj (norm_point lam j)
  refine ⟨Z, h1, h2, fun a ha ε₁ ε₂ ε₃ ε₄ h => ?_⟩
  rcases h3 a ha _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Multiset.pair_comm _ _

end

end TaylorSeriesCentre
