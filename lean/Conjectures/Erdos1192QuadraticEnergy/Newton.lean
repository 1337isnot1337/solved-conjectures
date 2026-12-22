import Conjectures.Erdos1192QuadraticEnergy.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic

/-!
# Moments of degree at most `r` determine an `r`-tuple up to order

If two `r`-tuples of points of `F^d` have the same sums of all monomials of degree at most `r`
and `1, …, r` are nonzero in `F`, then every point of the second tuple occurs in the first.
The proof applies Newton's identities to the linear forms `z ↦ z · xᵢ` in the polynomial ring.
-/

namespace Erdos1192QuadraticEnergy

open Finset MvPolynomial

variable {F : Type*} [Field F] {r d : ℕ}

/-- The moment `∑ᵢ ∏ₜ xᵢ(g t)` of a tuple along a word `g : Fin j → Fin d` (a monomial of
degree `j`). -/
def wMoment (x : Fin r → Fin d → F) {j : ℕ} (g : Fin j → Fin d) : F := ∑ i, ∏ t, x i (g t)

/-- All moments of degree at most `s` of the two tuples agree. -/
def MomentsAgree (s : ℕ) (x y : Fin r → Fin d → F) : Prop :=
  ∀ j ≤ s, ∀ g : Fin j → Fin d, wMoment x g = wMoment y g

/-- The linear form `z ↦ ∑ₐ v_a z_a` as a polynomial. -/
noncomputable def lin (v : Fin d → F) : MvPolynomial (Fin d) F := ∑ a, C (v a) * X a

lemma coeff_lin (v : Fin d → F) (a : Fin d) :
    (lin v).coeff (Finsupp.single a 1) = v a := by
  classical
  simp only [lin, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma lin_injective : Function.Injective (lin (F := F) (d := d)) := by
  intro v w h
  funext a
  rw [← coeff_lin v a, ← coeff_lin w a, h]

lemma sum_lin_pow (x : Fin r → Fin d → F) (j : ℕ) :
    ∑ i, lin (x i) ^ j = ∑ g : Fin j → Fin d, C (wMoment x g) * ∏ t, X (g t) := by
  have h1 : ∀ i, lin (x i) ^ j = ∑ g : Fin j → Fin d, (∏ t, C (x i (g t))) * ∏ t, X (g t) := by
    intro i
    rw [← Fin.prod_const j (lin (x i)), lin, Finset.prod_univ_sum]
    refine Finset.sum_congr (by simp) fun g _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_mul, wMoment, map_sum]
  simp [map_prod]

lemma psum_agree {x y : Fin r → Fin d → F} (h : MomentsAgree r x y) {j : ℕ} (hj : j ≤ r) :
    ∑ i, lin (x i) ^ j = ∑ i, lin (y i) ^ j := by
  rw [sum_lin_pow, sum_lin_pow]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [h j hj g]

lemma aeval_psum' (f : Fin r → MvPolynomial (Fin d) F) (j : ℕ) :
    aeval f (psum (Fin r) F j) = ∑ i, f i ^ j := by
  simp [psum, map_sum]

lemma esymm_agree (hr : ∀ k, 1 ≤ k → k ≤ r → (k : F) ≠ 0) {x y : Fin r → Fin d → F}
    (h : MomentsAgree r x y) : ∀ k ≤ r,
      aeval (fun i => lin (x i)) (esymm (Fin r) F k) =
        aeval (fun i => lin (y i)) (esymm (Fin r) F k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [esymm_zero]
    have N1 := congrArg (aeval fun i => lin (x i)) (mul_esymm_eq_sum (Fin r) F k)
    have N2 := congrArg (aeval fun i => lin (y i)) (mul_esymm_eq_sum (Fin r) F k)
    simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at N1 N2
    have hR : ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1) ^ a.1 * (aeval fun i => lin (x i)) (esymm (Fin r) F a.1) *
            (aeval fun i => lin (x i)) (psum (Fin r) F a.2) =
        ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1) ^ a.1 * (aeval fun i => lin (y i)) (esymm (Fin r) F a.1) *
            (aeval fun i => lin (y i)) (psum (Fin r) F a.2) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega), aeval_psum', aeval_psum', psum_agree h (by omega)]
    rw [hR, ← N2] at N1
    have hk' : ((k : ℕ) : MvPolynomial (Fin d) F) ≠ 0 := by
      rw [← map_natCast (C : F →+* MvPolynomial (Fin d) F), Ne, C_eq_zero]
      exact hr k hk0 hk
    exact mul_left_cancel₀ hk' N1

lemma aeval_esymm_eq (f : Fin r → MvPolynomial (Fin d) F) (k : ℕ) :
    aeval f (esymm (Fin r) F k) = ∑ t ∈ (univ : Finset (Fin r)).powersetCard k, ∏ i ∈ t, f i := by
  simp [esymm, map_sum, map_prod]

lemma prod_agree (hr : ∀ k, 1 ≤ k → k ≤ r → (k : F) ≠ 0) {x y : Fin r → Fin d → F}
    (h : MomentsAgree r x y) :
    ∏ i, (Polynomial.X + Polynomial.C (lin (x i))) =
      ∏ i, (Polynomial.X + Polynomial.C (lin (y i))) := by
  refine Polynomial.ext fun k => ?_
  by_cases hk : k ≤ r
  · have hk' : k ≤ #(univ : Finset (Fin r)) := by simpa using hk
    rw [Finset.prod_X_add_C_coeff _ _ hk', Finset.prod_X_add_C_coeff _ _ hk',
      ← aeval_esymm_eq, ← aeval_esymm_eq]
    exact esymm_agree hr h (#(univ : Finset (Fin r)) - k) (by rw [card_univ, Fintype.card_fin]; omega)
  · have hdeg : ∀ z : Fin r → Fin d → F,
        (∏ i, (Polynomial.X + Polynomial.C (lin (z i)))).natDegree ≤ r := by
      intro z
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg x).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg y).trans_lt (by omega))]

/-- **Moments of degree at most `r` determine the multiset.** -/
theorem mem_of_momentsAgree (hr : ∀ k, 1 ≤ k → k ≤ r → (k : F) ≠ 0)
    {x y : Fin r → Fin d → F} (h : MomentsAgree r x y) : ∀ i, ∃ j, y i = x j := by
  intro i
  have hP := congrArg (Polynomial.eval (-lin (y i))) (prod_agree hr h)
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C] at hP
  have h0 : ∏ j, (-lin (y i) + lin (y j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [h0, Finset.prod_eq_zero_iff] at hP
  obtain ⟨j, _, hj⟩ := hP
  exact ⟨j, lin_injective (by linear_combination -hj)⟩

open scoped Classical in
/-- The number of pairs of `r`-tuples with all moments of degree at most `r` equal is at most
`r^r q^(rd)`. -/
theorem card_momentsAgree_le [Fintype F] (hr : ∀ k, 1 ≤ k → k ≤ r → (k : F) ≠ 0) :
    #{xy : (Fin r → Fin d → F) × (Fin r → Fin d → F) | MomentsAgree r xy.1 xy.2} ≤
      Fintype.card F ^ (r * d) * r ^ r := by
  have hsub : (univ.filter fun xy : (Fin r → Fin d → F) × (Fin r → Fin d → F) =>
      MomentsAgree r xy.1 xy.2) ⊆
      ((univ : Finset (Fin r → Fin d → F)) ×ˢ (univ : Finset (Fin r → Fin r))).image
        fun xg => (xg.1, xg.1 ∘ xg.2) := by
    intro xy hxy
    simp only [mem_filter, mem_univ, true_and] at hxy
    have := mem_of_momentsAgree hr hxy
    choose g hg using this
    simp only [mem_image, mem_product, mem_univ, true_and, Prod.exists]
    refine ⟨xy.1, g, ?_⟩
    ext1
    · rfl
    · funext i; exact (hg i).symm
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp [card_univ, ← pow_mul, mul_comm]

end Erdos1192QuadraticEnergy
