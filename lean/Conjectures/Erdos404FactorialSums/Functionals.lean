import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
# Erdős #404, fixed start: linear functionals with a monic annihilator

Functionals `Λ : ℚ[X] → ℚ` killed by all multiples of a monic polynomial, their Hankel
determinants, and the determinant identity under the shift `Λ' (P) = Λ (X P(X+1))`.
-/

namespace Erdos404FactorialSums

open Polynomial Finset Matrix

/-- `Q` annihilates `Λ`: `Λ` vanishes on every multiple of `Q`. -/
def Annih (Λ : ℚ[X] →ₗ[ℚ] ℚ) (Q : ℚ[X]) : Prop := ∀ P, Λ (Q * P) = 0

theorem lin_monomial (Λ : ℚ[X] →ₗ[ℚ] ℚ) (h : ℕ) (c : ℚ) (S : ℚ[X]) :
    Λ (monomial h c * S) = c * Λ (X ^ h * S) := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem lin_sum_C (Λ : ℚ[X] →ₗ[ℚ] ℚ) {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ℚ[X]) :
    ∑ i ∈ s, f i * Λ (g i) = Λ (∑ i ∈ s, C (f i) * g i) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- If `Λ` vanishes on `X^k * Q` for `k ≤ e`, it vanishes on `S * Q` for `deg S ≤ e`. -/
theorem vanish_mul {ℓ : ℚ[X] →ₗ[ℚ] ℚ} {Q : ℚ[X]} {e : ℕ} (hℓ : ∀ h ≤ e, ℓ (X ^ h * Q) = 0)
    (S : ℚ[X]) (hS : S.natDegree ≤ e) : ℓ (S * Q) = 0 := by
  rw [as_sum_range' S (e + 1) (by omega), Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun h hh => ?_
  rw [lin_monomial, hℓ h (by simp at hh; omega), mul_zero]

/-- Two functionals agreeing on `X^k`, `k ≤ N`, agree on polynomials of degree `≤ N`. -/
theorem eq_on_natDegree_le {Λ ℓ : ℚ[X] →ₗ[ℚ] ℚ} {N : ℕ} (h : ∀ k ≤ N, Λ (X ^ k) = ℓ (X ^ k))
    (P : ℚ[X]) (hP : P.natDegree ≤ N) : Λ P = ℓ P := by
  rw [as_sum_range' P (N + 1) (by omega), map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := lin_monomial Λ k (P.coeff k) 1
  have h2 := lin_monomial ℓ k (P.coeff k) 1
  simp only [mul_one] at this h2
  rw [this, h2, h k (by simp at hk; omega)]

theorem eq_zero_of_annih {Λ : ℚ[X] →ₗ[ℚ] ℚ} {Q : ℚ[X]} (hQ : Q.Monic) (hA : Annih Λ Q)
    (h0 : ∀ h < Q.natDegree, Λ (X ^ h) = 0) (P : ℚ[X]) : Λ P = 0 := by
  by_cases h1 : Q = 1
  · have := hA P; rwa [h1, one_mul] at this
  rw [← modByMonic_add_div P Q, map_add, hA, add_zero]
  have hlt := natDegree_modByMonic_lt P hQ h1
  rw [as_sum_range' _ _ hlt, map_sum]
  refine Finset.sum_eq_zero fun h hh => ?_
  have := lin_monomial Λ h ((P %ₘ Q).coeff h) 1
  simp only [mul_one] at this
  rw [this, h0 h (mem_range.mp hh), mul_zero]

theorem eq_of_annih {Λ₁ Λ₂ : ℚ[X] →ₗ[ℚ] ℚ} {Q₁ Q₂ : ℚ[X]} {d : ℕ} (h1 : Q₁.Monic)
    (h2 : Q₂.Monic) (hd1 : Q₁.natDegree ≤ d) (hd2 : Q₂.natDegree ≤ d) (hA1 : Annih Λ₁ Q₁)
    (hA2 : Annih Λ₂ Q₂) (hag : ∀ k < 2 * d, Λ₁ (X ^ k) = Λ₂ (X ^ k)) : Λ₁ = Λ₂ := by
  have key := eq_zero_of_annih (Λ := Λ₁ - Λ₂) (h1.mul h2) ?_ ?_
  · exact LinearMap.ext fun P => sub_eq_zero.mp (key P)
  · intro P
    simp only [LinearMap.sub_apply]
    have e1 : Q₁ * Q₂ * P = Q₁ * (Q₂ * P) := by ring
    have e2 : Q₁ * Q₂ * P = Q₂ * (Q₁ * P) := by ring
    rw [e1, hA1, ← e1, e2, hA2, sub_zero]
  · intro h hh
    rw [h1.natDegree_mul h2] at hh
    simp only [LinearMap.sub_apply]
    rw [hag h (by omega), sub_self]

/-- Extension of finite moment data along a monic recurrence. -/
theorem exists_ext (ℓ : ℚ[X] →ₗ[ℚ] ℚ) (Q : ℚ[X]) (hQ : Q.Monic) (e : ℕ)
    (hℓ : ∀ h ≤ e, ℓ (X ^ h * Q) = 0) :
    ∃ Λ : ℚ[X] →ₗ[ℚ] ℚ, Annih Λ Q ∧ ∀ P : ℚ[X], P.natDegree ≤ e + Q.natDegree → Λ P = ℓ P := by
  refine ⟨ℓ ∘ₗ modByMonicHom Q, ?_, ?_⟩
  · intro P
    simp only [LinearMap.comp_apply, modByMonicHom_apply]
    rw [(modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q P), map_zero]
  · intro P hP
    simp only [LinearMap.comp_apply, modByMonicHom_apply]
    conv_rhs => rw [← modByMonic_add_div P Q]
    rw [map_add, mul_comm, vanish_mul hℓ, add_zero]
    rw [natDegree_divByMonic P hQ]; omega

theorem monic_normalize (A : ℚ[X]) (hA : A ≠ 0) :
    (C A.leadingCoeff⁻¹ * A).Monic ∧ (C A.leadingCoeff⁻¹ * A).natDegree = A.natDegree := by
  have hl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
  refine ⟨monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hl), ?_⟩
  rw [natDegree_C_mul (inv_ne_zero hl)]

theorem annih_smul {Λ : ℚ[X] →ₗ[ℚ] ℚ} {A : ℚ[X]} (hA : Annih Λ A) (c : ℚ) : Annih Λ (C c * A) := by
  intro P; rw [mul_assoc, ← smul_eq_C_mul, map_smul, hA, smul_zero]

/-! ### Minimal annihilating degree -/

open Classical in
/-- The least degree of a monic annihilator (zero if there is none). -/
noncomputable def rdeg (Λ : ℚ[X] →ₗ[ℚ] ℚ) : ℕ :=
  if h : ∃ r, ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree = r ∧ Annih Λ Q then Nat.find h else 0

section rdeg
variable {Λ : ℚ[X] →ₗ[ℚ] ℚ} (hE : ∃ Q : ℚ[X], Q.Monic ∧ Annih Λ Q)
include hE

theorem rdeg_exists_aux : ∃ r, ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree = r ∧ Annih Λ Q := by
  obtain ⟨Q, h1, h2⟩ := hE; exact ⟨_, Q, h1, rfl, h2⟩

theorem rdeg_spec : ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree = rdeg Λ ∧ Annih Λ Q := by
  classical
  have := Nat.find_spec (rdeg_exists_aux hE)
  rw [rdeg, dite_eq_left (rdeg_exists_aux hE)]
  convert this

theorem rdeg_le {Q : ℚ[X]} (hQ : Q.Monic) (hA : Annih Λ Q) : rdeg Λ ≤ Q.natDegree := by
  classical
  rw [rdeg, dite_eq_left (rdeg_exists_aux hE)]
  exact Nat.find_min' _ ⟨Q, hQ, rfl, hA⟩

theorem rdeg_le_of_ne_zero {A : ℚ[X]} (hA0 : A ≠ 0) (hA : Annih Λ A) : rdeg Λ ≤ A.natDegree := by
  obtain ⟨h1, h2⟩ := monic_normalize A hA0
  rw [← h2]; exact rdeg_le hE h1 (annih_smul hA _)

end rdeg

/-! ### Hankel matrices -/

/-- The `r × r` Hankel matrix of moments. -/
noncomputable def hank (Λ : ℚ[X] →ₗ[ℚ] ℚ) (r : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun h j => Λ (X ^ ((h : ℕ) + (j : ℕ)))

theorem det_hank_ne_zero {Λ : ℚ[X] →ₗ[ℚ] ℚ} (hE : ∃ Q : ℚ[X], Q.Monic ∧ Annih Λ Q) :
    (hank Λ (rdeg Λ)).det ≠ 0 := by
  intro hdet
  obtain ⟨Q, hQm, hQd, hQA⟩ := rdeg_spec hE
  set r := rdeg Λ with hr
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set A : ℚ[X] := ∑ j : Fin r, C (v j) * X ^ (j : ℕ) with hAdef
  have hcoeff : ∀ j : Fin r, A.coeff j = v j := by
    intro j
    rw [hAdef, finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow, ite_eq_right]; exact fun h => hb (Fin.ext h.symm)
    · simp
  have hA0 : A ≠ 0 := by
    intro h0; apply hv; funext j; rw [← hcoeff j, h0]; simp
  have hdeg : A.natDegree < r := by
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · exfalso; apply hv; funext j; exact absurd j.2 (by omega)
      · exact h
    have : A.natDegree ≤ r - 1 := by
      rw [hAdef]
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.2; omega
    omega
  have hvan : ∀ h < r, Λ (A * X ^ h) = 0 := by
    intro h hh
    have := congrFun hmul ⟨h, hh⟩
    simp only [Matrix.mulVec, dotProduct, hank, Matrix.of_apply, Pi.zero_apply] at this
    rw [hAdef, Finset.sum_mul, map_sum, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← pow_add, mul_comm, add_comm]
  have hAnn : Annih Λ A := by
    intro P
    have := eq_zero_of_annih (Λ := Λ ∘ₗ LinearMap.mulLeft ℚ A) hQm ?_ ?_ P
    · simpa using this
    · intro P'
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [mul_left_comm, hQA]
    · intro h hh
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      exact hvan h (by omega)
  have := rdeg_le_of_ne_zero hE hA0 hAnn
  omega

/-! ### The shift -/

theorem annih_shift {Λ Λ' : ℚ[X] →ₗ[ℚ] ℚ} (hsh : ∀ P, Λ' P = Λ (X * P.comp (X + 1)))
    {Q : ℚ[X]} (hA : Annih Λ Q) : Annih Λ' (Q.comp (X - C 1)) := by
  intro P
  rw [hsh, mul_comp, comp_assoc]
  have : (X - C (1 : ℚ)).comp (X + 1) = X := by simp
  rw [this, comp_X, mul_left_comm, hA]

theorem comp_shift_comp (Q : ℚ[X]) (j : ℕ) :
    (Q.comp (X - C (j : ℚ))).comp (X - C 1) = Q.comp (X - C ((j + 1 : ℕ) : ℚ)) := by
  rw [comp_assoc]; congr 1; simp; ring

theorem natDegree_comp_shift (Q : ℚ[X]) (c : ℚ) : (Q.comp (X - C c)).natDegree = Q.natDegree := by
  rw [natDegree_comp, natDegree_X_sub_C, mul_one]

/-- The binomial change of basis. -/
def binM (r : ℕ) : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun h a => ((h : ℕ).choose a : ℚ)

/-- The shifted Hankel matrix. -/
noncomputable def hank1 (Λ : ℚ[X] →ₗ[ℚ] ℚ) (r : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun h j => Λ (X ^ ((h : ℕ) + (j : ℕ) + 1))

/-- Companion matrix of multiplication by `X` modulo `Q`. -/
noncomputable def compM (Q : ℚ[X]) (r : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun a b => if (b : ℕ) + 1 < r then (if (a : ℕ) = (b : ℕ) + 1 then 1 else 0)
    else -Q.coeff a

theorem sum_binM (r : ℕ) (h : Fin r) :
    ∑ a : Fin r, C (binM r h a) * X ^ (a : ℕ) = (X + 1) ^ (h : ℕ) := by
  rw [add_pow]
  simp only [one_pow, mul_one, binM, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun a => C (((h : ℕ).choose a : ℕ) : ℚ) * X ^ a) r]
  symm
  rw [← Finset.sum_subset (s₁ := range ((h : ℕ) + 1)) (s₂ := range r)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← C_eq_natCast, mul_comm]
  · intro a ha; simp at ha ⊢; have := h.2; omega
  · intro a _ ha
    simp at ha
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem det_binM (r : ℕ) : (binM r).det = 1 := by
  rw [det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun h _ => ?_
    simp [binM]
  · intro i j hij
    simp only [binM, Matrix.of_apply]
    rw [Nat.choose_eq_zero_of_lt]; · simp
    exact hij

theorem hank_shift_eq {Λ Λ' : ℚ[X] →ₗ[ℚ] ℚ} (hsh : ∀ P, Λ' P = Λ (X * P.comp (X + 1))) (r : ℕ) :
    hank Λ' r = binM r * hank1 Λ r * (binM r)ᵀ := by
  ext h j
  simp only [hank, hank1, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, hsh]
  have inner : ∀ b : Fin r, ∑ a : Fin r, binM r h a * Λ (X ^ ((a : ℕ) + (b : ℕ) + 1)) =
      Λ ((X + 1) ^ (h : ℕ) * (X * X ^ (b : ℕ))) := by
    intro b
    rw [lin_sum_C, ← sum_binM, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc]; congr 1; ring
  simp_rw [inner]
  have : ∀ b : Fin r, Λ ((X + 1) ^ (h : ℕ) * (X * X ^ (b : ℕ))) * binM r j b =
      binM r j b * Λ ((X + 1) ^ (h : ℕ) * X * X ^ (b : ℕ)) := by
    intro b; rw [mul_comm]; congr 2; ring
  simp_rw [this]
  rw [lin_sum_C]
  have e2 : ∑ b : Fin r, C (binM r j b) * ((X + 1) ^ (h : ℕ) * X * X ^ (b : ℕ)) =
      (X + 1) ^ (h : ℕ) * X * ∑ b : Fin r, C (binM r j b) * X ^ (b : ℕ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  rw [e2, sum_binM]
  congr 1
  rw [pow_add, mul_comp, X_pow_comp, X_pow_comp]; ring

theorem hank1_eq {Λ : ℚ[X] →ₗ[ℚ] ℚ} {Q : ℚ[X]} (hQ : Q.Monic) (hA : Annih Λ Q) {r : ℕ}
    (hr : Q.natDegree = r) : hank1 Λ r = hank Λ r * compM Q r := by
  ext h b
  simp only [hank, hank1, compM, Matrix.mul_apply, Matrix.of_apply]
  by_cases hb : (b : ℕ) + 1 < r
  · simp only [hb, ite_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨(b : ℕ) + 1, hb⟩]
    · simp; ring_nf
    · intro a _ ha; rw [ite_eq_right]; intro h'; exact ha (Fin.ext h')
    · simp
  · simp only [hb, ite_false, mul_neg]
    have hbr : (b : ℕ) + 1 = r := by have := b.2; omega
    have h0 := hA (X ^ (h : ℕ))
    rw [hQ.as_sum, hr] at h0
    rw [add_mul, map_add, Finset.sum_mul, map_sum] at h0
    have h0' : Λ (X ^ ((h : ℕ) + r)) + ∑ a ∈ range r, Q.coeff a * Λ (X ^ ((h : ℕ) + a)) = 0 := by
      rw [← h0]; congr 1
      · rw [← pow_add, add_comm]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← pow_add, add_comm a]
    rw [Finset.sum_neg_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun a => Λ (X ^ ((h : ℕ) + a)) * Q.coeff a) r]
    rw [add_assoc, hbr]
    have : ∑ a ∈ range r, Λ (X ^ ((h : ℕ) + a)) * Q.coeff a =
        ∑ a ∈ range r, Q.coeff a * Λ (X ^ ((h : ℕ) + a)) :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [this]; linarith

theorem det_compM (Q : ℚ[X]) (n : ℕ) : (compM Q (n + 1)).det = (-1) ^ (n + 1) * Q.coeff 0 := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last n)]
  · have hsub : (compM Q (n + 1)).submatrix Fin.succ (Fin.last n).succAbove = 1 := by
      ext i j
      rw [Fin.succAbove_last]
      simp only [compM, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc,
        Matrix.one_apply]
      rw [ite_eq_left (by omega)]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right, ite_eq_right hij]; intro h; exact hij (Fin.ext (by omega))
    rw [hsub, det_one]
    simp [compM, pow_succ]
  · intro j _ hj
    have : (j : ℕ) + 1 < n + 1 := by
      have := j.2
      have : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
      omega
    simp [compM]; intro h; omega
  · simp

theorem det_hank_shift {Λ Λ' : ℚ[X] →ₗ[ℚ] ℚ} (hsh : ∀ P, Λ' P = Λ (X * P.comp (X + 1)))
    {Q : ℚ[X]} (hQ : Q.Monic) (hA : Annih Λ Q) {r : ℕ} (hr : Q.natDegree = r) (hr1 : 1 ≤ r) :
    (hank Λ' r).det = (-1) ^ r * Q.eval 0 * (hank Λ r).det := by
  rw [hank_shift_eq hsh, det_mul, det_mul, det_transpose, det_binM, hank1_eq hQ hA hr, det_mul]
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [det_compM, coeff_zero_eq_eval_zero]; ring

end Erdos404FactorialSums
