import Conjectures.BukhPrimitiveRelations.Main
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing

/-!
# An example where the exponent two is sharp

For indeterminates `x, y, z` over `ℚ` the set `{x, y, z, 2 (x + y + z) / 7}` has exactly one
primitive linear relation, with coefficients `-2, -2, -2, 7`, and `N(r, L)` has order `r²`.
-/

namespace BukhPrimitiveRelations

open Finset Matrix

/-- A matrix with `k` columns and rank at least `k` has a left inverse. -/
theorem exists_left_inverse {K : Type*} [Field K] {n k : ℕ} {B : Matrix (Fin n) (Fin k) K}
    (h : k ≤ B.rank) : ∃ P : Matrix (Fin k) (Fin n) K, P * B = 1 := by
  have hker : LinearMap.ker B.mulVecLin = ⊥ := by
    have h1 := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at h1
    change B.rank + _ = k at h1
    exact Submodule.finrank_eq_zero.1 (by omega)
  obtain ⟨g, hg⟩ := B.mulVecLin.exists_leftInverse_of_injective hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  rw [← LinearMap.toMatrix'_id, ← hg, LinearMap.toMatrix'_comp]
  congr 1
  exact (LinearMap.toMatrix'_toLin' B).symm

/-- A square matrix of rank `r` can be compressed to the `r × r` identity matrix. -/
theorem exists_mul_mul_eq_one {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ (P : Matrix (Fin A.rank) (Fin n) K) (Q : Matrix (Fin n) (Fin A.rank) K),
      P * A * Q = 1 := by
  classical
  obtain ⟨B, C, hBC⟩ := FacRank.of_rank A
  have hB : A.rank ≤ B.rank := by
    conv_lhs => rw [hBC]
    exact Matrix.rank_mul_le_left _ _
  have hC : A.rank ≤ C.rank := by
    conv_lhs => rw [hBC]
    exact Matrix.rank_mul_le_right _ _
  obtain ⟨P, hP⟩ := exists_left_inverse hB
  obtain ⟨Q, hQ⟩ := exists_left_inverse (B := Cᵀ) (by rwa [Matrix.rank_transpose])
  refine ⟨P, Qᵀ, ?_⟩
  have hQ' : C * Qᵀ = 1 := by
    rw [← Matrix.transpose_transpose C, ← Matrix.transpose_mul, hQ, Matrix.transpose_one]
  calc P * A * Qᵀ = P * (B * C) * Qᵀ := by rw [← hBC]
    _ = (P * B) * (C * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hP, hQ', Matrix.mul_one]

/-- Specialization does not raise the rank. The matrix `M` has entries in a domain `D` that contains
a copy of the field `K`, the map `φ : D → K` is a retraction, and `F` is a field containing `D`. -/
theorem rank_specialize {D F K : Type*} [CommRing D] [Field F] [Field K] {n : ℕ}
    (ψ : K →+* D) (φ : D →+* K) (hφ : ∀ a, φ (ψ a) = a) (ι : D →+* F)
    (hι : Function.Injective ι) (M : Matrix (Fin n) (Fin n) D) :
    (M.map φ).rank ≤ (M.map ι).rank := by
  obtain ⟨P, Q, hPQ⟩ := exists_mul_mul_eq_one (M.map φ)
  let E : Matrix (Fin (M.map φ).rank) (Fin (M.map φ).rank) D := P.map ψ * M * Q.map ψ
  have hEφ : φ.mapMatrix E = 1 := by
    rw [← hPQ]
    simp only [E, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map]
    congr 2 <;> ext <;> simp [hφ]
  have hdet : E.det ≠ 0 := by
    intro h
    have := congrArg φ h
    rw [RingHom.map_det, hEφ, Matrix.det_one, map_zero] at this
    exact one_ne_zero this
  have hrk : (E.map ι).rank = (M.map φ).rank := by
    rw [Matrix.rank_of_det_ne_zero, Fintype.card_fin]
    exact fun h => hdet (hι (((RingHom.map_det ι E).trans h).trans (map_zero ι).symm))
  have hE : E.map ι = (P.map ψ).map ι * M.map ι * (Q.map ψ).map ι := by
    simp only [E, Matrix.map_mul]
  calc (M.map φ).rank = (E.map ι).rank := hrk.symm
    _ ≤ ((P.map ψ).map ι * M.map ι).rank := hE ▸ Matrix.rank_mul_le_left _ _
    _ ≤ (M.map ι).rank := Matrix.rank_mul_le_right _ _

section Example

/-- Polynomials in three indeterminates over `ℚ`. -/
abbrev Poly := MvPolynomial (Fin 3) ℚ

/-- The field of rational functions in three indeterminates over `ℚ`. -/
abbrev Rat3 := FractionRing Poly

/-- The four polynomials `x, y, z, 2 (x + y + z) / 7`. -/
noncomputable def poly : Fin 4 → Poly :=
  ![.X 0, .X 1, .X 2, .C (2 / 7) * (.X 0 + .X 1 + .X 2)]

/-- The same four elements in the field of rational functions. -/
noncomputable def elt (i : Fin 4) : Rat3 := algebraMap Poly Rat3 (poly i)

theorem elt_three : elt 3 = 2 * (elt 0 + elt 1 + elt 2) / 7 := by
  have h : (7 : Rat3) * algebraMap Poly Rat3 (.C (2 / 7)) = 2 := by
    rw [← map_ofNat (algebraMap Poly Rat3) 7, ← map_mul,
      ← map_ofNat (MvPolynomial.C (σ := Fin 3) (R := ℚ)) 7, ← map_mul]
    norm_num
    exact (congrArg _ (map_ofNat MvPolynomial.C 2)).trans (map_ofNat _ 2)
  have h7 : (7 : Rat3) ≠ 0 := by norm_num
  rw [eq_div_iff h7]
  simp only [elt, poly, Matrix.cons_val, map_mul, map_add]
  linear_combination (algebraMap Poly Rat3 (.X 0) + algebraMap Poly Rat3 (.X 1) +
    algebraMap Poly Rat3 (.X 2)) * h

/-- An integer relation between the four elements, read off at the unit vectors. -/
theorem relation_coeffs {a : Fin 4 → ℤ} (h : ∑ i, (a i : Rat3) * elt i = 0) :
    7 * a 0 + 2 * a 3 = 0 ∧ 7 * a 1 + 2 * a 3 = 0 ∧ 7 * a 2 + 2 * a 3 = 0 := by
  have h1 : ∑ i, (a i : Poly) * poly i = 0 := by
    apply IsFractionRing.injective Poly Rat3
    simpa [elt] using h
  have h2 : ∀ v : Fin 3 → ℚ,
      a 0 * v 0 + a 1 * v 1 + a 2 * v 2 + a 3 * (2 / 7 * (v 0 + v 1 + v 2)) = 0 := by
    intro v
    simpa [Fin.sum_univ_four, poly] using congrArg (MvPolynomial.eval v) h1
  have e0 := h2 ![1, 0, 0]
  have e1 := h2 ![0, 1, 0]
  have e2 := h2 ![0, 0, 1]
  simp at e0 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · have : (7 * a 0 + 2 * a 3 : ℚ) = 0 := by linarith
    exact_mod_cast this
  · have : (7 * a 1 + 2 * a 3 : ℚ) = 0 := by linarith
    exact_mod_cast this
  · have : (7 * a 2 + 2 * a 3 : ℚ) = 0 := by linarith
    exact_mod_cast this

theorem elt_injective : Function.Injective elt := by
  intro i j hij
  by_contra hne
  have h := relation_coeffs (a := Pi.single i 1 - Pi.single j 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, hij])
  revert h
  revert i j
  have key : ∀ i j : Fin 4, i ≠ j →
      ¬ (7 * (Pi.single i 1 - Pi.single j 1 : Fin 4 → ℤ) 0 +
          2 * (Pi.single i 1 - Pi.single j 1 : Fin 4 → ℤ) 3 = 0 ∧
        7 * (Pi.single i 1 - Pi.single j 1 : Fin 4 → ℤ) 1 +
          2 * (Pi.single i 1 - Pi.single j 1 : Fin 4 → ℤ) 3 = 0 ∧
        7 * (Pi.single i 1 - Pi.single j 1 : Fin 4 → ℤ) 2 +
          2 * (Pi.single i 1 - Pi.single j 1 : Fin 4 → ℤ) 3 = 0) := by decide
  intro i j _ hne
  exact key i j hne

/-- The set `{x, y, z, 2 (x + y + z) / 7}`. -/
noncomputable def exL : Finset Rat3 := univ.map ⟨elt, elt_injective⟩

theorem mem_exL {t : Rat3} : t ∈ exL ↔
    t = elt 0 ∨ t = elt 1 ∨ t = elt 2 ∨ t = 2 * (elt 0 + elt 1 + elt 2) / 7 := by
  simp [exL, Fin.exists_fin_succ, ← elt_three, eq_comm]

/-- The primitive linear relations of the set are exactly the one with coefficients
`-2, -2, -2, 7`. -/
theorem example_relation_iff (A : Rat3 → ℤ) :
    (∑ t ∈ exL, A t = 1 ∧ ∑ t ∈ exL, (A t : Rat3) * t = 0) ↔
      A (elt 0) = -2 ∧ A (elt 1) = -2 ∧ A (elt 2) = -2 ∧ A (elt 3) = 7 := by
  simp only [exL, Finset.sum_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h1, h0⟩
    obtain ⟨e0, e1, e2⟩ := relation_coeffs (a := fun i => A (elt i)) h0
    rw [Fin.sum_univ_four] at h1
    omega
  · rintro ⟨h0, h1, h2, h3⟩
    simp only [Fin.sum_univ_four, h0, h1, h2, h3]
    refine ⟨by norm_num, ?_⟩
    rw [elt_three]
    push_cast
    ring

theorem example_hasPrimitiveRelation : HasPrimitiveRelation exL := by
  classical
  refine ⟨fun t => if t = elt 3 then 7 else -2, (example_relation_iff _).2 ?_⟩
  simp [elt_injective.eq_iff]

/-- The upper bound for the example. -/
theorem example_upper (r : ℕ) : N r exL ≤ ((r + 1) ^ 2 : ℕ) := by
  classical
  refine N_le fun n M hM hr => ?_
  have hlab : ∀ i j, ∃ l : Fin 4, i ≠ j → M i j = elt l := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · have := hM.2 i j hij
      simp only [exL, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at this
      obtain ⟨l, hl⟩ := this
      exact ⟨l, fun _ => hl.symm⟩
  choose l hl using hlab
  let M₀ : Matrix (Fin n) (Fin n) Poly := Matrix.of fun i j => if i = j then 0 else poly (l i j)
  have hMι : M₀.map (algebraMap Poly Rat3) = M := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [M₀, hM.1]
    · simp [M₀, hij, hl i j hij, elt]
  let φ : Poly →+* ℚ := MvPolynomial.eval ![3 / 2, 1, 1]
  have hrank : (M₀.map φ).rank ≤ r := by
    refine (rank_specialize MvPolynomial.C φ (fun a => MvPolynomial.eval_C a) _
      (IsFractionRing.injective Poly Rat3) M₀).trans ?_
    rw [hMι]; exact hr
  have hval : ∀ k, φ (poly k) ∈ ({1, 3 / 2} : Finset ℚ) := by
    intro k
    fin_cases k <;> simp [φ, poly]; norm_num
  have h := le_pow_card (L := ({1, 3 / 2} : Finset ℚ)) (by norm_num) (M := M₀.map φ)
    ⟨fun i => by simp [M₀], fun i j hij => by simpa [M₀, hij] using hval (l i j)⟩ hrank
  rwa [Finset.card_pair (by norm_num)] at h

/-- `N(r, L)` has order exactly `r²` for `L = {x, y, z, 2 (x + y + z) / 7}`. -/
theorem example_quadratic : ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ,
    (∃ n : ℕ, c * (r : ℝ) ^ 2 ≤ n ∧ (n : ℕ∞) ≤ N r exL) ∧ N r exL ≤ ((r + 1) ^ 2 : ℕ) := by
  obtain ⟨c, hc, h⟩ := quadratic_growth example_hasPrimitiveRelation
  exact ⟨c, hc, fun r => ⟨h r, example_upper r⟩⟩

end Example

end BukhPrimitiveRelations
