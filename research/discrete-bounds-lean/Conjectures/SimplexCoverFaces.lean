import Conjectures.SimplexCoverDefs

open Set Finset Metric
open scoped RealInnerProductSpace BigOperators

namespace SimplexSphereCover

/-! # Face vectors in the centered hyperplane -/

/-- The hyperplane `H = {x ∈ ℝ^{n+1} | ∑ i, x i = 0}`. -/
def simplexHyperplane (n : ℕ) : Submodule ℝ (Euc (n + 1)) where
  carrier := {x | ∑ i : Fin (n + 1), x i = 0}
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy
    simp [Finset.sum_add_distrib, hx, hy]
  zero_mem' := by simp
  smul_mem' c x hx := by
    change ∑ j, x j = 0 at hx
    simp [← Finset.mul_sum, hx]

/-- Face vector `v_A = 1_A - (|A|/(n+1)) 1` in `ℝ^{n+1}`. -/
noncomputable def vVec (n : ℕ) (A : Finset (Fin (n + 1))) : Euc (n + 1) :=
  WithLp.toLp 2 fun j => (if j ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / ((n + 1 : ℕ) : ℝ)

lemma vVec_apply (n : ℕ) (A : Finset (Fin (n + 1))) (j : Fin (n + 1)) :
    vVec n A j = (if j ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / ((n + 1 : ℕ) : ℝ) := rfl

lemma vVec_mem_hyperplane (n : ℕ) (A : Finset (Fin (n + 1))) :
    vVec n A ∈ simplexHyperplane n := by
  change ∑ j : Fin (n + 1), vVec n A j = 0
  simp only [vVec_apply, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN]
  ring

lemma vVec_inner (n : ℕ) (A B : Finset (Fin (n + 1))) :
    ⟪vVec n A, vVec n B⟫ =
      ((A ∩ B).card : ℝ) - (A.card : ℝ) * (B.card : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vVec_apply]
  have hsum : ∀ j : Fin (n + 1),
      ((if j ∈ B then (1 : ℝ) else 0) - (B.card : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      ((if j ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      (if j ∈ A ∩ B then (1 : ℝ) else 0)
      - ((A.card : ℝ) / ((n + 1 : ℕ) : ℝ)) * (if j ∈ B then 1 else 0)
      - ((B.card : ℝ) / ((n + 1 : ℕ) : ℝ)) * (if j ∈ A then 1 else 0)
      + (A.card : ℝ) * (B.card : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro j
    by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp [hA, hB] <;> field_simp <;> ring
  simp_rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN]
  ring

lemma vVec_norm_sq (n : ℕ) (A : Finset (Fin (n + 1))) :
    ‖vVec n A‖ ^ 2 = (A.card : ℝ) * (((n + 1 : ℕ) : ℝ) - (A.card : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, vVec_inner, Finset.inter_self]
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN]

lemma vVec_inner_disjoint (n : ℕ) {A B : Finset (Fin (n + 1))} (hAB : Disjoint A B) :
    ⟪vVec n A, vVec n B⟫ = -((A.card : ℝ) * (B.card : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
  rw [vVec_inner, Finset.disjoint_iff_inter_eq_empty.mp hAB]
  simp [neg_div]

/-- Normalized face centre `u_A = v_A / ‖v_A‖`. -/
noncomputable def uVec (n : ℕ) (A : Finset (Fin (n + 1))) : Euc (n + 1) :=
  ‖vVec n A‖⁻¹ • vVec n A

lemma vVec_norm_pos {n : ℕ} {A : Finset (Fin (n + 1))}
    (hA0 : 0 < A.card) (hAN : A.card < n + 1) : 0 < ‖vVec n A‖ := by
  have hsq : 0 < ‖vVec n A‖ ^ 2 := by
    rw [vVec_norm_sq]
    have h1 : (0 : ℝ) < A.card := by exact_mod_cast hA0
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - A.card := by
      have : (A.card : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hAN
      linarith
    positivity
  nlinarith [norm_nonneg (vVec n A)]

lemma uVec_norm {n : ℕ} {A : Finset (Fin (n + 1))}
    (hA0 : 0 < A.card) (hAN : A.card < n + 1) : ‖uVec n A‖ = 1 := by
  have hpos := vVec_norm_pos hA0 hAN
  rw [uVec, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

lemma uVec_inner_disjoint {n : ℕ} {A B : Finset (Fin (n + 1))}
    (hA0 : 0 < A.card) (hAN : A.card < n + 1)
    (hB0 : 0 < B.card) (hBN : B.card < n + 1)
    (hAB : Disjoint A B) :
    ⟪uVec n A, uVec n B⟫ =
      -Real.sqrt (((A.card : ℝ) * (B.card : ℝ)) /
        ((((n + 1 : ℕ) : ℝ) - A.card) * (((n + 1 : ℕ) : ℝ) - B.card))) := by
  have hAp := vVec_norm_pos hA0 hAN
  have hBp := vVec_norm_pos hB0 hBN
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hA1 : (0 : ℝ) < A.card := by exact_mod_cast hA0
  have hB1 : (0 : ℝ) < B.card := by exact_mod_cast hB0
  have hA2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - A.card := by
    have : (A.card : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hAN
    linarith
  have hB2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - B.card := by
    have : (B.card : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hBN
    linarith
  rw [uVec, uVec, inner_smul_left, inner_smul_right, conj_trivial, vVec_inner_disjoint n hAB]
  have hprod : ‖vVec n A‖ * ‖vVec n B‖ =
      Real.sqrt ((A.card : ℝ) * (((n + 1 : ℕ) : ℝ) - A.card) *
        (B.card : ℝ) * (((n + 1 : ℕ) : ℝ) - B.card)) / ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq hAp.le, ← Real.sqrt_sq hBp.le, vVec_norm_sq, vVec_norm_sq,
      ← Real.sqrt_mul (by positivity)]
    have heq :
        ((A.card : ℝ) * (((n + 1 : ℕ) : ℝ) - A.card) / ((n + 1 : ℕ) : ℝ)) *
        ((B.card : ℝ) * (((n + 1 : ℕ) : ℝ) - B.card) / ((n + 1 : ℕ) : ℝ)) =
        ((A.card : ℝ) * (((n + 1 : ℕ) : ℝ) - A.card) *
          (B.card : ℝ) * (((n + 1 : ℕ) : ℝ) - B.card)) / (((n + 1 : ℕ) : ℝ) ^ 2) := by ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hN.le]
  have hnorm : ‖vVec n A‖⁻¹ * (‖vVec n B‖⁻¹ * (-(A.card * B.card) / (n + 1 : ℕ))) =
      -((A.card : ℝ) * (B.card : ℝ) / ((n + 1 : ℕ) : ℝ)) / (‖vVec n A‖ * ‖vVec n B‖) := by
    field_simp [hAp.ne', hBp.ne', hN.ne']
  rw [hnorm, hprod]
  have hrhs :
      -((A.card : ℝ) * (B.card : ℝ) / ((n + 1 : ℕ) : ℝ)) /
        (Real.sqrt ((A.card : ℝ) * (((n + 1 : ℕ) : ℝ) - A.card) *
          (B.card : ℝ) * (((n + 1 : ℕ) : ℝ) - B.card)) / ((n + 1 : ℕ) : ℝ)) =
      -((A.card : ℝ) * (B.card : ℝ)) /
        Real.sqrt ((A.card : ℝ) * (((n + 1 : ℕ) : ℝ) - A.card) *
          (B.card : ℝ) * (((n + 1 : ℕ) : ℝ) - B.card)) := by
    field_simp [hN.ne']
  rw [hrhs]
  rw [neg_div, neg_inj]
  have hsq_eq :
      ((A.card : ℝ) * (B.card : ℝ) /
        Real.sqrt ((A.card : ℝ) * (((n + 1 : ℕ) : ℝ) - A.card) *
          (B.card : ℝ) * (((n + 1 : ℕ) : ℝ) - B.card))) ^ 2 =
      ((A.card : ℝ) * (B.card : ℝ)) /
        ((((n + 1 : ℕ) : ℝ) - A.card) * (((n + 1 : ℕ) : ℝ) - B.card)) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hA1.ne', hB1.ne', hA2.ne', hB2.ne']
  rw [← hsq_eq, Real.sqrt_sq (by positivity)]

/-- The `i`-th regular-simplex Voronoi cell on the unit sphere in `H = 1^⊥ ⊂ ℝ^{n+1}`. -/
def simplexCell (n : ℕ) (i : Fin (n + 1)) : Set (Euc (n + 1)) :=
  {x | x ∈ simplexHyperplane n ∧ ‖x‖ = 1 ∧ ∀ j : Fin (n + 1), x i ≤ x j}

lemma simplexCells_cover (n : ℕ) :
    {x : Euc (n + 1) | x ∈ simplexHyperplane n ∧ ‖x‖ = 1} ⊆ ⋃ i, simplexCell n i := by
  intro x ⟨hxH, hx1⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j : Fin (n + 1) => x j)
    Finset.univ_nonempty
  exact mem_iUnion.mpr ⟨i, hxH, hx1, fun j => hi j (Finset.mem_univ j)⟩

lemma uVec_mem_simplexCell {n : ℕ} {i : Fin (n + 1)} {A : Finset (Fin (n + 1))}
    (hi : i ∉ A) (hA0 : 0 < A.card) (hAN : A.card < n + 1) :
    uVec n A ∈ simplexCell n i := by
  have hpos := vVec_norm_pos hA0 hAN
  refine ⟨?_, uVec_norm hA0 hAN, ?_⟩
  · exact (simplexHyperplane n).smul_mem _ (vVec_mem_hyperplane n A)
  · intro j
    simp only [uVec, PiLp.smul_apply, smul_eq_mul, vVec_apply, hi, ↓reduceIte]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
    split_ifs <;> linarith

/-- Balanced disjoint pairs in `I \ {i}` attain distance `D_n` inside `simplexCell n i`. -/
theorem uVec_dist_balanced {n : ℕ} (hn : 2 ≤ n) {i : Fin (n + 1)}
    {A B : Finset (Fin (n + 1))} (_hiA : i ∉ A) (_hiB : i ∉ B)
    (hAB : Disjoint A B) (hAc : A.card = rHalf n) (hBc : B.card = sHalf n) :
    dist (uVec n A) (uVec n B) = simplexDiam n := by
  have hr : 0 < rHalf n := rHalf_pos hn
  have hs : 0 < sHalf n := sHalf_pos hn
  have hrs : rHalf n + sHalf n = n := rHalf_add_sHalf n
  have hA0 : 0 < A.card := hAc ▸ hr
  have hB0 : 0 < B.card := hBc ▸ hs
  have hAN : A.card < n + 1 := by omega
  have hBN : B.card < n + 1 := by omega
  have huA : ‖uVec n A‖ = 1 := uVec_norm hA0 hAN
  have huB : ‖uVec n B‖ = 1 := uVec_norm hB0 hBN
  have hinner : ⟪uVec n A, uVec n B⟫ = -lam n := by
    rw [uVec_inner_disjoint hA0 hAN hB0 hBN hAB]
    unfold lam
    congr 2
    rw [hAc, hBc]
    have h1 : ((n + 1 : ℕ) : ℝ) - (rHalf n : ℝ) = ((sHalf n + 1 : ℕ) : ℝ) := by
      have : n + 1 = rHalf n + (sHalf n + 1) := by omega
      push_cast [this]; ring
    have h2 : ((n + 1 : ℕ) : ℝ) - (sHalf n : ℝ) = ((rHalf n + 1 : ℕ) : ℝ) := by
      have : n + 1 = sHalf n + (rHalf n + 1) := by omega
      push_cast [this]; ring
    rw [h1, h2]
    push_cast
    ring
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, huA, huB, hinner]
  unfold simplexDiam
  congr 1
  ring

/-- Algebraic bound on balanced products: for `a + b ≤ n` including zero sizes,
`ab / ((n+1-a)(n+1-b)) ≤ rs / ((r+1)(s+1))`. -/
lemma balanced_ratio_le {n a b : ℕ} (hab : a + b ≤ n) :
    ((a * b : ℕ) : ℝ) / ((((n + 1 : ℕ) : ℝ) - a) * (((n + 1 : ℕ) : ℝ) - b)) ≤
      ((rHalf n * sHalf n : ℕ) : ℝ) / (((rHalf n + 1) * (sHalf n + 1) : ℕ) : ℝ) := by
  have hna : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - a := by
    have : a < n + 1 := by omega
    have : (a : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hnb : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - b := by
    have : b < n + 1 := by omega
    have : (b : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  rw [div_le_div_iff₀ (mul_pos hna hnb) (by positivity)]

  have hrs := rHalf_add_sHalf n
  have pair {c e : ℕ} (hs : c + e ≤ n) (h : c ≤ rHalf n) :
      c * e ≤ rHalf n * sHalf n := by
    have h' : c ≤ sHalf n := h.trans (rHalf_le_sHalf n)
    have step := Nat.mul_le_mul_left c (show c + e ≤ rHalf n + sHalf n by omega)
    have aux : (0 : ℤ) ≤ ((rHalf n : ℤ)-c) * ((sHalf n : ℤ)-c) :=
      mul_nonneg (by omega) (by omega)
    zify at step ⊢
    linarith
  have prod : a*b ≤ rHalf n * sHalf n := by
    by_cases h : a ≤ rHalf n
    · exact pair hab h
    · rw [mul_comm]
      exact pair (by omega) (by unfold rHalf at *; omega)
  have sum' : (rHalf n : ℝ) + sHalf n = n := by exact_mod_cast hrs
  have sumab : (a : ℝ) + b ≤ n := by exact_mod_cast hab
  have prod' : (a : ℝ)*b ≤ (rHalf n : ℝ) * sHalf n := by exact_mod_cast prod
  have N : 0 ≤ (n : ℝ) + 1 := by positivity
  have first := mul_le_mul_of_nonneg_right prod' N
  have second := mul_le_mul_of_nonneg_left sumab
    (show 0 ≤ (rHalf n : ℝ) * sHalf n * ((n : ℝ)+1) by positivity)
  push_cast
  linarith only [first, second, congrArg (fun z : ℝ ↦ (a : ℝ)*b*z) sum']

end SimplexSphereCover
