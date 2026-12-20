import Conjectures.NormalizedNordhausGaddum.Spectral

/-!
# The normalized Laplacian and its second-smallest eigenvalue

`normLap G = D^{-1/2} (D - A) D^{-1/2}` where `D^{-1/2}` takes the inverse square root of a
zero degree to be zero (Lean's `(√0)⁻¹ = 0`), exactly the convention of the source.
`lambda2 G` is its second-smallest eigenvalue (with multiplicity).
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V]

/-- Degree as a real number. -/
noncomputable def dg (G : SimpleGraph V) (i : V) : ℝ := (G.degree i : ℝ)

/-- `D^{-1/2}`, with the inverse square root of a zero degree equal to zero. -/
noncomputable def invSqrtDeg (G : SimpleGraph V) : Matrix V V ℝ :=
  diagonal (fun i => (√(G.degree i : ℝ))⁻¹)

/-- The normalized Laplacian `D^{-1/2} (D - A) D^{-1/2}`. -/
noncomputable def normLap (G : SimpleGraph V) : Matrix V V ℝ :=
  invSqrtDeg G * G.lapMatrix ℝ * invSqrtDeg G

lemma normLap_isHermitian (G : SimpleGraph V) : (normLap G).IsHermitian := by
  unfold normLap invSqrtDeg
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
    (G.isHermitian_lapMatrix (R := ℝ)).eq]
  simp [Matrix.mul_assoc]

/-- The second-smallest eigenvalue of the normalized Laplacian (zero if `|V| < 2`). -/
noncomputable def lambda2 (G : SimpleGraph V) : ℝ :=
  if h : 2 ≤ Fintype.card V then lam2 (normLap_isHermitian G) h else 0

lemma lambda2_eq (G : SimpleGraph V) (h : 2 ≤ Fintype.card V) :
    lambda2 G = lam2 (normLap_isHermitian G) h := by
  simp [lambda2, h]

/-- Sum of degrees. -/
noncomputable def sdeg (G : SimpleGraph V) : ℝ := ∑ i, dg G i

/-- Adjacency bilinear form. -/
noncomputable def aq (G : SimpleGraph V) (x y : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then x i * y j else 0

lemma dg_nonneg (G : SimpleGraph V) (i : V) : 0 ≤ dg G i := Nat.cast_nonneg _

lemma sqrt_dg_sq (G : SimpleGraph V) (i : V) : √(dg G i) * √(dg G i) = dg G i :=
  Real.mul_self_sqrt (dg_nonneg G i)

lemma dg_ne_zero_of_adj (G : SimpleGraph V) {i j : V} (h : G.Adj i j) : dg G i ≠ 0 := by
  unfold dg
  have : 0 < G.degree i := (G.degree_pos_iff_exists_adj i).mpr ⟨j, h⟩
  exact_mod_cast this.ne'

lemma aq_comm (G : SimpleGraph V) (x y : V → ℝ) : aq G x y = aq G y x := by
  unfold aq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h : G.Adj i j
  · rw [ite_eq_left h, ite_eq_left h.symm]; ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

lemma lap_bilin (G : SimpleGraph V) (z w : V → ℝ) :
    z ⬝ᵥ (G.lapMatrix ℝ *ᵥ w) = ∑ i, dg G i * z i * w i - aq G z w := by
  unfold SimpleGraph.lapMatrix aq dg
  rw [sub_mulVec, dotProduct_sub, SimpleGraph.dotProduct_mulVec_adjMatrix]
  congr 1
  simp only [dotProduct, SimpleGraph.degMatrix_mulVec_apply]
  apply Finset.sum_congr rfl; intro i _; ring

lemma lap_quad_sum (G : SimpleGraph V) (z : V → ℝ) :
    z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) =
      (∑ i : V, ∑ j : V, if G.Adj i j then (z i - z j) ^ 2 else 0) / 2 := by
  rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']

lemma lap_quad_nonneg (G : SimpleGraph V) (z : V → ℝ) :
    0 ≤ z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
  rw [lap_quad_sum]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  split_ifs <;> positivity

lemma lap_quad_congr (G : SimpleGraph V) (z z' : V → ℝ)
    (h : ∀ i, dg G i ≠ 0 → z i = z' i) :
    z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) = z' ⬝ᵥ (G.lapMatrix ℝ *ᵥ z') := by
  rw [lap_quad_sum, lap_quad_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases hij : G.Adj i j
  · rw [ite_eq_left hij, ite_eq_left hij, h i (dg_ne_zero_of_adj G hij),
      h j (dg_ne_zero_of_adj G hij.symm)]
  · rw [ite_eq_right hij, ite_eq_right hij]

lemma normLap_mulVec (G : SimpleGraph V) (x : V → ℝ) :
    normLap G *ᵥ x = fun i => (√(dg G i))⁻¹ *
      (G.lapMatrix ℝ *ᵥ (fun k => (√(dg G k))⁻¹ * x k)) i := by
  unfold normLap invSqrtDeg dg
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  rw [mulVec_diagonal]
  congr 2
  funext k
  rw [mulVec_diagonal]

lemma normLap_quad (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (normLap G *ᵥ x) =
      (fun k => (√(dg G k))⁻¹ * x k) ⬝ᵥ
        (G.lapMatrix ℝ *ᵥ (fun k => (√(dg G k))⁻¹ * x k)) := by
  rw [normLap_mulVec]
  simp only [dotProduct]
  apply Finset.sum_congr rfl; intro i _; ring

lemma normLap_quad_nonneg (G : SimpleGraph V) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (normLap G *ᵥ x) := by
  rw [normLap_quad]; exact lap_quad_nonneg G _

lemma normLap_symm (G : SimpleGraph V) (p q : V → ℝ) :
    p ⬝ᵥ (normLap G *ᵥ q) = q ⬝ᵥ (normLap G *ᵥ p) := by
  have hT : (normLap G)ᵀ = normLap G := by
    have := (normLap_isHermitian G).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this; exact this
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- The vector `D^{1/2} y`. -/
noncomputable def hv (G : SimpleGraph V) (y : V → ℝ) : V → ℝ := fun i => √(dg G i) * y i

lemma inv_sqrt_mul_sqrt (G : SimpleGraph V) (i : V) (h : dg G i ≠ 0) :
    (√(dg G i))⁻¹ * √(dg G i) = 1 := by
  have : 0 < √(dg G i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (dg_nonneg G i) (Ne.symm h))
  field_simp

lemma normLap_quad_hv (G : SimpleGraph V) (y : V → ℝ) :
    hv G y ⬝ᵥ (normLap G *ᵥ hv G y) = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
  rw [normLap_quad]
  apply lap_quad_congr
  intro i hi
  simp only [hv]
  rw [← mul_assoc, inv_sqrt_mul_sqrt G i hi, one_mul]

lemma hv_dot_hv (G : SimpleGraph V) (y z : V → ℝ) :
    hv G y ⬝ᵥ hv G z = ∑ i, dg G i * y i * z i := by
  simp only [hv, dotProduct]
  apply Finset.sum_congr rfl; intro i _
  have := sqrt_dg_sq G i
  calc √(dg G i) * y i * (√(dg G i) * z i) = (√(dg G i) * √(dg G i)) * y i * z i := by ring
    _ = dg G i * y i * z i := by rw [this]

/-- `D^{1/2} 1`. -/
noncomputable def vperron (G : SimpleGraph V) : V → ℝ := fun i => √(dg G i)

lemma vperron_eq (G : SimpleGraph V) : vperron G = hv G 1 := by
  funext i; simp [vperron, hv]

lemma normLap_vperron (G : SimpleGraph V) : normLap G *ᵥ vperron G = 0 := by
  rw [normLap_mulVec]
  funext i
  have hL : (G.lapMatrix ℝ *ᵥ (fun k => (√(dg G k))⁻¹ * vperron G k)) i = 0 := by
    rw [SimpleGraph.lapMatrix_mulVec_apply]
    have hnb : ∀ u ∈ G.neighborFinset i, (√(dg G u))⁻¹ * vperron G u = 1 := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact inv_sqrt_mul_sqrt G u (dg_ne_zero_of_adj G hu.symm)
    rw [Finset.sum_congr rfl hnb]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hi : dg G i = 0
    · have : (G.degree i : ℝ) = 0 := hi
      rw [this]; ring
    · simp only [vperron]; rw [inv_sqrt_mul_sqrt G i hi]; ring
  simp [hL]

lemma vperron_dot (G : SimpleGraph V) : vperron G ⬝ᵥ vperron G = sdeg G := by
  rw [vperron_eq, hv_dot_hv]; simp [sdeg]

lemma normLap_dot_vperron (G : SimpleGraph V) (x : V → ℝ) :
    vperron G ⬝ᵥ (normLap G *ᵥ x) = 0 := by
  rw [normLap_symm, normLap_vperron, dotProduct_zero]

lemma sdeg_pos_of (G : SimpleGraph V) {i : V} (hi : dg G i ≠ 0) : 0 < sdeg G := by
  unfold sdeg
  have h1 : 0 < dg G i := lt_of_le_of_ne (dg_nonneg G i) (Ne.symm hi)
  calc (0:ℝ) < dg G i := h1
    _ ≤ ∑ j, dg G j := Finset.single_le_sum (fun j _ => dg_nonneg G j) (Finset.mem_univ i)

lemma vperron_ne_zero (G : SimpleGraph V) (hs : 0 < sdeg G) : vperron G ≠ 0 := by
  intro h
  have := vperron_dot G
  rw [h, dotProduct_zero] at this
  linarith

/-- **(F1)** The degree-corrected adjacency form is dominated, for every real vector. -/
theorem adj_form_le (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (hs : 0 < sdeg G)
    (y : V → ℝ) :
    aq G y y ≤ (1 - lambda2 G) * (∑ i, dg G i * y i * y i)
      + lambda2 G * (∑ i, dg G i * y i) ^ 2 / sdeg G := by
  rw [lambda2_eq G h2]
  set l := lam2 (normLap_isHermitian G) h2
  set v := vperron G
  set x := hv G y
  set t := (x ⬝ᵥ v) / sdeg G
  set x' := x - t • v
  have hx'v : x' ⬝ᵥ v = 0 := by
    simp only [x', sub_dotProduct, smul_dotProduct, smul_eq_mul, vperron_dot, t, v]
    field_simp; ring
  have hLB := lam2_le_quad_of_orth (normLap_isHermitian G) h2 v 0
    (by rw [normLap_vperron, zero_smul]) (vperron_ne_zero G hs)
    (fun y => by rw [zero_mul]; exact normLap_quad_nonneg G y) x' hx'v
  have hLv : normLap G *ᵥ v = 0 := normLap_vperron G
  have hvL : v ⬝ᵥ (normLap G *ᵥ x) = 0 := normLap_dot_vperron G x
  have hq : x' ⬝ᵥ (normLap G *ᵥ x') = x ⬝ᵥ (normLap G *ᵥ x) := by
    simp only [x', Matrix.mulVec_sub, Matrix.mulVec_smul, hLv, smul_zero, sub_zero,
      sub_dotProduct, smul_dotProduct, smul_eq_mul, hvL]
    ring
  have hn : x' ⬝ᵥ x' = x ⬝ᵥ x - (x ⬝ᵥ v) ^ 2 / sdeg G := by
    simp only [x', sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, vperron_dot, t, v]
    rw [dotProduct_comm v x]
    field_simp; ring
  have hxv : x ⬝ᵥ v = ∑ i, dg G i * y i := by
    simp only [x, v, vperron_eq, hv_dot_hv]; simp
  have hxx : x ⬝ᵥ x = ∑ i, dg G i * y i * y i := hv_dot_hv G y y
  have hxL : x ⬝ᵥ (normLap G *ᵥ x) = ∑ i, dg G i * y i * y i - aq G y y := by
    rw [normLap_quad_hv, lap_bilin]
  rw [hq, hn, hxv, hxx, hxL] at hLB
  have : l * (∑ i, dg G i * y i) ^ 2 / sdeg G = l * ((∑ i, dg G i * y i) ^ 2 / sdeg G) := by
    ring
  rw [this]
  nlinarith

/-- Rayleigh upper bound in `y`-coordinates for a vector `y` with `d · y = 0`. -/
theorem lambda2_le_of_test (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (hs : 0 < sdeg G)
    (y : V → ℝ) (t : ℝ) (ht : 0 ≤ t) (hdy : ∑ i, dg G i * y i = 0)
    (hpos : 0 < ∑ i, dg G i * y i * y i)
    (hR : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) ≤ t * ∑ i, dg G i * y i * y i) :
    lambda2 G ≤ t := by
  rw [lambda2_eq G h2]
  apply lam2_le_of_test (normLap_isHermitian G) h2 (vperron G) (hv G y) t
  · rw [vperron_eq, hv_dot_hv]; simpa using hdy
  · exact normLap_dot_vperron G _
  · rw [vperron_dot]; exact hs
  · rw [hv_dot_hv]; exact hpos
  · rw [normLap_vperron, dotProduct_zero, vperron_dot]; positivity
  · rw [normLap_quad_hv, hv_dot_hv]; exact hR

lemma normLap_single_isolated (G : SimpleGraph V) (i : V) (hi : dg G i = 0) :
    normLap G *ᵥ Pi.single i 1 = 0 := by
  have hz : (fun k => (√(dg G k))⁻¹ * (Pi.single i (1:ℝ) : V → ℝ) k) = 0 := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [hi]
    · simp [hk]
  rw [normLap_mulVec, hz]
  funext k
  simp

/-- `λ₂ ≤ 0` when there is an isolated vertex. -/
theorem lambda2_le_zero_of_isolated (G : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (i : V)
    (hi : dg G i = 0) : lambda2 G ≤ 0 := by
  rw [lambda2_eq G h2]
  have hz := normLap_single_isolated G i hi
  have hei2 : ∀ x : V → ℝ, (Pi.single i (1:ℝ)) ⬝ᵥ (normLap G *ᵥ x) = 0 := by
    intro x
    rw [normLap_symm, hz, dotProduct_zero]
  by_cases hs : 0 < sdeg G
  · apply lam2_le_of_test (normLap_isHermitian G) h2 (Pi.single i 1) (vperron G) 0
    · simp [vperron, hi]
    · exact hei2 _
    · simp
    · rw [vperron_dot]; exact hs
    · rw [hz]; simp
    · rw [normLap_vperron]; simp
  · -- no edges at all: every vertex is isolated
    have hall : ∀ k, dg G k = 0 := by
      intro k
      by_contra hk
      exact hs (sdeg_pos_of G hk)
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [h a, h b])
      omega
    have hzj := normLap_single_isolated G j (hall j)
    apply lam2_le_of_test (normLap_isHermitian G) h2 (Pi.single i 1) (Pi.single j 1) 0
    · simp [Ne.symm hj]
    · exact hei2 _
    · simp
    · simp
    · rw [hz]; simp
    · rw [hzj]; simp

end NormalizedNordhausGaddum
