import Conjectures.NormalizedNordhausGaddum.Rows

/-!
# Near-parallel centered rows

Centered vectors whose projections off `span {1, g}` are relatively small are nearly
parallel (they all lie close to the centered degree line).  Together with the row bound this
is the engine of both density regimes.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

lemma dot_self_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

lemma dot_cs (x y : V → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have e1 : x ⬝ᵥ x = ∑ i, x i ^ 2 := Finset.sum_congr rfl (fun i _ => (pow_two _).symm)
  have e2 : y ⬝ᵥ y = ∑ i, y i ^ 2 := Finset.sum_congr rfl (fun i _ => (pow_two _).symm)
  rw [e1, e2]; exact this

lemma sq_ge_of {W Z a b P : ℝ} (hP : 0 ≤ P) (hab : 0 ≤ a - b) (hb : 0 ≤ b)
    (hW : a ^ 2 * P ≤ W ^ 2) (hZ : Z ^ 2 ≤ b ^ 2 * P) : (a - b) ^ 2 * P ≤ (W + Z) ^ 2 := by
  set M := √P
  have hM : 0 ≤ M := Real.sqrt_nonneg P
  have hM2 : M ^ 2 = P := Real.sq_sqrt hP
  have ha : 0 ≤ a := by linarith
  have h1 : a * M ≤ |W| := by
    have : (a * M) ^ 2 ≤ W ^ 2 := by rw [mul_pow, hM2]; exact hW
    have := sq_le_sq.mp this
    rw [abs_of_nonneg (mul_nonneg ha hM)] at this; exact this
  have h2 : |Z| ≤ b * M := by
    have : Z ^ 2 ≤ (b * M) ^ 2 := by rw [mul_pow, hM2]; exact hZ
    have := sq_le_sq.mp this
    rw [abs_of_nonneg (mul_nonneg hb hM)] at this; exact this
  have h3 : (a - b) * M ≤ |W + Z| := by
    have := abs_add_le (W + Z) (-Z)
    simp only [add_neg_cancel_right, abs_neg] at this
    nlinarith
  have h4 : 0 ≤ (a - b) * M := mul_nonneg hab hM
  have := pow_le_pow_left₀ h4 h3 2
  rw [sq_abs, mul_pow, hM2] at this
  exact this

/-- **Near-parallel lemma.** -/
theorem near_parallel (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (x y : V → ℝ) (hx1 : x ⬝ᵥ 1 = 0) (hy1 : y ⬝ᵥ 1 = 0) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hx : Pr g x ⬝ᵥ Pr g x ≤ η * (x ⬝ᵥ x)) (hy : Pr g y ⬝ᵥ Pr g y ≤ η * (y ⬝ᵥ y)) :
    (1 - 2 * η) ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) ≤ (x ⬝ᵥ y) ^ 2 := by
  set X := Pr g x ⬝ᵥ Pr g x
  set Y := Pr g y ⬝ᵥ Pr g y
  set Z := Pr g x ⬝ᵥ Pr g y
  set G2 := g ⬝ᵥ g
  set p := x ⬝ᵥ g
  set q := y ⬝ᵥ g
  have hxx : x ⬝ᵥ x = p * p / G2 + X := by
    have h1 := Pr_dot_Pr g hg hn x x
    have h2 := Pr_dot g x x
    rw [hx1] at h2
    simp only [X, p, G2]; rw [h1, h2]; ring
  have hyy : y ⬝ᵥ y = q * q / G2 + Y := by
    have h1 := Pr_dot_Pr g hg hn y y
    have h2 := Pr_dot g y y
    rw [hy1] at h2
    simp only [Y, q, G2]; rw [h1, h2]; ring
  have hxy : x ⬝ᵥ y = p * q / G2 + Z := by
    have h1 := Pr_dot_Pr g hg hn x y
    have h2 := Pr_dot g x y
    rw [hx1] at h2
    simp only [Z, p, q, G2]; rw [h1, h2]; ring
  have hG : 0 ≤ G2 := dot_self_nonneg g
  have hA : 0 ≤ p * p / G2 := div_nonneg (mul_self_nonneg _) hG
  have hB : 0 ≤ q * q / G2 := div_nonneg (mul_self_nonneg _) hG
  have hX0 : 0 ≤ X := dot_self_nonneg _
  have hY0 : 0 ≤ Y := dot_self_nonneg _
  have hW2 : (p * q / G2) ^ 2 = (p * p / G2) * (q * q / G2) := by ring
  have hZ2 : Z ^ 2 ≤ X * Y := dot_cs _ _
  have hxx0 : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
  have hyy0 : 0 ≤ y ⬝ᵥ y := dot_self_nonneg y
  have hA' : (1 - η) * (x ⬝ᵥ x) ≤ p * p / G2 := by rw [hxx] at hx ⊢; nlinarith
  have hB' : (1 - η) * (y ⬝ᵥ y) ≤ q * q / G2 := by rw [hyy] at hy ⊢; nlinarith
  have hW : (1 - η) ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) ≤ (p * q / G2) ^ 2 := by
    rw [hW2]
    have h1 : 0 ≤ (1 - η) * (x ⬝ᵥ x) := by nlinarith
    have h2 : 0 ≤ (1 - η) * (y ⬝ᵥ y) := by nlinarith
    calc (1 - η) ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) = ((1 - η) * (x ⬝ᵥ x)) * ((1 - η) * (y ⬝ᵥ y)) := by
          ring
      _ ≤ (p * p / G2) * (q * q / G2) := mul_le_mul hA' hB' h2 hA
  have hZ : Z ^ 2 ≤ η ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
    calc Z ^ 2 ≤ X * Y := hZ2
      _ ≤ (η * (x ⬝ᵥ x)) * (η * (y ⬝ᵥ y)) := mul_le_mul hx hy hY0 (by positivity)
      _ = η ^ 2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by ring
  have := sq_ge_of (mul_nonneg hxx0 hyy0) (by linarith : 0 ≤ (1 - η) - η) hη0 hW hZ
  rw [hxy]
  have e : (1 - 2 * η) = (1 - η) - η := by ring
  rw [e]; exact this

/-! ### Rows and centered rows -/

omit [Fintype V] in
lemma rowv_zero_one (G : SimpleGraph V) (i j : V) :
    rowv G i j = 0 ∨ rowv G i j = 1 := by
  unfold rowv; split_ifs <;> simp

omit [Fintype V] in
lemma rowv_sq (G : SimpleGraph V) (i j : V) : rowv G i j * rowv G i j = rowv G i j := by
  rcases rowv_zero_one G i j with h | h <;> norm_num [h]

omit [Fintype V] in
lemma rowv_symm (G : SimpleGraph V) (i j : V) : rowv G i j = rowv G j i := by
  unfold rowv
  by_cases h : G.Adj i j
  · have h' : G.Adj j i := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj j i := fun h'' => h h''.symm
    simp [h, h']

omit [Fintype V] in
lemma rowv_self (G : SimpleGraph V) (i : V) : rowv G i i = 0 := by
  simp [rowv]

omit [Fintype V] in
lemma rowv_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ rowv G i j := by
  rcases rowv_zero_one G i j with h | h <;> norm_num [h]

omit [Fintype V] in
lemma rowv_le_one (G : SimpleGraph V) (i j : V) : rowv G i j ≤ 1 := by
  rcases rowv_zero_one G i j with h | h <;> norm_num [h]

lemma rowv_dot_one (G : SimpleGraph V) (i : V) : rowv G i ⬝ᵥ 1 = dg G i := by
  simp only [dotProduct, Pi.one_apply, mul_one, rowv, dg]
  rw [Finset.sum_boole]
  congr 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext j; simp

lemma rowv_dot_self (G : SimpleGraph V) (i : V) : rowv G i ⬝ᵥ rowv G i = dg G i := by
  rw [← rowv_dot_one]
  simp only [dotProduct, rowv_sq, Pi.one_apply, mul_one]

lemma sum_rowv (G : SimpleGraph V) (i : V) : ∑ j, rowv G i j = dg G i := by
  have := rowv_dot_one G i
  simpa [dotProduct] using this

omit [Fintype V] in
lemma rowv_compl (G : SimpleGraph V) (i j : V) :
    rowv Gᶜ i j = (if i = j then 0 else 1) - rowv G i j := by
  unfold rowv
  by_cases hij : i = j
  · subst hij; simp
  · by_cases ha : G.Adj i j
    · have : ¬ Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, ha]
      simp [this, hij, ha]
    · have : Gᶜ.Adj i j := by simp [SimpleGraph.compl_adj, ha, hij]
      simp [this, hij, ha]

/-- Centered row. -/
noncomputable def cv (G : SimpleGraph V) (i : V) : V → ℝ :=
  rowv G i - (dg G i / (Fintype.card V : ℝ)) • (1 : V → ℝ)

lemma cv_dot_one (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) (i : V) :
    cv G i ⬝ᵥ 1 = 0 := by
  unfold cv
  rw [sub_dotProduct, smul_dotProduct, rowv_dot_one, one_dot_one (V := V)]
  simp only [smul_eq_mul]; field_simp; ring

lemma cv_dot (G H : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) (i j : V) :
    cv G i ⬝ᵥ cv H j = rowv G i ⬝ᵥ rowv H j - dg G i * dg H j / (Fintype.card V : ℝ) := by
  unfold cv
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    rowv_dot_one, one_dot_one (V := V)]
  rw [dotProduct_comm 1 (rowv H j), rowv_dot_one]
  field_simp; ring

lemma cv_dot_self (G : SimpleGraph V) (hn : (0:ℝ) < Fintype.card V) (i : V) :
    cv G i ⬝ᵥ cv G i = dg G i * ((Fintype.card V : ℝ) - dg G i) / (Fintype.card V : ℝ) := by
  rw [cv_dot G G hn, rowv_dot_self]
  field_simp

lemma Pr_cv (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (G : SimpleGraph V) (i : V) : Pr g (cv G i) = Pr g (rowv G i) := by
  unfold cv
  rw [Pr_sub g, Pr_smul g, Pr_one g hg hn]; simp

end NormalizedNordhausGaddum
