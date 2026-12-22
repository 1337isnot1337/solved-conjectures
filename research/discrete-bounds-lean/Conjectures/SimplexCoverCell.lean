import Conjectures.SimplexCoverSupport

/-!
# The diameter of a regular simplex cell

Allocate each coordinate excess to the vector with the larger coordinate,
then center the transfer. The sum of the vectors stays fixed and their
squared norms can only increase in total. The new supports are disjoint.
-/
open Finset
open scoped RealInnerProductSpace
namespace SimplexSphereCover
noncomputable section
variable {n : ℕ} {i : Fin (n+1)} {x y : Euc (n+1)}

lemma transfer_exists (hx : x ∈ simplexCell n i) (hy : y ∈ simplexCell n i) :
    ∃ v ∈ simplexHyperplane n, 0 ≤ ⟪x-y,v⟫ ∧
      ∀ j, ((x+v) j - (x+v) i) * ((y-v) j - (y-v) i) = 0 := by
  let t : Fin (n+1) → ℝ := fun j ↦ if y j ≤ x j then y j - y i else x i - x j
  let μ : ℝ := (∑ j, t j) / ((n+1 : ℕ) : ℝ)
  let v : Euc (n+1) := WithLp.toLp 2 fun j ↦ t j - μ
  have hv (j) : v j = t j - μ := rfl
  have hi : t i = 0 := by simp [t]
  have h0 : ∑ j, (x-y) j = 0 := (simplexHyperplane n).sub_mem hx.1 hy.1
  refine ⟨v, ?_, ?_, ?_⟩
  · change ∑ j, v j = 0
    simp only [hv, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
    field_simp
    ring
  · rw [inner_centered]
    simp_rw [hv, mul_sub]
    rw [sum_sub_distrib, ← sum_mul, h0, zero_mul, sub_zero]
    refine sum_nonneg fun j _ ↦ ?_
    rw [PiLp.sub_apply]
    dsimp only [t]
    split
    · exact mul_nonneg (sub_nonneg.mpr ‹_›) (sub_nonneg.mpr (hy.2.2 j))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge ‹_›))
        (sub_nonpos.mpr (hx.2.2 j))
  · intro j
    simp only [PiLp.add_apply, PiLp.sub_apply, hv, hi]
    by_cases h : y j ≤ x j
    · rw [show t j = y j - y i by simp [t,h]]
      ring
    · rw [show t j = x i - x j by simp [t,h]]
      ring

lemma transfer_bound {v : Euc (n+1)} (hx : x ∈ simplexCell n i) (hy : y ∈ simplexCell n i)
    (hv : v ∈ simplexHyperplane n) (h : 0 ≤ ⟪x-y,v⟫)
    (hd : ∀ j, ((x+v) j - (x+v) i) * ((y-v) j - (y-v) i) = 0) :
    -lam n ≤ ⟪x,y⟫ := by
  have b := supported_inner i ((simplexHyperplane n).add_mem hx.1 hv)
    ((simplexHyperplane n).sub_mem hy.1 hv) hd
  let c := ⟪x-y,v⟫ + ‖v‖^2
  have c0 : 0 ≤ c := add_nonneg h (sq_nonneg _)
  have cross : ⟪x+v,y-v⟫ = ⟪x,y⟫ - c := by
    unfold c
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm v y]
    ring
  have squares : ‖x+v‖^2 + ‖y-v‖^2 = 2 + 2*c := by
    unfold c
    rw [norm_add_sq_real, norm_sub_sq_real, hx.2.1, hy.2.1, inner_sub_left]
    ring
  have prod : ‖x+v‖ * ‖y-v‖ ≤ 1+c := by
    linarith only [squares, sq_nonneg (‖x+v‖ - ‖y-v‖)]
  linarith only [cross, b, mul_le_mul_of_nonneg_left prod (lam_nonneg n),
    mul_le_mul_of_nonneg_right (lam_lt_one n).le c0]

theorem simplexCell_inner_ge_neg_lam (n : ℕ) (i : Fin (n+1)) :
    ∀ x ∈ simplexCell n i, ∀ y ∈ simplexCell n i, -lam n ≤ ⟪x, y⟫ := by
  intro x hx y hy
  obtain ⟨v,hv,h,hd⟩ := transfer_exists hx hy
  exact transfer_bound hx hy hv h hd

theorem simplexCell_diam_le (n : ℕ) (i : Fin (n+1)) :
    ∀ x ∈ simplexCell n i, ∀ y ∈ simplexCell n i, dist x y ≤ simplexDiam n := by
  intro x hx y hy
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hx.2.1, hy.2.1]
  unfold simplexDiam
  apply Real.sqrt_le_sqrt
  linarith [simplexCell_inner_ge_neg_lam n i x hx y hy]

/-- Every cell attains the upper bound on two normalized face vectors. -/
theorem simplexCell_attains {n : ℕ} (hn : 2 ≤ n) (i : Fin (n+1)) :
    ∃ x ∈ simplexCell n i, ∃ y ∈ simplexCell n i, dist x y = simplexDiam n := by
  let S := univ.erase i
  have hs : S.card = n := by simp [S]
  have hrs := rHalf_add_sHalf n
  have hr := rHalf_pos hn
  have ht := sHalf_pos hn
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq (show rHalf n ≤ S.card by omega)
  let B := S \ A
  have hb : B.card = sHalf n := by rw [show B = S \ A from rfl, card_sdiff_of_subset hA]; omega
  have hi : i ∉ S := by simp [S]
  have hia : i ∉ A := fun h ↦ hi (hA h)
  have hib : i ∉ B := fun h ↦ hi (mem_sdiff.mp h).1
  have dis : Disjoint A B := disjoint_left.mpr fun _ h k ↦ (mem_sdiff.mp k).2 h
  exact ⟨_, uVec_mem_simplexCell hia (by omega) (by omega),
    _, uVec_mem_simplexCell hib (by omega) (by omega), uVec_dist_balanced hn hia hib dis ha hb⟩

theorem simplexCell_exact {n : ℕ} (hn : 2 ≤ n) (i : Fin (n+1)) :
    IsGreatest {d : ℝ | ∃ x ∈ simplexCell n i, ∃ y ∈ simplexCell n i, dist x y = d}
      (simplexDiam n) := by
  refine ⟨simplexCell_attains hn i, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact simplexCell_diam_le n i x hx y hy

end
end SimplexSphereCover
