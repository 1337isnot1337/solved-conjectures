import Conjectures.SimplexCoverFaces

/-!
# Disjoint supports in the simplex cone

Use Cauchy–Schwarz before normalization. This includes the zero vector.
-/
open Finset
open scoped RealInnerProductSpace
namespace SimplexSphereCover
noncomputable section

variable {n : ℕ} {x y : Euc (n+1)}

def active (i : Fin (n+1)) (x : Euc (n+1)) : Finset (Fin (n+1)) :=
  univ.filter (fun j ↦ x j ≠ x i)

lemma inner_centered (x y : Euc (n+1)) : ⟪x,y⟫ = ∑ j, x j * y j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma shifted_inner (i : Fin (n+1)) (hx : x ∈ simplexHyperplane n) (hy : y ∈ simplexHyperplane n) :
    (∑ j, (x j - x i) * (y j - y i)) =
    ⟪x,y⟫ + ((n+1 : ℕ) : ℝ) * (x i * y i) := by
  change ∑ j, x j = 0 at hx
  change ∑ j, y j = 0 at hy
  have exp (j : Fin (n+1)) : (x j - x i) * (y j - y i) =
      x j * y j - y i * x j - x i * y j + x i * y i := by ring
  simp_rw [exp]
  simp only [inner_centered, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, hy, mul_zero,
    sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma active_bound (i : Fin (n+1)) (hx : x ∈ simplexHyperplane n) :
    ((n+1 : ℕ) : ℝ) * (x i)^2 * (((n+1 : ℕ) : ℝ) - (active i x).card) ≤
      ((active i x).card : ℝ) * ‖x‖^2 := by
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let α := fun j ↦ x j - x i
  let A := active i x
  have total : (∑ j ∈ A, α j) = -N * x i := by
    have hs : (∑ j ∈ A, α j) = ∑ j, α j := by
      apply sum_subset (subset_univ A)
      intro j _ h
      simp [A, active] at h
      exact sub_eq_zero.mpr h
    have hz : ∑ j, x j = 0 := hx
    rw [hs]
    simp [α, sum_sub_distrib, hz, N]
    ring
  have sq : (∑ j, (α j)^2) = ‖x‖^2 + N * (x i)^2 := by
    simp only [α, pow_two, N]
    exact (shifted_inner i hx hx).trans (by rw [real_inner_self_eq_norm_sq, pow_two])
  have cs : (∑ j ∈ A, α j)^2 ≤ (A.card : ℝ) * (∑ j, (α j)^2) := by
    calc
      _ = (∑ j ∈ A, (1:ℝ) * α j)^2 := by simp
      _ ≤ (∑ _j ∈ A, (1:ℝ)^2) * (∑ j ∈ A, (α j)^2) := sum_mul_sq_le_sq_mul_sq A _ _
      _ = (A.card : ℝ) * (∑ j ∈ A, (α j)^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (α j)) (Nat.cast_nonneg _)
  rw [total, sq] at cs
  change N * (x i)^2 * (N - A.card) ≤ (A.card : ℝ) * ‖x‖^2
  linarith only [cs]

/-- In the centered space, disjoint excesses give the angle bound even for unnormalized vectors. -/
lemma supported_inner (i : Fin (n+1)) (hx : x ∈ simplexHyperplane n) (hy : y ∈ simplexHyperplane n)
    (hd : ∀ j, (x j - x i) * (y j - y i) = 0) :
    -(lam n * (‖x‖ * ‖y‖)) ≤ ⟪x,y⟫ := by
  let A := active i x
  let B := active i y
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro j ha hb
    have ea := sub_ne_zero.mpr (mem_filter.mp ha).2
    have eb := sub_ne_zero.mpr (mem_filter.mp hb).2
    exact mul_ne_zero ea eb (hd j)
  have sub : A ∪ B ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_, mem_univ j⟩
    rintro rfl
    simp [A, B, active] at hj
  have ab : A.card + B.card ≤ n := by
    have := card_le_card sub
    rw [card_union_of_disjoint dis, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
    omega
  have ha : 0 < N - A.card := sub_pos.mpr (by unfold N; exact_mod_cast (show A.card < n+1 by omega))
  have hb : 0 < N - B.card := sub_pos.mpr (by unfold N; exact_mod_cast (show B.card < n+1 by omega))
  have hxy : ⟪x,y⟫ = -(N * (x i * y i)) := by
    apply eq_neg_of_add_eq_zero_left
    exact (shifted_inner i hx hy).symm.trans (sum_eq_zero fun j _ ↦ hd j)
  have hN : 0 ≤ N := by positivity
  have hp : (N * (x i * y i))^2 ≤ ((A.card * B.card : ℕ) : ℝ) /
      ((N - A.card) * (N - B.card)) * (‖x‖ * ‖y‖)^2 := by
    have ax : N * (x i)^2 * (N - A.card) ≤ (A.card : ℝ) * ‖x‖^2 := active_bound i hx
    have ay : N * (y i)^2 * (N - B.card) ≤ (B.card : ℝ) * ‖y‖^2 := active_bound i hy
    have bound := mul_le_mul ax ay (by positivity) (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ha hb), Nat.cast_mul]
    linarith only [bound]
  have hl : ((A.card * B.card : ℕ) : ℝ) / ((N - A.card) * (N - B.card)) ≤ (lam n)^2 := by
    rw [lam_sq]
    exact balanced_ratio_le ab
  rw [hxy, neg_le_neg_iff]
  apply le_of_sq_le_sq _ (mul_nonneg (lam_nonneg _) (by positivity))
  rw [mul_pow (lam n)]
  exact hp.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))

end
end SimplexSphereCover
