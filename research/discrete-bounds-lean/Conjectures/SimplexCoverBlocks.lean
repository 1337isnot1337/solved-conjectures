import Conjectures.SimplexCoverMargin

/-!
# Repeating a family of odd Lipschitz functions

The same margin is used on each block. Single-coordinate blocks absorb
a remainder when the total dimension is not a multiple of four.
-/
open Finset
namespace SimplexSphereCover
noncomputable section

variable {J : Type} [Fintype J] {m : J → ℕ} {n : ℕ}

abbrev Directions (m : J → ℕ) := Σ j, Fin (m j)

/-- Restriction to one block of coordinates. -/
def blockAt (e : Directions m ≃ Fin n) (j : J) (x : Euc n) : Euc (m j) :=
  WithLp.toLp 2 fun k ↦ x (e ⟨j,k⟩)

lemma blockAt_norms (e : Directions m ≃ Fin n) (x : Euc n) :
    (∑ j, ‖blockAt e j x‖^2) = ‖x‖^2 := by
  have h : (∑ u : Directions m, ‖x (e u)‖^2) = ∑ k, ‖x k‖^2 :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [Fintype.sum_sigma] at h
  simp_rw [EuclideanSpace.norm_sq_eq]
  exact h

omit [Fintype J] in
lemma blockAt_add (e : Directions m ≃ Fin n) (j : J) (x y : Euc n) :
    blockAt e j (x+y) = blockAt e j x + blockAt e j y := by ext; rfl

lemma blockAt_lipschitz (e : Directions m ≃ Fin n) (j : J) : LipschitzWith 1 (blockAt e j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have sub : blockAt e j x - blockAt e j y = blockAt e j (x-y) := by ext; rfl
  rw [sub]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← blockAt_norms e (x-y)]
  exact single_le_sum (f := fun k ↦ ‖blockAt e k (x-y)‖^2)
    (fun k _ ↦ sq_nonneg _) (mem_univ j)

lemma singleton_margin : AbsoluteMargin 1 cubeMargin := by
  have h : cubeMargin ≤ 1 := le_of_sq_le_sq (by rw [cubeMargin_sq]; norm_num) zero_le_one
  have norm (x : Euc 1) : ‖x‖ = |x 0| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq]
    simp
  refine ⟨cubeMargin_nonneg, fun _ x ↦ x 0, fun _ ↦ ⟨fun _ ↦ rfl, ?_⟩, fun x ↦ ⟨0, ?_⟩⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, norm, PiLp.sub_apply]
  · rw [norm]
    exact mul_le_of_le_one_left (abs_nonneg _) h

/-- A function and its negative control the size of one block on the remaining set. -/
lemma block_control {d : ℕ} {a t : ℝ} {x y : Euc d}
    {f : Euc d → ℝ} (ho : Function.Odd f) (hl : LipschitzWith 1 f)
    (h : a*‖x‖ ≤ |f x|) (hx : f x ≤ t) (hy : f y ≤ t) :
    a*‖x‖ ≤ t + ‖x+y‖ := by
  have b := hl.dist_le_mul (-x) y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ho, dist_eq_norm, show -x - y = -(x+y) by abel, norm_neg] at b
  apply h.trans
  rw [abs_le]
  exact ⟨by linarith [(abs_le.mp b).2], by linarith [norm_nonneg (x+y)]⟩

lemma sqrt_card_bound (z : J → ℝ) (u : ℝ) (hu : 0 ≤ u) (hs : (∑ j, (z j)^2) = u^2) :
    (∑ j, z j) ≤ Real.sqrt (Fintype.card J) * u := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← hs]
  simpa using (sum_mul_sq_le_sq_mul_sq univ (fun _ : J ↦ (1:ℝ)) z)

lemma repeated_margin {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (v z : J → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hv : (∑ j, (v j)^2) = 1) (hz : (∑ j, (z j)^2) = u^2)
    (pos : ∀ j, 0 ≤ v j) (hb : ∀ j, a*v j ≤ t+z j) :
    a ≤ Real.sqrt (Fintype.card J) * t + u := by
  have h1 : (∑ j, a^2 * (v j)^2) ≤ ∑ j, (t^2 + (2*t)*z j + (z j)^2) := by
    apply sum_le_sum
    intro j _
    have h := pow_le_pow_left₀ (mul_nonneg ha (pos j)) (hb j) 2
    linarith only [h]
  rw [← mul_sum, hv, mul_one, sum_add_distrib, sum_add_distrib, hz, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (sqrt_card_bound z u hu hz)
    (show 0 ≤ 2*t by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq, mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [h1,h2]

end
end SimplexSphereCover
