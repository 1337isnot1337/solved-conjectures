import Conjectures.SimplexCoverCube

/-!
# Four coordinates and the common sign

Every deformed coordinate has absolute value between 7/8 and 9/8.
A partial vector has a prescribed entry of magnitude one and a zero.
-/
open Finset
open scoped RealInnerProductSpace
namespace SimplexSphereCover
noncomputable section
variable {i : Fin 4} {s r : Fin 4 → Bool}

/-- Keep two terms and bound the two remaining terms from below. -/
lemma inner_four_lower (x y : Euc 4) {j : Fin 4} (hne : j ≠ i) (m : ℝ)
    (h : ∀ k, k ≠ i → k ≠ j → m ≤ x k * y k) :
    x i * y i + x j * y j + 2*m ≤ ⟪x,y⟫ := by
  let T := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := by simp [hne]
  have card : T.card = 2 := by
    rw [show T = (univ.erase i).erase j from rfl, card_erase_of_mem hj,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have b : (∑ _k ∈ T, m) ≤ ∑ k ∈ T, x k * y k := by
    apply sum_le_sum
    intro k hk
    exact h k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  rw [sum_const, card, nsmul_eq_mul, Nat.cast_ofNat] at b
  have eq : ⟪x,y⟫ = ∑ k, x k * y k := by rw [inner_fin4, Fin.sum_univ_four]
  have e1 := add_sum_erase univ (fun k ↦ x k * y k) (mem_univ i)
  have e2 := add_sum_erase (univ.erase i) (fun k ↦ x k * y k) hj
  unfold T at b
  linarith only [b, eq, e1, e2]

lemma mul_lower_abs {x y u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) : -(u*v) ≤ x*y := by
  have e := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [← abs_mul] at e
  exact (abs_le.mp e).1

lemma same_sign_mul {b : Bool} (x y : ℝ) :
    x*y = (signVal b * x)*(signVal b * y) := by
  cases b <;> norm_num [signVal]

lemma cubeEta_sq (j : Fin 4) : cubeEta j ^ 2 = 1 := by fin_cases j <;> norm_num [cubeEta]

lemma corner_coord (s : Fin 4 → Bool) (j : Fin 4) :
    7/8 ≤ signVal (s j) * cubeCorner s j ∧ signVal (s j) * cubeCorner s j ≤ 9/8 := by
  have hd : (signParity s * cubeEta j)^2 = 1 := by rw [mul_pow, signParity_sq, cubeEta_sq, one_mul]
  rw [cubeCorner_apply, ← mul_assoc, ← sq, signVal_sq, one_mul, cubeTau]
  rcases sq_eq_one_iff.mp hd with h | h <;> constructor <;> linarith

lemma corner_abs (s : Fin 4 → Bool) (j : Fin 4) : |cubeCorner s j| ≤ 9/8 := by
  have h := corner_coord s j
  cases hb : s j <;> rw [hb] at h <;> norm_num [signVal] at h <;> rw [abs_le] <;> constructor <;> linarith

lemma partial_abs (s : Fin 4 → Bool) (M : Finset (Fin 4)) (j : Fin 4) :
    |partialCorner s M j| ≤ 1 := by
  rw [partialCorner_apply]
  split
  · cases s j <;> norm_num [signVal]
  · norm_num

lemma partial_sign (s : Fin 4 → Bool) (M : Finset (Fin 4)) (j : Fin 4) :
    0 ≤ signVal (s j) * partialCorner s M j := by
  rw [partialCorner_apply]
  split
  · rw [← sq, signVal_sq]; norm_num
  · simp

lemma partial_anchor (s : Fin 4 → Bool) {M : Finset (Fin 4)} (h : i ∈ M) :
    signVal (s i) * partialCorner s M i = 1 := by
  rw [partialCorner_apply, ite_eq_left h, ← sq, signVal_sq]

lemma partial_other (s : Fin 4 → Bool) {M : Finset (Fin 4)} (hi : i ∈ M) (h : M ≠ univ) :
    ∃ j, j ≠ i ∧ partialCorner s M j = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_of_forall h)
  exact ⟨j, fun e ↦ hj (e.symm ▸ hi), by simp [partialCorner_apply, hj]⟩

lemma signed_product (h : s i = r i) (x y : Euc 4) :
    x i * y i = (signVal (s i) * x i) * (signVal (r i) * y i) := by
  rw [h]
  exact same_sign_mul (b := r i) _ _

lemma corner_partial_lower (h : s i = r i) {M : Finset (Fin 4)}
    (hi : i ∈ M) (hm : M ≠ univ) :
    -(11/8) ≤ ⟪cubeCorner s, partialCorner r M⟫ := by
  obtain ⟨j,hj,hv⟩ := partial_other r hi hm
  have b := inner_four_lower (cubeCorner s) (partialCorner r M) hj (-(9/8*1))
    (fun k _ _ ↦ mul_lower_abs (corner_abs s k) (partial_abs r M k))
  rw [hv, mul_zero, signed_product h, partial_anchor r hi, mul_one] at b
  linarith only [b, (corner_coord s i).1]

lemma two_partial_lower (h : s i = r i) {M N : Finset (Fin 4)}
    (hm : i ∈ M) (hn : i ∈ N) (hp : M ≠ univ) :
    -1 ≤ ⟪partialCorner s M, partialCorner r N⟫ := by
  obtain ⟨j,hj,hv⟩ := partial_other s hm hp
  have b := inner_four_lower (partialCorner s M) (partialCorner r N) hj (-(1*1))
    (fun k _ _ ↦ mul_lower_abs (partial_abs s M k) (partial_abs r N k))
  rw [hv, zero_mul, signed_product h, partial_anchor s hm, partial_anchor r hn] at b
  linarith only [b]

end
end SimplexSphereCover
