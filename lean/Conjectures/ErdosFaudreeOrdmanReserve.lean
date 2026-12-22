import Conjectures.ErdosFaudreeOrdmanTransfer

/-! Choose the number of base cells after fixing the finite list
of profiles. Each type has room for every profile. The excess
number of ordered pairs grows only linearly in the scale. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset
open scoped Classical
noncomputable section

theorem spare (C : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ((d:ℝ)+C)^2 - (d:ℝ)^2 < ε*d^2 := by
  obtain ⟨n,h⟩ := exists_nat_gt ((2*(C:ℝ)+(C:ℝ)^2)/ε)
  have h' := (div_lt_iff₀ pos).mp h
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  push_cast
  nlinarith [mul_lt_mul_of_pos_right h' (by positivity : 0 < (n:ℝ)+1),
    mul_nonneg (sq_nonneg (C:ℝ)) (Nat.cast_nonneg n)]

theorem reserve {I : Type} [Fintype I] {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (sum : ∑ i, x i = 1) (K : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∃ (d : ℕ) (m : I → ℕ), 0 < d ∧ (∀ i, 2 ≤ m i) ∧ (∀ i, K ≤ m i) ∧
      (∀ i, x i*d + 1 ≤ (m i:ℝ)) ∧
      (Fintype.card (Σ i, Fin (m i)):ℝ)^2 - (d:ℝ)^2 < ε*d^2 := by
  let C := Fintype.card I * (K+3)
  obtain ⟨d,hd,err⟩ := spare C pos
  let m (i : I) := ⌈x i*d⌉₊ + (K+2)
  refine ⟨d,m,hd,fun i => by unfold m; omega,fun i => by unfold m; omega,?_,?_⟩
  · intro i
    unfold m
    push_cast
    linarith [Nat.le_ceil (x i*d)]
  have bound : (Fintype.card (Σ i, Fin (m i)):ℝ) ≤ d+(C:ℝ) := by
    simp only [Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
    calc
      _ ≤ ∑ i, (x i*d + (K+3:ℝ)) := by
        apply sum_le_sum
        intro i _
        unfold m
        push_cast
        linarith [Nat.ceil_lt_add_one (mul_nonneg (hx i) (Nat.cast_nonneg d))]
      _ = _ := by
        rw [sum_add_distrib,← sum_mul,sum,one_mul,sum_const,card_univ,nsmul_eq_mul]
        unfold C
        push_cast
        rfl
  apply lt_of_le_of_lt _ err
  gcongr

end
end ErdosFaudreeOrdmanRectangle.Lift
