import Conjectures.FourierListLaw

namespace FourierDim.Hidden
open Finset
noncomputable section

variable {Y : Type} [Fintype Y] {q : ℕ}

def density (Q : Y → ℝ) (w : Fin q → Y) : ℝ :=
  ∑ i, (Fintype.card Y : ℝ)*Q (w i)/q

theorem density_eq [DecidableEq Y] (Q : Y → ℝ) (w : Fin q → Y) :
    (∑ y, Q y*K q y w) / (Fintype.card (Fin q → Y) : ℝ)⁻¹ = density Q w := by
  let : Nonempty (Fin q → Y) := ⟨w⟩
  have hn : 0 < (Fintype.card (Fin q → Y) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α:=Fin q → Y)
  simp only [K,mul_sum,density]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (w i) (fun y _ ne => by simp [Ne.symm ne]) (by simp)]
  rw [ite_eq_left rfl]
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  field_simp

theorem density_sum (hq : 0 < q) {Q : Y → ℝ} (hs : ∑ y, Q y = 1) :
    ∑ w : Fin q → Y, density Q w = Fintype.card (Fin q → Y) := by
  unfold density
  rw [sum_comm]
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,sum_coord,hs,mul_one,sum_const,card_univ,
    nsmul_eq_mul,Fintype.card_fin]
  field_simp

theorem density_update (y : Y) (w : Fin q → Y) (i : Fin q)
    {Q : Y → ℝ} (h : ∀ x, 0 ≤ Q x) :
    density Q (Function.update w i y) ≤ density Q w + (Fintype.card Y:ℝ)*Q y/q := by
  unfold density
  rw [← add_sum_erase _ _ (mem_univ i),Function.update_self,add_comm]
  apply add_le_add_left
  have eq : (∑ j ∈ univ.erase i, (Fintype.card Y:ℝ)*Q (Function.update w i y j)/q) =
      ∑ j ∈ univ.erase i, (Fintype.card Y:ℝ)*Q (w j)/q :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eq]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    (fun j _ _ => by have := h (w j); positivity)

theorem density_pos [DecidableEq Y] {y : Y} {Q : Y → ℝ} (h : ∀ x, 0 ≤ Q x)
    {w : Fin q → Y} (hk : 0 < K q y w) (hy : 0 < Q y) :
    0 < density Q w := by
  let : Nonempty Y := ⟨y⟩
  have hs : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α:=Y)
  obtain ⟨i,hi⟩ := K_mem hk
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  refine lt_of_lt_of_le ?_ (single_le_sum (s:=univ)
    (f:=fun j => (Fintype.card Y:ℝ)*Q (w j)/q)
    (fun j _ => by have := h (w j); positivity) (mem_univ i))
  rw [hi]
  positivity

end
end FourierDim.Hidden
