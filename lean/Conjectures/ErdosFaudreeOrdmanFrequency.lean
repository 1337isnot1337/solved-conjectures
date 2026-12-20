import Conjectures.ErdosFaudreeOrdmanTransfer

/-! Allocate m(i) cells to type i. The scaled fraction assigned to
each of its cells is x(i)d/m(i). A single spare cell in every type
gives the upper bound even for two distinct cells of the same type. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {x : I → ℝ} {d : ℕ} {m : I → ℕ}

def fraction (x : I → ℝ) (d : ℕ) (m : I → ℕ) (u : Σ i, Fin (m i)) :=
  x u.1 * d / m u.1

theorem fraction_box (hx : ∀ i, 0 ≤ x i) (space : ∀ i, x i*d + 1 ≤ (m i:ℝ))
    (u : Σ i, Fin (m i)) : fraction x d m u ∈ Set.Icc (0:ℝ) 1 := by
  have h := mul_nonneg (hx u.1) (Nat.cast_nonneg d)
  have cap := space u.1
  exact ⟨div_nonneg h (Nat.cast_nonneg _),(div_le_one (by linarith : (0:ℝ) < m u.1)).mpr
    (by linarith)⟩

variable [DecidableEq I] in
theorem load_box (hx : ∀ i, 0 ≤ x i) (two : ∀ i, 2 ≤ m i)
    (space : ∀ i, x i*d + 1 ≤ (m i:ℝ)) (u v : Σ i, Fin (m i))
    {r : ℝ} (hr : 0 ≤ r)
    (eq : r*((m u.1:ℝ)*((m v.1:ℝ) - if u.1 = v.1 then 1 else 0)) =
      (x u.1*d)*(x v.1*d)) :
    r ∈ Set.Icc (fraction x d m u * fraction x d m v) 1 := by
  let a : ℝ := if u.1 = v.1 then 1 else 0
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; split <;> norm_num
  have hu : 2 ≤ (m u.1:ℝ) := by exact_mod_cast two u.1
  have hv : 2 ≤ (m v.1:ℝ) := by exact_mod_cast two v.1
  constructor
  · unfold fraction
    rw [div_mul_div_comm,div_le_iff₀ (by positivity),← eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_self _ ha.1) (Nat.cast_nonneg _)) hr
  apply le_of_mul_le_mul_right _ (show 0 < (m u.1:ℝ)*((m v.1:ℝ)-a) from
    mul_pos (by positivity) (by linarith))
  rw [one_mul,eq]
  exact mul_le_mul (by linarith [space u.1]) (by linarith [space v.1])
    (mul_nonneg (hx _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

variable [Fintype I]

theorem fraction_total (pos : ∀ i, 0 < m i) (sum : ∑ i, x i = 1) :
    (∑ u, fraction x d m u) = d := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i, x i * d := by
      apply sum_congr rfl
      intro i _
      simp only [fraction,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have h : (0:ℝ) < m i := by exact_mod_cast pos i
      field_simp
    _ = _ := by rw [← sum_mul,sum,one_mul]

theorem bucket_size (m : I → ℕ) (i : I) :
    (bucket (fun u : Σ i, Fin (m i) => u.1) i).card = m i := by
  let e : Fin (m i) → Σ j, Fin (m j) := fun j => ⟨i,j⟩
  have eq : bucket (fun u : Σ j, Fin (m j) => u.1) i = univ.image e := by
    ext ⟨j,a⟩
    simp only [bucket,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro rfl
      exact ⟨a,rfl⟩
    rintro ⟨k,h⟩
    exact (congrArg Sigma.fst h).symm
  rw [eq,card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b h
  simpa [e] using h

end
end ErdosFaudreeOrdmanRectangle.Lift
