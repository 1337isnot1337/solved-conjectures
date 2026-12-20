import Conjectures.ErdosFaudreeOrdmanDual

/-! Truncating negative scores at minus ten preserves the profile
constraint on up to five positions. A changed off-diagonal score
occurs in both directions. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} {S : C → Finset I} {Y : I → I → ℝ} {i j : I}

def clipped (Y : I → I → ℝ) (i j : I) := max (-10) (Y i j)

theorem le_clipped (Y : I → I → ℝ) (i j : I) : Y i j ≤ clipped Y i j := le_max_right _ _

theorem clipped_ge (Y : I → I → ℝ) (i j : I) : -10 ≤ clipped Y i j := le_max_left _ _

namespace Dual

theorem clipped_sym (h : Dual S Y) (i j : I) : clipped Y i j = clipped Y j i := by
  simp only [clipped,h.sym i j]

theorem clipped_le (h : Dual S Y) (i j : I) : clipped Y i j ≤ 1 :=
  max_le (by norm_num) (h.entry i j)

theorem clipped_diag (h : Dual S Y) (i : I) : clipped Y i i ≤ 0 :=
  max_le (by norm_num) (h.diagonal i)

theorem clipped_zero (h : Dual S Y) (hm : ¬meet S i j) : clipped Y i j = 0 := by
  have hz : Y i j = 0 := by_contra fun he => hm (h.present _ _ he)
  rw [clipped,hz,max_eq_right (by norm_num)]

private theorem delete_diag {n : ℕ} (M : I → I → ℝ) (f : Fin n → I) :
    ∑ i, ((∑ j, M (f i) (f j)) - M (f i) (f i)) =
      ∑ i, ∑ j, if i = j then 0 else M (f i) (f j) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j =>
    if i = j then (0:ℝ) else M (f i) (f j)) (mem_univ i)]
  simp only [ite_true,add_zero,add_sub_cancel_right]
  exact sum_congr rfl fun j hj => (ite_eq_right (Ne.symm (mem_erase.mp hj).1)).symm

theorem clipped_profile (h : Dual S Y) {n : ℕ} (hn : n ≤ 5) (f : Fin n → I)
    (hf : ∀ i j, i ≠ j → meet S (f i) (f j)) :
    ∑ i, ((∑ j, clipped Y (f i) (f j)) - clipped Y (f i) (f i)) ≤ 2 := by
  rw [delete_diag]
  by_cases he : ∀ i j, i ≠ j → -10 ≤ Y (f i) (f j)
  · have e := h.profile (Fin n) f hf
    rw [delete_diag] at e
    refine le_trans (le_of_eq ?_) e
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · rfl
    next hij => rw [clipped,max_eq_right (he i j hij)]
  push Not at he
  obtain ⟨a,b,hab,hneg⟩ := he
  have v1 : clipped Y (f a) (f b) = -10 := max_eq_left hneg.le
  have v2 : clipped Y (f b) (f a) = -10 := (h.clipped_sym _ _).trans v1
  let mark (a b i j : Fin n) : ℝ := if i = a then (if j = b then 11 else 0) else 0
  have sm (a b : Fin n) : ∑ i, ∑ j, mark a b i j = 11 := by
    simp [mark]
  have dim : (n:ℝ) ≤ 5 := by exact_mod_cast hn
  calc
    _ ≤ ∑ i, ∑ j, ((1:ℝ) - (if i = j then 1 else 0) - mark a b i j - mark b a i j) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases ia : i = a
      · subst i
        by_cases jb : j = b
        · subst j
          norm_num [mark,hab,v1]
        simp only [mark,ite_true,ite_eq_right jb,ite_eq_right hab,sub_zero]
        split
        · norm_num
        rw [sub_zero]; exact h.clipped_le _ _
      by_cases ib : i = b
      · subst i
        by_cases ja : j = a
        · subst j
          norm_num [mark,ia,v2]
        simp only [mark,ite_true,ite_eq_right ja,ite_eq_right ia,sub_zero]
        split
        · norm_num
        rw [sub_zero]; exact h.clipped_le _ _
      simp only [mark,ite_eq_right ia,ite_eq_right ib,sub_zero]
      split
      · norm_num
      rw [sub_zero]; exact h.clipped_le _ _
    _ = (n:ℝ)^2 - n - 11 - 11 := by
      simp only [sum_sub_distrib,sm]
      simp [pow_two]
    _ ≤ 2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]

end Dual
end
end ErdosFaudreeOrdmanRectangle
