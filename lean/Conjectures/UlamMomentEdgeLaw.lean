import Conjectures.UlamMomentRaw

namespace Ulam.Moment
open Finset Function PCF Real
open scoped Classical
noncomputable section

variable {n r : ℕ} {M : Link n} {a : Sample n r}

def actual (w : Fin r → ↥M) : Sample n r := fun i => (w i).val

theorem cell_nonneg (M : Link n) (x) : 0 ≤ cell M x := by
  unfold cell
  split <;> positivity

theorem draw_nonneg (M : Link n) (a : Sample n r) : 0 ≤ draw M a :=
  prod_nonneg fun _ _ => cell_nonneg _ _

theorem draw_actual (w : Fin r → ↥M) : draw M (actual w) = ((M.card:ℝ)⁻¹)^r := by
  unfold draw
  have h (i) : cell M (actual w i) = (M.card:ℝ)⁻¹ :=
    ite_eq_left (w i).property
  simp only [h,prod_const,card_univ,Fintype.card_fin]

theorem draw_zero {i : Fin r} (h : a i ∉ M) : draw M a = 0 := by
  exact prod_eq_zero (mem_univ i) (ite_eq_right h)

theorem avg_draw (M : Link n) (F : Sample n r → ℝ) :
    avg (fun w : Fin r → ↥M => F (actual w)) = ∑ a, draw M a * F a := by
  let U := univ.filter fun a : Sample n r => ∀ i, a i ∈ M
  rw [avg_eq,Finset.mul_sum]
  have sub : (∑ a ∈ U, draw M a * F a) = ∑ a, draw M a * F a := by
    refine sum_subset (subset_univ U) ?_
    intro a _ h
    have no : ¬ ∀ i, a i ∈ M := fun m => h (mem_filter.mpr ⟨mem_univ _,m⟩)
    obtain ⟨i,hi⟩ := not_forall.mp no
    rw [draw_zero hi,zero_mul]
  rw [← sub]
  apply sum_bij (fun w _ => actual w)
  · intro w _
    exact mem_filter.mpr ⟨mem_univ _,fun i => (w i).property⟩
  · intro f _ g _ e
    exact funext fun i => Subtype.ext (congrFun e i)
  · intro a ha
    exact ⟨fun i => ⟨a i,(mem_filter.mp ha).2 i⟩,mem_univ _,rfl⟩
  · intro w _
    rw [draw_actual,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow,inv_pow]

theorem avg_draw_pair (M L : Link n) (F : Sample n r → Sample n r → ℝ) :
    avg (fun w : Fin r → ↥M => avg (fun z : Fin r → ↥L => F (actual w) (actual z))) =
      ∑ a, ∑ b, (draw M a * draw L b)*F a b := by
  rw [avg_draw M (fun a => avg (fun z : Fin r → ↥L => F a (actual z)))]
  exact sum_congr rfl fun a _ => by simp only [avg_draw L (F a),mul_sum,mul_assoc]

theorem draw_mass (r : ℕ) (m : M.Nonempty) : ∑ a : Sample n r, draw M a = 1 := by
  have _ := m.to_subtype
  simpa only [mul_one,avg_const] using
    (avg_draw M (fun _ : Sample n r => 1)).symm

end
end Ulam.Moment
