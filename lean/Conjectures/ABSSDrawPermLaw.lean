import Mathlib.Data.Fintype.Perm
import Conjectures.ABSSDrawTails

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem uniform_sum {I : Type} [Fintype I] [Nonempty I] : ∑ i : I, uniform i = 1 := by
  simp only [uniform,sum_const,nsmul_eq_mul,card_univ]
  exact mul_inv_cancel₀ (by positivity)

theorem permuted (a : V → ℝ) :
    Exchange univ uniform (fun (σ : Equiv.Perm V) x => a (σ x)) := by
  refine ⟨fun _ => by unfold uniform; positivity,uniform_sum,fun x _ y _ => ?_⟩
  let e (σ : Equiv.Perm V) := (Equiv.swap x y).trans σ
  have inv : Function.Involutive e := fun σ => by ext z; simp [e]
  exact ⟨inv.toPerm,fun _ => rfl,fun _ _ _ _ => rfl⟩

omit [DecidableEq V] in
theorem uniform_avg [Nonempty V] (a : V → ℝ) :
    avg uniform a * (Fintype.card V:ℝ) = ∑ i, a i := by
  rw [avg]
  simp only [uniform,← mul_sum]
  rw [mul_comm,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem product [Nonempty V] (T : Finset V) (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) :
    avg uniform (fun σ : Equiv.Perm V => ∏ z ∈ T, f (σ z)) ≤ (avg uniform f)^T.card := by
  refine (permuted f).product (subset_univ _) (fun _ _ _ _ => hf _) ?_ ?_
  · exact sum_nonneg fun i _ => mul_nonneg (by unfold uniform; positivity) (hf i)
  intro σ _
  rw [card_univ,uniform_avg]
  exact (Equiv.sum_comp σ f).le

theorem uniform_count {I : Type} [Fintype I] [Nonempty I] (E : I → Prop) [DecidablePred E] :
    ((univ.filter E).card:ℝ) = chance uniform E * Fintype.card I := by
  rw [chance]
  have e : univ.filter E = @Finset.filter I E (fun i => Classical.propDecidable (E i)) univ := by ext; simp
  rw [e]
  simp only [uniform,sum_const,nsmul_eq_mul]
  rw [mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

end
end ABSS.Draw
