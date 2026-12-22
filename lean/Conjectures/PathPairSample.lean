import Conjectures.PathPairCosts
import Conjectures.PCFFirstLaw

namespace PathPair.Price
open Finset Real PCF CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] [Fintype X] [Nonempty X] {δ : ℝ}

omit [Nonempty X] in
theorem avg_swap (f : V → X → ℝ) :
    avg (fun v => avg (f v)) = avg (fun x => avg (fun v => f v x)) := by
  simp only [avg_eq,← mul_sum]
  rw [sum_comm,mul_left_comm]

theorem avg_sample [DecidableEq V] (f : V → X → ℝ) :
    avg (fun s : V → X => ∑ i, f i (s i)) = ∑ i, avg (f i) := by
  classical
  rw [avg_sum univ (fun i (s : V → X) => f i (s i))]
  exact sum_congr rfl fun i _ => by simpa only [group_uni,avg] using groupLaw_at uni_sum i (f i)

theorem sample_bound {r : ℕ} [NeZero r] (hδ : 0 < δ) (hd : δ ≤ 1) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    prob (fun s : Fin r → X => avg f + δ < avg (fun i => f (s i))) ≤
      exp (-(ν δ)*r) * exp (-(ν δ)*r) := by
  let g (s : Fin r → X) := ∑ i, f (s i)
  have lip : Changes (fun i => if i ∈ (univ : Finset (Fin r)) then 2 else 0) g := by
    intro i s t h
    have eq : ∑ j ∈ univ.erase i, f (s j) = ∑ j ∈ univ.erase i, f (t j) :=
      sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
    unfold g
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => f (t j)) (mem_univ i),
      eq,add_sub_add_right_eq_sub,abs_sub_le_iff]
    simp only [mem_univ,ite_true]
    constructor <;> linarith [hf (s i),hf (t i)]
  have e : avg g = r * avg f := by
    unfold g
    rw [avg_sample (fun _ : Fin r => f),sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [← exp_add,show -(ν δ)*r + -(ν δ)*r = -(δ^2/16)*r by unfold ν; ring]
  refine (prob_mono ?_).trans (prob_upper g univ lip hδ hd r (by simp))
  intro s hs
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  rw [avg_eq (fun i => f (s i)),Fintype.card_fin,lt_inv_mul_iff₀ hr] at hs
  rw [e]
  unfold g
  linarith only [hs]

end
end PathPair.Price
