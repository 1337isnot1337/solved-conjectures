import Conjectures.UlamLowDefs

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {u v w : Fin k → ℝ}

theorem Caps.pos (c : Caps S u v w) (i : Fin k) : (0:ℝ) < (S i).card := by
  exact_mod_cast card_pos.mpr (c.active i)

theorem Caps.inhabited (c : Caps S u v w) : Nonempty (Tuple S) := by
  choose f h using c.active
  exact ⟨fun i => ⟨f i,h i⟩⟩

theorem sub_prob {B : Side n} (p : B.Nonempty) (E : (Fin 3 → Fin n) → Prop) [DecidablePred E]
    {a : ℝ} (b : ((B.filter E).card:ℝ) ≤ a*B.card) :
    prob (fun t : ↥B => E t.val) ≤ a := by
  let T := univ.filter fun t : ↥B => E t.val
  have h : T.card ≤ (B.filter E).card :=
    card_le_card_of_injOn Subtype.val (fun t m => mem_filter.mpr
      ⟨t.property,(mem_filter.mp m).2⟩) Subtype.val_injective.injOn
  refine (prob_mono (F:=fun t => t ∈ T) (fun _ a => mem_filter.mpr ⟨mem_univ _,a⟩)).trans ?_
  rw [Embed.prob_mem,Fintype.card_coe,div_le_iff₀ (by exact_mod_cast card_pos.mpr p)]
  exact le_trans (by exact_mod_cast h) b


theorem all_prob (P : ∀ i, ↥(S i) → Prop) :
    prob (fun y : Tuple S => ∀ i, P i (y i)) = ∏ i, prob (P i) := by
  simp only [prob,avg_eq,Tuple,Fintype.card_pi,Nat.cast_prod,prod_mul_distrib,prod_inv_distrib]
  rw [Fintype.prod_sum (fun i t => if P i t then (1:ℝ) else 0)]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  simp [Finset.prod_boole]

theorem prescribed {E : Tuple S → Prop} (i : Fin k) (P : ∀ j, ↥(S j) → Prop)
    (inc : ∀ y, E y → ∀ j, P j (y j)) {z : ℝ} {b : Fin k → ℝ}
    (one : prob (P i) ≤ z) (other : ∀ j ∈ univ.erase i, prob (P j) ≤ b j) :
    prob E ≤ z * ∏ j ∈ univ.erase i, b j := by
  refine (prob_mono inc).trans ?_
  rw [all_prob,← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_mul one (prod_le_prod₀ (fun _ _ => prob_nonneg _) other)
    (prod_nonneg fun _ _ => prob_nonneg _) ((prob_nonneg _).trans one)

end
end Ulam.Low
