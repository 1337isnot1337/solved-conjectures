import Conjectures.PCFPickEarly
import Conjectures.PCFPickProb

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {D Ω : Type} [Fintype Ω] [Fintype D] [DecidableEq D] {S : Finset D}
  {x y : D} {J : ℕ}

omit [Fintype D] [DecidableEq D] in
theorem avg_filter (U : Finset D) (P : Ω → D → Prop) [∀ ω, DecidablePred (P ω)] :
    avg (fun ω => ((U.filter (P ω)).card:ℝ)) = ∑ i ∈ U, prob (fun ω => P ω i) := by
  unfold prob
  rw [← avg_sum]
  congr 1
  funext ω
  calc
    _ = ∑ i ∈ U.filter (P ω), (1:ℝ) := by simp
    _ = _ := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : P ω i <;> simp [h]

theorem early_equal (hx : x ∈ S) (hy : y ∈ S) :
    prob (fun w => x ∈ early S J w) = prob (fun w => y ∈ early S J w) := by
  rw [← prob_equiv (reorder (Equiv.swap x y)) (fun w => x ∈ early S J w)]
  simp only [early,mem_filter,hx,hy,earlier_size _ (swap_mem hx hy),Equiv.swap_apply_left]

theorem early_prob (S : Finset D) (J : ℕ) (x : D) :
    prob (fun w => x ∈ early S J w) ≤ J / (S.card:ℝ) := by
  by_cases hx : x ∈ S
  · apply (le_div_iff₀' (show 0 < (S.card:ℝ) by exact_mod_cast card_pos.mpr ⟨x,hx⟩)).mpr
    have h := avg_filter S (fun w y => y ∈ early S J w)
    rw [sum_congr rfl (fun y hy => early_equal hy hx),sum_const,nsmul_eq_mul] at h
    rw [← h]
    refine le_trans (avg_mono ?_) (avg_const (S:=Equiv.Perm D) (J:ℝ)).le
    intro w
    exact_mod_cast (card_le_card (show S.filter (fun y => y ∈ early S J w) ⊆ early S J w
      from fun _ hy => (mem_filter.mp hy).2)).trans (early_size S J w)
  · have h : prob (fun w => x ∈ early S J w) = 0 := by
      simp [prob,early,hx,avg_const]
    rw [h]
    positivity

end
end PCF
