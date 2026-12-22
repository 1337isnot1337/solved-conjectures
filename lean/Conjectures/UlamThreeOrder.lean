import Conjectures.UlamBound
import Conjectures.UlamThree
import Conjectures.UlamThreeLower

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

open Filter

theorem three_order : Order 3 (fun n => n^(3/2:ℝ)) := by
  obtain ⟨c,hc,step⟩ := three
  obtain ⟨b,hb,low⟩ := three_lower
  refine ⟨b,48/c,hb,by positivity,?_⟩
  filter_upwards [low,eventually_gt_atTop 1] with n ex hn
  have p : 0 < (n:ℝ) := by positivity
  let T := (n:ℝ)^(3/2:ℝ)
  let S : Finset ℝ := {(n:ℝ)^2,(n:ℝ)^(9/4:ℝ)}
  have pos : ∀ M ∈ S, 0 < M := by
    intro M h
    rcases mem_insert.mp h with rfl|z
    · positivity
    rw [mem_singleton.mp z]
    positivity
  have give {m : ℕ} {H : Fin 3 → System (Fin n)} (h : Inputs H m) (pm : 0 < m) :
      ∃ F, Piece H F ∧ ∃ M ∈ S, c * need m M T ≤ F.card := by
    obtain ⟨F,g,a|a⟩ := step h hn pm
    · exact ⟨F,g,_,mem_insert_self _ _,a⟩
    exact ⟨F,g,_,mem_insert_of_mem (mem_singleton_self _),a⟩
  constructor
  · intro m H h
    have pt : 0 < T := by unfold T; positivity
    obtain ⟨r,s,cost⟩ := decompose (by decide : 0 < 3) pos pt hc give h
    have count : (S.card:ℝ) ≤ 2 := by
      exact_mod_cast ((card_insert_le _ _).trans (by rw [card_singleton]))
    refine ⟨r,s,cost.trans (mul_le_mul_of_nonneg_right ?_ pt.le)⟩
    exact div_le_div_of_nonneg_right (by linarith only [count]) hc.le
  obtain ⟨m,H,i,pm,g⟩ := ex
  have e : rate 3 n = (n:ℝ)^(3/2:ℝ) := by norm_num [rate]
  rw [← e]
  exact ⟨m,H,i,example_cost i (by decide) pm g⟩

end
end Ulam
