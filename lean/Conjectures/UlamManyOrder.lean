import Conjectures.UlamManyEnd
import Conjectures.UlamManyLower
import Conjectures.UlamBound

/-! Two transition values suffice for the greedy decomposition for every k ≥ 4. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section


open Many
variable {k : ℕ}

theorem many_order (hk : 4 ≤ k) (sim : Simultaneous k) :
    Order k (rate k) := by
  obtain ⟨c,hc,steps⟩ := Many.step hk sim
  obtain ⟨d,pd,low⟩ := many_lower hk
  refine ⟨d,48/c,pd,by positivity,?_⟩
  filter_upwards [steps,low,eventually_gt_atTop 1] with n give ex hn
  have pn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pt := rate_pos hk pn
  have hk' : 0 < k := by omega
  let S : Finset ℝ := {(n:ℝ)^2, pivot k n}
  have pos : ∀ M ∈ S, 0 < M := by
    intro M h
    rcases mem_insert.mp h with rfl | z
    · positivity
    rw [mem_singleton.mp z]
    exact pivot_pos pn k
  have find {m : ℕ} {H : Fin k → System (Fin n)} (h : Inputs H m) (pm : 0 < m) :
      ∃ F, Piece H F ∧ ∃ M ∈ S, c * need m M (rate k n) ≤ F.card := by
    obtain ⟨F,g,a|a⟩ := give h pm
    · exact ⟨F,g,_,mem_insert_self _ _,a⟩
    exact ⟨F,g,_,mem_insert_of_mem (mem_singleton_self _),a⟩
  constructor
  · intro m H h
    obtain ⟨r,s,cost⟩ := decompose hk' pos pt hc find h
    have count : (S.card:ℝ) ≤ 2 := by
      exact_mod_cast ((card_insert_le _ _).trans (by rw [card_singleton]))
    refine ⟨r,s,cost.trans (mul_le_mul_of_nonneg_right ?_ pt.le)⟩
    exact div_le_div_of_nonneg_right (by linarith only [count]) hc.le
  obtain ⟨m,H,i,pm,g⟩ := ex
  exact ⟨m,H,i,example_cost i hk' pm g⟩

end
end Ulam
