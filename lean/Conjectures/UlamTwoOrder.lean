import Conjectures.UlamTwoOverlap
import Conjectures.UlamTwoNeed
import Conjectures.UlamTwoLower
import Conjectures.UlamBound

/-! At k=2 the two common-piece scales together suffice for the greedy decomposition. The transition examples give the matching lower order. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section


open Duo Real

theorem two_order (emb : EmbeddingLemma) (small : SmallPairs) :
    Order 2 (rate 2) := by
  obtain ⟨b,pb,overlap⟩ := two_overlap emb small
  obtain ⟨a,pa,low⟩ := two_lower
  refine ⟨a,24/(b/10),pa,by positivity,?_⟩
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [overlap,low,eventually_gt_atTop 1,lim.eventually (eventually_ge_atTop 1)]
    with n upper ex big hl
  have pn : (1:ℝ) < n := by exact_mod_cast big
  obtain ⟨pv,pt⟩ := amounts pn
  let S : Finset ℝ := {pivot n}
  have pos : ∀ M ∈ S, 0 < M := fun M h => (mem_singleton.mp h).symm ▸ pv
  have step {m : ℕ} {H : Fin 2 → System (Fin n)} (i : Inputs H m) (pm : 0 < m) :
      ∃ F, Piece H F ∧ ∃ M ∈ S, b/10 * need m M (rate 2 n) ≤ F.card := by
    obtain ⟨F,g,f⟩ := upper i pm
    refine ⟨F,g,_,mem_singleton_self _,?_⟩
    have charge := budget_le pn hl pm (t:=sqrt ((m:ℝ)/n)) rfl
    linarith only [f,mul_le_mul_of_nonneg_left charge pb.le]
  constructor
  · intro m H h
    obtain ⟨r,s,cost⟩ := decompose (by decide : 0 < 2) pos pt
      (show 0 < b/10 by positivity) step h
    exact ⟨r,s,by simpa [S] using cost⟩
  obtain ⟨m,H,h,pm,g⟩ := ex
  exact ⟨m,H,h,example_cost h (by decide) pm g⟩

end
end Ulam
