import Conjectures.ABSSNearRisk
import Conjectures.ABSSNearEvents

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
namespace Round
variable {A : Round S} {τ γ t r : ℝ} {b : Bool} {x i j C D : V}
variable (h : A.Rarity τ γ t r)
include h

theorem Rarity.node_prob (hx : x ∈ S.live b) :
    A.failure (A.nodeTest γ b x) ≤
      2*r + (2*(1+2*A.B*A.d)*r + 2*A.B*r) := by
  rw [two_mul r]
  refine A.failure_and (A.failure_and (h.trial_prob (h.thin.strength b x hx))
    (h.trial_prob (h.thin.pairs b x hx))) ?_
  cases b
  · refine (h.row_prob x).trans ?_
    have bn := zero_le_one.trans h.limits.b1
    have dn := A.sh.d0
    have rn := h.r0
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg bn dn]) rn
  · exact h.col_prob hx

theorem Rarity.side_prob (C : V) (b : Bool) :
    A.failure (A.sideTest γ C b) ≤
      2*r + 2*A.B*(2*r + (2*(1+2*A.B*A.d)*r + 2*A.B*r)) := by
  have bn := zero_lt_one.trans_le h.limits.b1
  have dn := A.sh.d0
  have rn := h.r0
  have wide : 1 ≤ τ*(2*A.B) := by linarith only [h.limits.wideB]
  refine A.failure_and (h.track_prob (fun _ hx => (G.mem_pool.mp hx).1)
    (part_size (A:=A) b C) (by positivity) wide h.group) ?_
  exact A.failure_all (F:=A.nodeTest γ b) (by positivity) (part_size (A:=A) b C)
    (fun _ hx => h.node_prob (G.mem_pool.mp hx).1)

theorem Rarity.group_prob (C : V) :
    A.failure (A.groupTest γ C) ≤ groupRisk A.B A.d r := by
  rw [groupRisk,two_mul]
  exact A.failure_and (h.side_prob C false) (h.side_prob C true)

omit h in
theorem select (A : Round S) (h : A.Limits τ γ t) (s : A.Thin τ)
    (trial : 2*exp (-(t*γ)/2) ≤ r) (group : A.rejectRisk (2*A.B) γ ≤ r)
    (row : A.rejectRisk A.d γ ≤ r) (col : A.rejectRisk A.Q γ ≤ r)
    (budget : 4*((1+2*A.B*A.d)^6+1)*groupRisk A.B A.d r ≤ 1) :
    ∃ ω, A.Good γ ω := by
  have rare : A.Rarity τ γ t r := ⟨h,s,trial,group,row,col⟩
  obtain ⟨ω,ok⟩ := Board.local_lemma A.sh A.prop_pos (prop_sum _ _) (A.groupTest γ)
    (A.group_local γ) rare.group_prob budget
  exact ⟨ω,A.tests_good ok⟩

end Round

end
end ABSS
