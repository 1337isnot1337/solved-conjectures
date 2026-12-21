import Conjectures.OddEquationGeneric

/-! Move two centers in a single block to read off its normal vector. -/
namespace OddEquation
open Finset
noncomputable section

variable {B : Type} [DecidableEq B] {E : B → Law}

def allNormal (E : B → Law) (c : Center E) := (E c.1).normal c.2

theorem move_pair {z : Center E → ℝ} (hz : faces E z) (b : B) (i j : (E b).Label) :
    faces E (fun l => z l + pair (allNormal E) ⟨b,i⟩ ⟨b,j⟩ l) := by
  refine ⟨fun l => (hz.1 l).add (pair_Q (v:=allNormal E) (fun _ => Q.int _) _ _ _),?_⟩
  intro c
  simp only [mul_add,sum_add_distrib,hz.2]
  apply add_eq_left.mpr
  by_cases hc : c = b
  · subst c
    have h (k : (E b).Label) :
        pair (allNormal E) ⟨b,i⟩ ⟨b,j⟩ ⟨b,k⟩ = pair (E b).normal i j k := by
      simp [pair,allNormal]
    simp_rw [h]
    rw [pair_sum,mul_comm,sub_self]
  · simp [pair,hc]

variable [Fintype B] {z : Center E → ℝ} {b : B} {s : Choice E (E b)}

theorem tangent (hz : regular E z) (hs : score (E b).a s z = 0)
    (c : B) (i j : (E c).Label) :
    grouped (E b).a s ⟨c,i⟩ * (E c).normal j =
      grouped (E b).a s ⟨c,j⟩ * (E c).normal i := by
  have h := hz.2.2 b s hs _ (move_pair hz.1 c i j)
  rw [score_group] at h hs
  simp only [mul_add,sum_add_distrib,pair_sum] at h
  unfold allNormal at h
  dsimp only at h
  linarith

theorem proportional (hz : regular E z) (hs : score (E b).a s z = 0)
    (c : B) (i : (E c).Label) (hi : grouped (E b).a s ⟨c,i⟩ ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ j, grouped (E b).a s ⟨c,j⟩ = t * (E c).normal j := by
  refine ⟨_ ,div_ne_zero hi ((E c).normal_ne i),fun j => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff ((E c).normal_ne i)]
  exact tangent hz hs c j i

end
end OddEquation
