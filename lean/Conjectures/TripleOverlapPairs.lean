import Conjectures.TripleOverlapArcs

/-! A simultaneous strike requires a common guest neighbor. -/

namespace ABSS.Round
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  (A : Round S) {a : Cell V}

def overlap (G : Board V) (x y : V) :=
  (((univ.filter (G.R x)) ∩ (univ.filter (G.R y))).card:ℝ)

theorem joint_bound (va : S.allowed a) (c : Cell V) :
    A.both a c ≤ A.Q * (overlap G a.1 c.1 * A.r) := by
  let U := S.cells.filter fun z => G.edge a z ∧ G.edge c z
  let T := (univ.filter (G.R a.1)) ∩ (univ.filter (G.R c.1))
  have sub : U ⊆ S.clash a := fun z h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have maps : ∀ z ∈ U, z.1 ∈ T := by
    intro z h
    obtain ⟨_,az,cz⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,az.1⟩,mem_filter.mpr ⟨mem_univ _,cz.1⟩⟩
  rw [both,A.M.risk_sum]
  have h := A.sum_by_row va U T sub maps (Function.uncurry A.P) (fun _ => A.r)
    (fun _ => A.r0) (fun z _ => A.max_p z.1 z.2)
  rw [sum_const,nsmul_eq_mul] at h
  exact h

end
end ABSS.Round
