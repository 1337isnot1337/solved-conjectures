import Conjectures.MubayiLeaf
import Conjectures.MubayiJoinSum

/-! A finite simple 3-graph for each finite binary tree. -/

namespace LiuMubayiNonjump.Canopy

theorem Realizes.node {l r : Tree} {A B : Rooted} (hl : Realizes l A) (hr : Realizes r B) :
    Realizes (.node l r) (graft A B) := by
  constructor
  · intro w hw
    obtain ⟨a,b,x,hx,y,hy,ha,hb,m,eq⟩ := decompose A B w hw
    rw [Feasible]
    exact ⟨a,b,x A.top,y B.top,Pol A.edges x,Pol B.edges y,hw.1 _,ha,hb,m,
      hl.upper _ hx,hr.upper _ hy,Pol_nonneg _ _ hw.1,
      ((congrArg (Pol (graft A B).edges) eq).trans (assembled_pol _ _ _ hx hy)).le⟩
  · intro t v h
    rw [Feasible] at h
    obtain ⟨a,b,u,z,p,q,ht,ha,hb,m,hu,hz,-,le⟩ := h
    obtain ⟨x,hx,ex,px⟩ := hl.attain _ _ hu
    obtain ⟨y,hy,ey,qy⟩ := hr.attain _ _ hz
    refine ⟨assembled A B t a b x y, assembled_mem ht ha hb m hx hy, rfl, le.trans ?_⟩
    rw [assembled_pol _ _ _ hx hy, ex, ey]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left px (pow_nonneg ha 3)))
      (mul_le_mul_of_nonneg_left qy (pow_nonneg hb 3))

/-- Both directions of the feasible-value characterization are witnessed
by the same graph for all choices of the root mass. -/
theorem model (T : Tree) : ∃ R : Rooted, Realizes T R := by
  induction T with
  | stop => exact ⟨leaf, leaf_realizes⟩
  | node l r ihl ihr =>
    obtain ⟨A, ha⟩ := ihl
    obtain ⟨B, hb⟩ := ihr
    exact ⟨graft A B, ha.node hb⟩

end LiuMubayiNonjump.Canopy
