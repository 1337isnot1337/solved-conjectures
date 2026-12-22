import Conjectures.EightCycleQuadCover

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n : ℕ}

theorem Closed.all_edges (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (ad : S a d) :
    arcs S ⊆ cover R S a := by
  rintro ⟨x,b⟩ h
  have xb : S x b := arc_iff.mp h
  by_cases ab : S a b
  · by_cases xa : x = a
    · subst x
      obtain ⟨y,ya,yb⟩ := g.col ab
      exact g.cover_first u sub ab ya yb (by simp)
    exact g.cover_first u sub ab xa xb (by simp)
  obtain ⟨c,y,p,q,r⟩ := g.step ad xb ab
  have cb : c ≠ b := by rintro rfl; contradiction
  have ya : y ≠ a := by rintro rfl; contradiction
  by_cases yx : y = x
  · subst x
    exact g.cover_branch u sub p ya q cb r (by simp)
  have path : (c,y,b) ∈ fourPaths S a x := four_iff.mpr ⟨cb,ya,yx,p,q,r,xb⟩
  exact g.cover_path u sub path (by simp)

theorem Closed.total (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (ad : S a d) :
    (arcs S).card ≤ 4*((links S a).card*(farSet S a).card) := by
  refine (card_le_card (g.all_edges u sub ad)).trans ?_
  unfold cover
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => 4) (fun _ _ =>
    pathEdges_card _ _ _ _)).trans ?_)
  rw [sum_const,smul_eq_mul,card_product,mul_comm]

theorem Closed.degree (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (a : A) :
    (links S a).card ≤ h := by
  by_cases m : (links S a).Nonempty
  · obtain ⟨d,hd⟩ := m
    obtain ⟨x,xa,xd⟩ := g.col (link_iff.mp hd)
    obtain ⟨c,cd,xc⟩ := g.row xd
    obtain ⟨z,zx,zc⟩ := g.col xc
    have path : (d,x,c) ∈ fourPaths S a z :=
      four_iff.mpr ⟨cd.symm,xa,zx.symm,link_iff.mp hd,xd,xc,zc⟩
    have far := last_far u sub path
    exact (card_le_card (g.candidates u sub far)).trans
      (candidates_card u (far_iff.mp far).2.1.symm)
  rw [not_nonempty_iff_eq_empty.mp m,card_empty]
  exact Nat.zero_le _

end
end EightCycle.Quad
