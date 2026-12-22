import Conjectures.Erdos1032UpperDefs
import Conjectures.Erdos917Edges

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}


def arcs (G : SimpleGraph (Fin n)) : Finset (ID n) :=
  univ.filter fun i => G.Adj i.1 i.2

theorem arcs_lower (deg : ∀ x, d ≤ G.degree x) : n*d ≤ (arcs G).card := by
  have sum : (arcs G).card = ∑ x, G.degree x := by
    unfold arcs
    rw [card_filter,Fintype.sum_prod_type]
    refine sum_congr rfl ?_
    intro x _
    rw [← card_filter,← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  rw [sum]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun x _ => deg x)

theorem individual (h : Erdos917.Critical G 3) (i : ID n) :
    ∃ p : Paint n, i ∈ arcs G → ∀ x y, G.Adj x y → p x = p y →
      i = (x,y) ∨ i = (y,x) := by
  by_cases m : i ∈ arcs G
  · let H : SimpleGraph (Fin n) := {
      Adj := fun x y => G.Adj x y ∧ i ≠ (x,y) ∧ i ≠ (y,x)
      symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
      loopless := ⟨fun x e => e.1.ne rfl⟩ }
    have sub : H < G := by
      refine lt_of_le_not_ge (fun _ _ e => e.1) ?_
      intro g
      have adj : G.Adj i.1 i.2 := (mem_filter.mp m).2
      exact (g adj).2.1 rfl
    obtain ⟨c⟩ := h.2 H sub
    refine ⟨c,?_⟩
    intro _ x y a eq
    by_contra! neq
    exact c.valid (show H.Adj x y from ⟨a,neq⟩) eq
  exact ⟨fun _ => 0,fun t => (m t).elim⟩

theorem witnesses (h : Erdos917.Critical G 3) : ∃ f, Errors G (arcs G) f := by
  choose f ef using individual h
  refine ⟨f,?_⟩
  intro x y adj
  have sub : ((arcs G).filter fun i => f i x = f i y) ⊆ {(x,y),(y,x)} := by
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    exact mem_insert.mpr ((ef i m x y adj e).imp_right mem_singleton.mpr)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
end
end Erdos1032.Upper
