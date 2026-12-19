import Conjectures.EightCycleShort

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

theorem Joins.split (h : Joins G 8 x u y v) (hn : ¬ Close G x y) : TwoArcs G x u y := by
  obtain ⟨l,hc,hl,hu,hy⟩ := h.start
  have hym : y ∈ l := (List.mem_cons.mp hy.mem).resolve_left
    (fun e => hn (Or.inl e.symm))
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hym
  have ha := hc.edges
  change ∀ e ∈ arc x (p++y::q) x, _ at ha
  rw [arc_split] at ha
  have hp : 2 < p.length := by
    by_contra! ht
    exact hn (arc_close ht (fun e he => ha e (List.mem_append.mpr (Or.inl he))))
  have hq : 2 < q.length := by
    by_contra! ht
    exact hn (arc_close ht (fun e he => ha e (List.mem_append.mpr (Or.inr he)))).symm
  simp only [List.length_cons,List.length_append] at hl
  obtain ⟨a,b,c,rfl⟩ := list_three (l:=p) (by omega)
  obtain ⟨f,e,d,rfl⟩ := list_three (l:=q) (by omega)
  exact opposite (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) hc hu

def live (G : SimpleGraph α) (x : α) := ∃ u, G.Adj x u

theorem Ordinary.far (h : Ordinary G) (hx : G.Adj x u) (hy : live G y)
    (hn : ¬ Close G x y) : TwoArcs G x u y := by
  obtain ⟨v,hv⟩ := hy
  apply Joins.split (v:=v) _ hn
  apply h hx hv
  rintro (⟨rfl,_⟩|⟨rfl,rfl⟩)
  · exact hn (Or.inl rfl)
  · exact hn (Or.inr (Or.inl hx))

theorem Ordinary.diameter (h : Ordinary G) (hx : live G x) (hy : live G y) :
    Close G x y ∨ ∃ a b c, Four G x a b c y := by
  by_cases hn : Close G x y
  · exact Or.inl hn
  obtain ⟨u,hu⟩ := hx
  obtain ⟨a,b,c,_,_,_,hf,_⟩ := h.far hu hy hn
  exact Or.inr ⟨a,b,c,hf⟩

end
end EightCycle
