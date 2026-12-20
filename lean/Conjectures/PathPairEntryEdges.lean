import Conjectures.PathPairEmbed

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

def enter (x y a c : I → V) (i : I) (e : Sym2 V) :=
  e = s(x i,a i) ∨ e = s(y i,c i)

theorem Routes.attach (rt : Routes G a c)
    (left : ∀ i, H.Adj (x i) (a i)) (right : ∀ i, H.Adj (y i) (c i))
    (hleft : ∀ i, ¬ G.Adj (x i) (a i)) (hright : ∀ i, ¬ G.Adj (y i) (c i))
    (distinct : ∀ i j e, enter x y a c i e → enter x y a c j e → i = j) :
    Routes (G ⊔ H) x y := by
  obtain ⟨p,_,dis⟩ := rt
  have inc (i : I) : ∀ e ∈ (p i).edges, e ∈ (G ⊔ H).edgeSet :=
    fun _ h => edgeSet_mono le_sup_left ((p i).edges_subset_edgeSet h)
  let l (i : I) : (G ⊔ H).Adj (x i) (a i) := Or.inr (left i)
  let r (i : I) : (G ⊔ H).Adj (c i) (y i) := Or.inr (right i).symm
  let q (i : I) := (l i).toWalk.append (((p i).transfer _ (inc i)).append (r i).toWalk)
  have part (i : I) (e : Sym2 V) (he : e ∈ (q i).edges) :
      enter x y a c i e ∨ e ∈ (p i).edges := by
    simp only [q,Walk.edges_append,Walk.edges_transfer,Adj.edges_toWalk,
      List.mem_append,List.mem_singleton] at he
    rcases he with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (h.trans (Sym2.eq_swap)))
  have ext (i j : I) (e : Sym2 V) (h : enter x y a c i e) (m : e ∈ (p j).edges) : False := by
    have k := (p j).edges_subset_edgeSet m
    rcases h with rfl|rfl
    · exact hleft i k
    · exact hright i k
  refine Routes.of_walks q ?_
  intro i j ne e h k
  rcases part i e h with l|u <;> rcases part j e k with r|v
  · exact ne (distinct i j e l r)
  · exact ext i j e l v
  · exact ext j i e r u
  · exact dis i j ne e u v

end
end PathPair
