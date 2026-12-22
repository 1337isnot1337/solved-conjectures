import Conjectures.PathPairEmbed

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W X : Type} {G H : SimpleGraph V} {x y a c : I → V} {r J : ℕ}

namespace Reserve

def copies (G : SimpleGraph W) : SimpleGraph (Fin 7 × W) where
  Adj u v := u.1 = v.1 ∧ G.Adj u.2 v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

theorem copies_degree [Fintype W] (G : SimpleGraph W) :
    (copies G).maxDegree ≤ G.maxDegree := by
  apply maxDegree_le_of_forall_degree_le
  intro v
  have sub : (copies G).neighborFinset v ⊆ (G.neighborFinset v.2).image (Prod.mk v.1) := by
    intro w hw
    obtain ⟨e,a⟩ := (mem_neighborFinset _ _ _).mp hw
    exact mem_image.mpr ⟨w.2,(mem_neighborFinset _ _ _).mpr a,Prod.ext e rfl⟩
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_neighborFinset_eq_degree]
  exact G.degree_le_maxDegree _

theorem copy_routes (t : I → Fin 7) (h : Routes G x y) :
    Routes (copies G) (fun i => (t i,x i)) (fun i => (t i,y i)) := by
  obtain ⟨p,_,dis⟩ := h
  let f (i : I) : G →g copies G := ⟨Prod.mk (t i),fun a => ⟨rfl,a⟩⟩
  refine Routes.of_walks (fun i => (p i).map (f i)) ?_
  intro i j ne e hi hj
  rw [Walk.edges_map,List.mem_map] at hi hj
  obtain ⟨u,pu,rfl⟩ := hi
  obtain ⟨v,pv,eq⟩ := hj
  have proj (l : I) (w : Sym2 V) : Sym2.map Prod.snd (Sym2.map (f l) w) = w := by
    induction w using Sym2.inductionOn
    rfl
  have same : v = u := (proj j v).symm.trans ((congrArg (Sym2.map Prod.snd) eq).trans (proj i u))
  exact dis i j ne u pu (same ▸ pv)

end Reserve
end
end PathPair
