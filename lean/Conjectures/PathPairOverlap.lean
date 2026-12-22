import Conjectures.PathPairPackSwap
import Conjectures.PathPairEnd

namespace PathPair.Packing
open Finset Function SimpleGraph Equiv
open scoped Classical
noncomputable section

variable {V : Type}

def reindex (H : SimpleGraph V) (f : Perm V) := H.map f.symm.toEmbedding

theorem reindex_adj (H : SimpleGraph V) (f : Perm V) (x y : V) :
    (reindex H f).Adj x y ↔ H.Adj (f x) (f y) := by
  rw [reindex,map_adj]
  constructor
  · rintro ⟨u,v,a,rfl,rfl⟩
    simpa using a
  · intro a
    exact ⟨f x,f y,a,f.symm_apply_apply _,f.symm_apply_apply _⟩

variable [Fintype V]

theorem reindex_degree (H : SimpleGraph V) (f : Perm V) :
    (reindex H f).maxDegree ≤ H.maxDegree :=
  Main.map_bound (reindex H f) H f.symm.toEmbedding rfl

def overlap (G H : SimpleGraph V) (f : Perm V) :=
  univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ H.Adj (f p.1) (f p.2)

variable {G H : SimpleGraph V} {f : Perm V} {x y z : V}

theorem mem_overlap : (x,y) ∈ overlap G H f ↔ G.Adj x y ∧ (reindex H f).Adj x y := by
  simp [overlap,reindex_adj]

theorem after_swap (u v : V) : (u,v) ∈ overlap G H ((swap x z).trans f) ↔
    G.Adj u v ∧ (reindex H f).Adj (swap x z u) (swap x z v) := by
  rw [mem_overlap, reindex_adj, reindex_adj]
  rfl

theorem improve (bad : (x,y) ∈ overlap G H f) (free : Free G (reindex H f) x y z) :
    (overlap G H ((swap x z).trans f)).card < (overlap G H f).card := by
  apply card_lt_card
  constructor
  · rintro ⟨u,v⟩ h
    obtain ⟨a,c⟩ := (after_swap u v).mp h
    exact mem_overlap.mpr ⟨a,free.transfer a c⟩
  · intro sub
    have a := (after_swap x y).mp (sub bad)
    exact free.remove a.1 a.2

end
end PathPair.Packing
