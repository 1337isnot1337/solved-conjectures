import Conjectures.KitaevMarked
import Conjectures.KitaevRestoreAll

/-! At each step the outside vertices split into deferred groups and
the good tours with their residual matching. Constrain the matching
by one more neighborhood precisely when deferring an even group. -/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
    {D : SemiTransitive G} {X Y W A B Z : Finset V}

def span (G : SimpleGraph V) (Y : Finset V) := Y ∪ neighbors G Y

structure Frontier (D : SemiTransitive G) (X Y W : Finset V) (H : SimpleGraph V) : Prop where
  earlier : Pending D X W H
  subset : Y ⊆ X
  sep : Disjoint W (span G Y)
  safe : H ≤ G
  cross : crossing G Y ≤ H
  rest : Remainder H D.costs ((univ \ W) \ span G Y)

theorem Optimum.start (opt : Optimum G X) (D : SemiTransitive G) : Frontier D X X ∅ G := by
  obtain ⟨ts,m,cyc,un,sub,paired⟩ := opt.outside_partition
  have initial := (Remainder.cycles D G ts cyc un).extend
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx) ⟨m,paired⟩
  rw [union_sdiff_of_subset sub] at initial
  exact ⟨.empty,Subset.rfl,by simp,le_rfl,crossing_le,by rw [sdiff_empty]; exact initial⟩

theorem Frontier.portions (f : Frontier D X Y W H) : Portions D (univ \ span G Y) := by
  have split : univ \ span G Y = (univ \ W) \ span G Y ∪ W := by
    ext v
    have m : v ∈ W → v ∉ span G Y := fun hv => disjoint_left.mp f.sep hv
    simp only [mem_sdiff,mem_univ,mem_union]
    tauto
  rw [split]
  exact (f.rest.portions f.safe).add
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 hy) f.earlier.even

theorem Frontier.zone (f : Frontier D X Y W H) (s : Stage G Y) :
    Region G (H ⊓ available G Y) Y (univ \ W) := by
  refine ⟨s.independent,?_,inf_le_right,le_inf f.cross (crossing_available s.independent Subset.rfl)⟩
  intro a ha _ v adj
  exact mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp f.sep
    (mem_union_right Y (mem_neighbors.mpr ⟨a,ha,adj⟩))⟩

theorem Frontier.tighten (f : Frontier D X Y W H) :
    Remainder (H ⊓ available G Y) D.costs ((univ \ W) \ span G Y) := by
  refine f.rest.restrict ?_
  intro a ha b hb e
  refine ⟨e,f.safe e,?_,?_⟩
  · exact fun x hx adj => ((mem_sdiff.mp ha).2
      (mem_union_right Y (mem_neighbors.mpr ⟨x,hx,adj⟩))).elim
  exact fun x hx adj => ((mem_sdiff.mp hb).2
    (mem_union_right Y (mem_neighbors.mpr ⟨x,hx,adj⟩))).elim

theorem Removal.split (rem : Removal G Y (neighbors G Y) A B) (s : Stage G Y) :
    span G (Y \ A) = span G Y \ (A ∪ B) := by
  unfold span
  rw [rem.neighborhood rfl]
  ext v
  have ma : v ∈ A → v ∈ Y := fun h => rem.letters h
  have mb : v ∈ B → v ∈ neighbors G Y := fun h => rem.labels h
  have no : v ∈ Y → v ∉ neighbors G Y := fun h => disjoint_left.mp s.disjoint h
  simp only [mem_union,mem_sdiff]
  tauto

theorem Frontier.keep (f : Frontier D X Y W H) (s : Stage G Y)
    (rem : Removal G Y (neighbors G Y) A B) (part : Remainder H D.costs (A ∪ B)) :
    Frontier D X (Y \ A) W H := by
  have sub : A ∪ B ⊆ span G Y := union_subset_union rem.letters rem.labels
  have sep := f.sep.mono_right sub
  refine ⟨f.earlier,sdiff_subset.trans f.subset,?_,f.safe,
    (crossing_mono sdiff_subset).trans f.cross,?_⟩
  · rw [rem.split s]
    exact f.sep.mono_right sdiff_subset
  have eq : (univ \ W) \ span G (Y \ A) = ((univ \ W) \ span G Y) ∪ (A ∪ B) := by
    rw [rem.split s]
    ext v
    have m : v ∈ A ∪ B → v ∉ W := fun h => disjoint_right.mp sep h
    simp only [mem_sdiff,mem_univ,mem_union] at m ⊢
    tauto
  rw [eq]
  exact f.rest.join (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (sub hy)) part

theorem Frontier.defer (f : Frontier D X Y W H) (s : Stage G Y)
    (rem : Removal G Y (neighbors G Y) A B) (d : Drop D A B)
    (even : A.card = B.card + 2 ∨ A.card = B.card + 4) :
    Frontier D X (Y \ A) (W ∪ (A ∪ B)) (H ⊓ available G Y) := by
  have sub : A ∪ B ⊆ span G Y := union_subset_union rem.letters rem.labels
  have pending := f.earlier.step (f.sep.mono_right sub) (f.zone s) f.subset rem.letters d even
  refine ⟨pending,sdiff_subset.trans f.subset,?_,inf_le_left.trans f.safe,
    (crossing_mono sdiff_subset).trans (f.zone s).cross,?_⟩
  · rw [rem.split s]
    exact disjoint_union_left.mpr ⟨f.sep.mono_right sdiff_subset,
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx⟩
  have eq : (univ \ (W ∪ (A ∪ B))) \ span G (Y \ A) = (univ \ W) \ span G Y := by
    rw [rem.split s]
    ext v
    have m : v ∈ A ∪ B → v ∈ span G Y := fun h => sub h
    simp only [mem_sdiff,mem_univ,mem_union] at m ⊢
    tauto
  rw [eq]
  exact f.tighten

end
end KitaevTours.Surplus
