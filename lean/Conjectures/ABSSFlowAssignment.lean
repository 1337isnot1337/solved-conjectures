import Conjectures.ABSSFlowConflicts

/-! Choose all block bijections simultaneously and retain their support guarantees. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {b K : ℝ}
  {X I : V → Finset V} {R L : V → V → Prop}
variable {w : V → V → ℝ}

theorem assign (pb : 0 < b)
    (rs : ∀ ⦃x y⦄, R x y → R y x) (ls : ∀ ⦃i j⦄, L i j → L j i)
    (ok : ∀ z, Block (X z) (I z) w b K)
    (small : ∀ z, ∑ t, (pairs R (X z) (X t):ℝ)*pairs L (I z) (I t) ≤
      b^2/(100000*K^2)) :
    ∃ f : V → V → V, (∀ z, Set.BijOn (f z) ↑(X z) ↑(I z)) ∧
      (∀ z, ∀ x ∈ X z, 0 < w x (f z x)) ∧
      ∀ z t, z ≠ t → ∀ x ∈ X z, ∀ y ∈ X t, R x y → ¬ L (f z x) (f t y) := by
  choose p hp using fun z => sample (ok z) pb
  obtain ⟨f,pos,good⟩ := avoid_pairs (conflict X I R L)
    (fun z => (hp z).nn) (fun z => (hp z).one) conflict_reads
    (charge_sym X I b K rs ls) (charge_row pb small) (chance_conflict R L hp)
  have bij := fun z => (hp z).bij (f z) (pos z)
  refine ⟨f,bij,fun z => (hp z).uses _ (pos z),?_⟩
  intro z t ne x hx y hy xy bad
  apply good z t
  refine ⟨((x,y),(f z x,f t y)),?_,ne,rfl,rfl⟩
  exact mem_product.mpr ⟨mem_cells.mpr ⟨⟨hx,hy⟩,xy⟩,
    mem_cells.mpr ⟨⟨(bij z).mapsTo hx,(bij t).mapsTo hy⟩,bad⟩⟩

end
end ABSS.Flow
