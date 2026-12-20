import Conjectures.ABSSPartSwitch

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {T : Finset ι} {S : ι → Finset V} {B : ι → Finset (Perm V)}

abbrev Atom (ι V : Type) := ι × Finset (Perm V)

def atoms (T : Finset ι) (S : ι → Finset V) (B : ι → Finset (Perm V)) :
    Finset (Atom ι V) :=
  T.biUnion fun i => (B i).image fun σ => (i,block (S i) σ)

def labels (S : ι → Finset V) (z : Atom ι V) : Finset V :=
  z.2.biUnion fun σ => (S z.1).image σ

theorem mem_atoms {z : Atom ι V} :
    z ∈ atoms T S B ↔ z.1 ∈ T ∧ ∃ σ ∈ B z.1, z.2 = block (S z.1) σ := by
  constructor
  · intro m
    obtain ⟨i,u,q⟩ := mem_biUnion.mp m
    obtain ⟨σ,h,rfl⟩ := mem_image.mp q
    exact ⟨u,σ,h,rfl⟩
  rintro ⟨u,σ,h,m⟩
  exact mem_biUnion.mpr ⟨_,u,mem_image.mpr ⟨σ,h,Prod.ext rfl m.symm⟩⟩

theorem labels_eq {z : Atom ι V} (m : z ∈ atoms T S B) {σ : Perm V} (h : σ ∈ z.2) :
    labels S z = (S z.1).image σ := by
  obtain ⟨_,τ,_,q⟩ := mem_atoms.mp m
  refine Subset.antisymm ?_ (fun _ a => mem_biUnion.mpr ⟨_,h,a⟩)
  intro y hy
  obtain ⟨π,u,l⟩ := mem_biUnion.mp hy
  obtain ⟨x,b,rfl⟩ := mem_image.mp l
  rw [q] at h u
  exact mem_image.mpr ⟨_,b,(mem_block.mp h x b).trans (mem_block.mp u _ b).symm⟩

def near (T : Finset ι) (S : ι → Finset V) (B : ι → Finset (Perm V)) (z : Atom ι V) :=
  (atoms T S B).filter fun u =>
    ¬Disjoint (S z.1) (S u.1) ∨ ¬Disjoint (labels S z) (labels S u)

theorem remote {z : Atom ι V} (m : z ∈ atoms T S B)
    {U : Finset (Atom ι V)} (sub : U ⊆ atoms T S B) (dis : Disjoint U (near T S B z)) :
    vol (z.2 ∩ avoid Prod.snd U) * Fintype.card (Perm V) ≤
      vol z.2 * vol (avoid Prod.snd U) := by
  obtain ⟨_,τ,_,q⟩ := mem_atoms.mp m
  rw [q]
  apply negative
  intro x hx σ hσ same y
  refine mem_avoid.mpr ?_
  intro u hu h
  have sep : Disjoint (S z.1) (S u.1) ∧ Disjoint (labels S z) (labels S u) := by
    by_contra! p
    have bad : ¬Disjoint (S z.1) (S u.1) ∨ ¬Disjoint (labels S z) (labels S u) :=
      or_iff_not_imp_left.mpr fun d => p (of_not_not d)
    exact disjoint_left.mp dis hu (mem_filter.mpr ⟨sub hu,bad⟩)
  obtain ⟨_,π,_,l⟩ := mem_atoms.mp (sub hu)
  apply mem_avoid.mp hσ u hu
  rw [l]
  apply mem_block.mpr
  intro v hv
  have vx : v ≠ x := fun e => disjoint_left.mp sep.1 hx (e ▸ hv)
  have vy : v ≠ y := by
    intro e
    have a : τ x ∈ labels S z := by
      rw [labels_eq m (show τ ∈ z.2 by rw [q]; exact block_self ..)]
      exact mem_image_of_mem _ hx
    apply disjoint_left.mp sep.2 a
    rw [labels_eq (sub hu) h]
    exact mem_image.mpr ⟨v,hv,by rw [e,exchange_right,same]⟩
  rw [← exchange_other vx vy σ]
  exact mem_block.mp (show exchange x y σ ∈ block (S u.1) π from l ▸ h) _ hv
end
end ABSS.Part
