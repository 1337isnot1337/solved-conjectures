import Conjectures.ABSSPartCanonical

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {T : Finset ι} {S : ι → Finset V} {B : ι → Finset (Perm V)}

def Local (T : Finset ι) (S : ι → Finset V) (B : ι → Finset (Perm V)) : Prop :=
  ∀ i ∈ T, ∀ σ ∈ B i, block (S i) σ ⊆ B i

theorem Local.member (l : Local T S B) {z : Atom ι V} (m : z ∈ atoms T S B) :
    z.2 ⊆ B z.1 := by
  obtain ⟨h,σ,w,r⟩ := mem_atoms.mp m
  rw [r]
  exact l _ h _ w

theorem identical {z u : Atom ι V} (m : z ∈ atoms T S B) (n : u ∈ atoms T S B)
    (e : z.1 = u.1) {ω : Perm V} (a : ω ∈ z.2) (b : ω ∈ u.2) : z = u := by
  obtain ⟨_,σ,_,h⟩ := mem_atoms.mp m
  obtain ⟨_,τ,_,q⟩ := mem_atoms.mp n
  rw [h,e] at a
  rw [q] at b
  exact Prod.ext e (by rw [h,e,q,← block_eq a,← block_eq b])

theorem aggregate {A : Finset (Atom ι V)} {D : ι → Finset (Perm V)}
    (sub : A ⊆ atoms T S B) (cover : ∀ z ∈ A, z.2 ⊆ D z.1) :
    ∑ z ∈ A, vol z.2 ≤ ∑ i ∈ T, vol (D i) := by
  rw [← sum_fiberwise_of_maps_to (t:=T) (g:=Prod.fst)
    (fun z h => (mem_atoms.mp (sub h)).1)]
  refine sum_le_sum ?_
  intro i _
  let U := A.filter fun z => z.1 = i
  have dis : (U : Set (Atom ι V)).PairwiseDisjoint Prod.snd := by
    intro z hz u hu ne
    obtain ⟨m,r⟩ := mem_filter.mp hz
    obtain ⟨n,t⟩ := mem_filter.mp hu
    exact disjoint_left.mpr fun _ a b => ne (identical (sub m) (sub n) (r.trans t.symm) a b)
  have sm : U.biUnion Prod.snd ⊆ D i := by
    intro ω hw
    obtain ⟨z,m,v⟩ := mem_biUnion.mp hw
    obtain ⟨a,r⟩ := mem_filter.mp m
    exact r ▸ cover z a v
  have h := vol_mono sm
  unfold vol at h ⊢
  rw [card_biUnion dis,Nat.cast_sum] at h
  exact h

theorem row_charge (l : Local T S B) (x : V) :
    (∑ z ∈ (atoms T S B).filter (fun z => x ∈ S z.1), vol z.2) ≤
      ∑ i ∈ T, if x ∈ S i then vol (B i) else 0 := by
  have h := aggregate (D:=fun i => if x ∈ S i then B i else ∅)
    (show (atoms T S B).filter (fun z => x ∈ S z.1) ⊆ atoms T S B from filter_subset _ _)
    (fun _ m => by
      rw [ite_eq_left (mem_filter.mp m).2]
      exact l.member (mem_filter.mp m).1)
  refine h.trans (sum_le_sum fun _ _ => ?_)
  split <;> simp [vol]

theorem label_charge (l : Local T S B) (x : V) :
    (∑ z ∈ (atoms T S B).filter (fun z => x ∈ labels S z), vol z.2) ≤
      ∑ i ∈ T, vol ((B i).filter fun σ : Perm V => x ∈ (S i).image σ) := by
  refine aggregate (filter_subset _ _) ?_
  intro z m σ a
  obtain ⟨b,n⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨l.member b a,by rwa [← labels_eq b a]⟩
end
end ABSS.Part
