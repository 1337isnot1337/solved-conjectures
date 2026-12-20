import Conjectures.UlamManyMeet

/-! The row relabeling and the permutation on the other two vertices can be merged on all surviving edges. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}
open Duo
variable {V : Type} [DecidableEq V] {Q R : System V} {T U e : Finset V}
  {h : ℕ} {f g : Fin h ↪ V} {i : Fin h} {v : V}


variable {p : Equiv.Perm V} {D : Fin h → System V}

def restore (f : Fin h ↪ V) (D : Fin h → System V) :=
  univ.biUnion fun i => (D i).image (insert (f i))

theorem restore_size (sub : ∀ i, D i ⊆ row Q T (f i)) :
    (restore f D).card = ∑ i, (D i).card := by
  let L := fun i => (D i).image (insert (f i))
  have uniq (i) (e) (he : e ∈ D i) (x : V) (xt : x ∈ T) (xe : x ∈ insert (f i) e) :
      x = f i :=
    (mem_insert.mp xe).resolve_right fun a =>
      disjoint_left.mp (row_membership.mp (sub i he)).2.2 a xt
  have dis : (↑(univ : Finset (Fin h)) : Set _).PairwiseDisjoint L := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e ae be
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ae
    obtain ⟨b,hb,eq⟩ := mem_image.mp be
    exact ne (f.injective (uniq j b hb _ (row_membership.mp (sub i ha)).2.1
      (by rw [eq]; exact mem_insert_self _ _)))
  refine (card_biUnion dis).trans (sum_congr rfl ?_)
  intro i _
  refine card_image_of_injOn ?_
  intro a ha b hb eq
  have out {e} (he : e ∈ D i) : f i ∉ e :=
    fun mem => disjoint_left.mp (row_membership.mp (sub i he)).2.2 mem
      (row_membership.mp (sub i he)).2.1
  have r := congrArg (fun s : Finset V => s.erase (f i)) eq
  simpa only [erase_insert (out ha),erase_insert (out hb)] using r

theorem restore_pair [Fintype V] (sub : ∀ i, D i ⊆ row Q T (f i))
    (into : ∀ i, Carries p (D i) (row R U (g i))) :
    restore f D ⊆ Q ∧ ∃ r, Carries r (restore f D) R := by
  obtain ⟨q,eq⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  let L := T.filter fun x => q x ∈ U
  let M := univ.filter fun y => y ∉ T ∧ p y ∉ U
  have sep : Disjoint L M :=
    disjoint_left.mpr (fun _ hx hy => (mem_filter.mp hy).2.1 (mem_filter.mp hx).1)
  have apt : ∀ x ∈ L, ∀ y ∈ M, q x ≠ p y :=
    fun _ hx _ hy e => (mem_filter.mp hy).2.2 (e ▸ (mem_filter.mp hx).2)
  obtain ⟨r,first,last⟩ := splice sep apt
  constructor
  · intro e he
    obtain ⟨i,_,m⟩ := mem_biUnion.mp he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp m
    exact (row_membership.mp (sub i ha)).1
  refine ⟨r,?_⟩
  intro e he
  obtain ⟨i,_,m⟩ := mem_biUnion.mp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp m
  obtain ⟨_,ft,sa⟩ := row_membership.mp (sub i ha)
  obtain ⟨good,gu,sb⟩ := row_membership.mp (into i a ha)
  have top : r (f i) = g i := (first _ (mem_filter.mpr ⟨ft,by rwa [eq]⟩)).trans (eq i)
  have agree : ∀ x ∈ a, r x = p x := by
    intro x hx
    refine last x (mem_filter.mpr ⟨mem_univ _,disjoint_left.mp sa hx,?_⟩)
    exact disjoint_left.mp sb (mem_map.mpr ⟨x,hx,rfl⟩)
  rw [map_insert,Equiv.coe_toEmbedding,top,mapped a agree]
  exact good

end
end Ulam.Many
