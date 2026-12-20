import Conjectures.UlamManyLabels

/-! The aligned completions in distinct rows specify distinct triples. The two permutations for endpoints and completions combine on the used vertices. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}
open Duo
variable {V : Type} [DecidableEq V] [Fintype V] {Q R : System V} {T e : Finset V}
  {q : ℕ} {f g : Fin q × Fin 2 ↪ V} {D : Fin q → Finset V} {i : Fin q} {v : V}


def attached (f : Fin q × Fin 2 ↪ V) (D : Fin q → Finset V) :=
  univ.biUnion fun i => (D i).image (fun y => insert y (base f i))

theorem attach_count (sub : ∀ i, D i ⊆ leaves Q f i) :
    (attached f D).card = ∑ i, (D i).card := by
  let L := fun i => (D i).image (fun y => insert y (base f i))
  have uniq (i j) (x y) (hx : x ∈ D i) (hy : y ∈ D j)
      (eq : insert x (base f i) = insert y (base f j)) : x = y ∧ i = j := by
    have e : x = y :=
      (mem_insert.mp (show x ∈ insert y (base f j) from eq ▸ mem_insert_self _ _)).resolve_right
        (fun a => (leaf_iff.mp (sub i hx)).1 (base_in f j a))
    subst y
    have out : x ∉ univ.map f := (leaf_iff.mp (sub j hy)).1
    refine ⟨rfl,base_injective f ?_⟩
    have er := congrArg (fun s : Finset V => s.erase x) eq
    have nx (u : Fin q) : x ∉ base f u := fun h => out (base_in f u h)
    simpa only [erase_insert (nx i),erase_insert (nx j)] using er
  have dis : (↑(univ : Finset (Fin q)) : Set _).PairwiseDisjoint L := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,h⟩ := mem_image.mp he'
    exact ne (uniq i j x y hx hy h.symm).2
  refine (card_biUnion dis).trans (sum_congr rfl ?_)
  intro i _
  exact card_image_of_injOn fun x hx y hy eq => (uniq i i x y hx hy eq).1

theorem attach_into (sub : ∀ i, D i ⊆ leaves Q f i)
    {p : Equiv.Perm V} (into : ∀ i, ∀ y ∈ D i, p y ∈ leaves R g i) :
    ∃ r, Carries r (attached f D) R := by
  let T := univ.biUnion D
  obtain ⟨a,eq⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  have sep : Disjoint (univ.map f) T := by
    apply disjoint_left.mpr
    intro x hx xt
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp xt
    exact (leaf_iff.mp (sub i hi)).1 hx
  have apt : ∀ x ∈ univ.map f, ∀ y ∈ T, a x ≠ p y := by
    intro x hx y hy e
    obtain ⟨l,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,yj⟩ := mem_biUnion.mp hy
    exact (leaf_iff.mp (into j y yj)).1 (mem_map.mpr ⟨l,mem_univ _,(eq l).symm.trans e⟩)
  obtain ⟨r,top,last⟩ := splice sep apt
  refine ⟨r,?_⟩
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  have first : (base f i).map r.toEmbedding = base g i := by
    rw [base,base,map_eq_image,image_image]
    refine image_congr ?_
    exact fun j _ => (top _ (mem_map_of_mem _ (mem_univ (i,j)))).trans (eq _)
  rw [map_insert,Equiv.coe_toEmbedding,first,last y (mem_biUnion.mpr ⟨i,mem_univ _,hy⟩)]
  exact (leaf_iff.mp (into i y hy)).2

end
end Ulam.Many
