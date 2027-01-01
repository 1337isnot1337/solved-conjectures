import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The cost of holes and monochromatic edges on an induced subgraph

Partial colourings have a value on the ambient vertex type, with `none`
for a hole. Only the values on the specified set count. Each conflict
is charged in both orientations, so we double the charge for a hole too.
-/

namespace SparseColour
open Finset
open scoped Classical
noncomputable section

universe u
variable {V : Type u} (G : SimpleGraph V) {k : ℕ}

def arcs (A B : Finset V) := (A ×ˢ B).filter (fun e => G.Adj e.1 e.2)

def neighbours (A : Finset V) (x : V) := A.filter (G.Adj x)

def boundary (A B : Finset V) := B.filter (fun y => ∃ x ∈ A, G.Adj x y)

def holes (f : V → Option (Fin k)) (A : Finset V) := A.filter (fun x => f x = none)

def conflicts (f : V → Option (Fin k)) (A : Finset V) :=
  (arcs G A A).filter (fun e => f e.1 ≠ none ∧ f e.1 = f e.2)

def charge (t : ℕ) (A : Finset V) (f : V → Option (Fin k)) :=
  2*t*(holes f A).card + (conflicts G f A).card

theorem mem_arcs {x y : V} {A B : Finset V} :
    (x,y) ∈ arcs G A B ↔ x ∈ A ∧ y ∈ B ∧ G.Adj x y := by
  simp [arcs, and_assoc]

theorem arcs_swap (A B : Finset V) : (arcs G A B).card = (arcs G B A).card := by
  have e : (arcs G A B).image Prod.swap = arcs G B A := by
    ext ⟨x,y⟩
    simp [arcs, G.adj_comm, and_comm, and_left_comm, and_assoc]
  rw [← e, card_image_of_injective _ (show Function.Injective (@Prod.swap V V) from (Equiv.prodComm V V).injective)]

theorem arcs_sum (A B : Finset V) :
    (arcs G A B).card = ∑ x ∈ A, (neighbours G B x).card := by
  simp only [arcs, neighbours, card_filter, sum_product]

variable [Fintype V] [DecidableEq V]

def cost (k t : ℕ) (A : Finset V) :=
  (univ : Finset (V → Option (Fin k))).inf' univ_nonempty (charge G t A)

theorem cost_le (t : ℕ) (A : Finset V) (f : V → Option (Fin k)) :
    cost G k t A ≤ charge G t A f :=
  inf'_le _ (mem_univ f)

theorem attain (k t : ℕ) (A : Finset V) :
    ∃ f : V → Option (Fin k), charge G t A f = cost G k t A := by
  obtain ⟨f, _, e⟩ := exists_mem_eq_inf' (s := (univ : Finset (V → Option (Fin k))))
    univ_nonempty (charge G t A)
  exact ⟨f, e.symm⟩

theorem cost_le_arcs (hk : 0 < k) (t : ℕ) (A : Finset V) :
    cost G k t A ≤ (arcs G A A).card := by
  let f : V → Option (Fin k) := fun _ => some ⟨0,hk⟩
  apply (cost_le G t A f).trans
  simp [charge, holes, conflicts, f]

theorem erase_bound (A D : Finset V) (k t : ℕ) :
    cost G k t A ≤ cost G k t (A \ D) + 2*t*D.card := by
  obtain ⟨f,hf⟩ := attain G k t (A \ D)
  let h (x : V) := if x ∈ D then none else f x
  have ex : holes h A ⊆ holes f (A \ D) ∪ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    by_cases hd : x ∈ D
    · exact mem_union_right _ hd
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,hd⟩, by simpa [h,hd] using b⟩)
  have sub : conflicts G h A ⊆ conflicts G f (A \ D) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨m,hx,e⟩ := mem_filter.mp hp
    obtain ⟨a,b,adj⟩ := (mem_arcs G).mp m
    have xd : x ∉ D := fun u => hx (ite_eq_left u)
    have yd : y ∉ D := fun u => hx (e.trans (ite_eq_left u))
    refine mem_filter.mpr ⟨(mem_arcs G).mpr ⟨mem_sdiff.mpr ⟨a,xd⟩,mem_sdiff.mpr ⟨b,yd⟩,adj⟩,?_⟩
    simpa [h,xd,yd] using And.intro hx e
  have u := Nat.mul_le_mul_left (2*t) ((card_le_card ex).trans (card_union_le _ _))
  rw [Nat.mul_add] at u
  apply (cost_le G t A h).trans
  rw [← hf]
  unfold charge
  have := card_le_card sub
  omega

/-- Combine optimal partial colourings on two disjoint sides. One may
omit a specified part of the second side before paying for crossing edges. -/
theorem paste {A B : Finset V} (dis : Disjoint A B) (D : Finset V) (k t : ℕ) :
    cost G k t (A ∪ B) ≤ cost G k t A + cost G k t B +
      2*t*D.card + 2*(arcs G A (B \ D)).card := by
  obtain ⟨f,hf⟩ := attain G k t A
  obtain ⟨h,hh⟩ := attain G k t B
  let u (x : V) := if x ∈ A then f x else if x ∈ D then none else h x
  have ea {x} (xA : x ∈ A) : u x = f x := by simp [u,xA]
  have eb {x} (xB : x ∈ B) : u x = if x ∈ D then none else h x := by
    simp [u,disjoint_left.mp dis.symm xB]
  have eb' {x} (xB : x ∈ B) (hu : u x ≠ none) : x ∉ D ∧ u x = h x := by
    have n : x ∉ D := fun m => hu ((eb xB).trans (ite_eq_left m))
    exact ⟨n,by simp [eb xB,n]⟩
  have holes_sub : holes u (A ∪ B) ⊆ holes f A ∪ holes h B ∪ D := by
    intro x hx
    obtain ⟨m,n⟩ := mem_filter.mp hx
    rcases mem_union.mp m with a|b
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨a,(ea a).symm.trans n⟩))
    by_cases d : x ∈ D
    · exact mem_union_right _ d
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨b,by simpa [eb b,d] using n⟩))
  have bad_sub : conflicts G u (A ∪ B) ⊆
      conflicts G f A ∪ conflicts G h B ∪ arcs G A (B \ D) ∪ arcs G (B \ D) A := by
    rintro ⟨x,y⟩ hx
    obtain ⟨m,n,e⟩ := mem_filter.mp hx
    obtain ⟨ax,ay,adj⟩ := (mem_arcs G).mp m
    change u x ≠ none at n
    change u x = u y at e
    have ny : u y ≠ none := e ▸ n
    rcases mem_union.mp ax with a|a <;> rcases mem_union.mp ay with b|b
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨(mem_arcs G).mpr ⟨a,b,adj⟩,?_⟩)))
      simpa only [ea a, ea b] using And.intro n e
    · exact mem_union_left _ (mem_union_right _
        ((mem_arcs G).mpr ⟨a,mem_sdiff.mpr ⟨b,(eb' b ny).1⟩,adj⟩))
    · exact mem_union_right _
        ((mem_arcs G).mpr ⟨mem_sdiff.mpr ⟨a,(eb' a n).1⟩,b,adj⟩)
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨(mem_arcs G).mpr ⟨a,b,adj⟩,?_⟩)))
      simpa only [(eb' a n).2,(eb' b ny).2] using And.intro n e
  have union3 {W : Type u} [DecidableEq W] (X Y Z : Finset W) :
      (X ∪ Y ∪ Z).card ≤ X.card + Y.card + Z.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hd := Nat.mul_le_mul_left (2*t) ((card_le_card holes_sub).trans (union3 _ _ _))
  simp only [Nat.mul_add] at hd
  have he := (card_le_card bad_sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (union3 _ _ _) _))
  rw [arcs_swap G (B \ D) A] at he
  apply (cost_le G t (A ∪ B) u).trans
  rw [← hf, ← hh]
  unfold charge
  omega

theorem via_edges {A B : Finset V} (dis : Disjoint A B) (k t : ℕ) :
    cost G k t (A ∪ B) ≤ cost G k t A + cost G k t B + 2*(arcs G A B).card := by
  simpa using paste G dis ∅ k t

theorem via_boundary {A B : Finset V} (dis : Disjoint A B) (k t : ℕ) :
    cost G k t (A ∪ B) ≤ cost G k t A + cost G k t B + 2*t*(boundary G A B).card := by
  have empty : arcs G A (B \ boundary G A B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ m
    obtain ⟨a,b,adj⟩ := (mem_arcs G).mp m
    obtain ⟨yB,n⟩ := mem_sdiff.mp b
    exact n (mem_filter.mpr ⟨yB,x,a,adj⟩)
  simpa [empty] using paste G dis (boundary G A B) k t

end
end SparseColour
