import Conjectures.EightCyclePathBound
import Conjectures.EightCycleMinimum

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

def repeats (G : SimpleGraph X) (A B : Finset X) (x y : X) :=
  ((nbr G A y).erase x).filter fun v => ∃ z ∈ nbr G B x, z ≠ y ∧ G.Adj z v

def singles (G : SimpleGraph X) (A B : Finset X) (x y : X) :=
  (nbr G A y).erase x \ repeats G A B x y

theorem single (h : v ∈ singles G A B x y) :
    v ∈ A ∧ v ≠ x ∧ G.Adj y v ∧ ∀ z ∈ nbr G B x, G.Adj z v → z = y := by
  obtain ⟨h',ne⟩ := mem_sdiff.mp h
  obtain ⟨off,edge⟩ := mem_erase.mp h'
  obtain ⟨ha,adj⟩ := mem_nbr.mp edge
  refine ⟨ha,off,adj,?_⟩
  intro z hz hv
  by_contra neq
  exact ne (mem_filter.mpr ⟨h',z,hz,neq,hv⟩)

theorem unique_middle (hy : y ∈ nbr G B x)
    (h : v ∈ singles G A B x y) (g : v ∈ singles G A B x z) : y = z :=
  (single g).2.2.2 y hy (single h).2.2.1

theorem many (s : Sides G A B δ) (hd : 4 ≤ δ) (hx : x ∈ A)
    (hy : y ∈ nbr G B x) (few : ((repeats G A B x y).card:ℝ) < δ/4) :
    δ/2 ≤ (singles G A B x y).card := by
  obtain ⟨hb,e⟩ := mem_nbr.mp hy
  have hm : x ∈ nbr G A y := mem_nbr.mpr ⟨hx,e.symm⟩
  have hi : δ ≤ (nbr G A y).card := s.right _ hb
  have sub : repeats G A B x y ⊆ (nbr G A y).erase x := filter_subset _ _
  have eq : ((singles G A B x y).card:ℝ) + (repeats G A B x y).card =
      ((nbr G A y).erase x).card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  linarith only [hd,hi,few,eq,size_erase hm]

def ends (G : SimpleGraph X) (A B : Finset X) (x : X) :=
  (nbr G B x).offDiag.biUnion fun p => singles G A B x p.1 ×ˢ singles G A B x p.2

def through (G : SimpleGraph X) (A B : Finset X) (p : X × X) :=
  A.filter fun x => p ∈ ends G A B x

theorem endpoints {p : X × X} (h : p ∈ ends G A B x) : p ∈ A ×ˢ A := by
  obtain ⟨q,_,hq⟩ := mem_biUnion.mp h
  obtain ⟨hi,hj⟩ := mem_product.mp hq
  exact mem_product.mpr ⟨(single hi).1,(single hj).1⟩

end Path
end
end EightCycle
