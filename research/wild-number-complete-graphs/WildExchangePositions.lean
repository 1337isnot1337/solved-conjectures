import WildExchangeBudget
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic

/-! Counting oriented exchanges across a cut of the eleven triples. -/

namespace WildExchange
open Finset

abbrev Block := Fin 11
abbrev Port := Block × Fin 3
abbrev Move := Port × Port

/-- The endpoints are recorded in order, with the first in X. -/
def cross (X : Finset Block) : Finset Move :=
  (X ×ˢ (univ : Finset (Fin 3))) ×ˢ ((univ \ X) ×ˢ univ)

def same (v : Port) : Finset Port := {v.1} ×ˢ univ

theorem mem_same (v w : Port) : w ∈ same v ↔ w.1 = v.1 := by
  simp only [same, mem_product, mem_singleton, mem_univ, and_true]

theorem card_same (v : Port) : (same v).card = 3 := by
  simp [same]

/-- Exclude the other exchanges that use a point of s or its pair of blocks. -/
def nearby (X : Finset Block) (s : Move) : Finset Move :=
  ({s.1} ×ˢ (((univ \ X) ×ˢ univ).erase s.2)) ∪
  (((X ×ˢ univ).erase s.1) ×ˢ {s.2}) ∪
  ((same s.1).erase s.1 ×ˢ (same s.2).erase s.2)

theorem nearby_card {X : Finset Block} {s : Move} (hs : s ∈ cross X) :
    (nearby X s).card ≤ 35 := by
  obtain ⟨hl, hr⟩ := mem_product.mp hs
  have ha : s.1 ∈ same s.1 := (mem_same _ _).mpr rfl
  have hb : s.2 ∈ same s.2 := (mem_same _ _).mpr rfl
  have hp := card_pos.mpr ⟨s.1, hl⟩
  have hq := card_pos.mpr ⟨s.2, hr⟩
  unfold nearby
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  rw [card_product, card_product, card_product, card_erase_of_mem hl, card_erase_of_mem hr,
    card_erase_of_mem ha, card_erase_of_mem hb, card_same, card_same]
  simp only [card_singleton, card_product, card_sdiff_of_subset (subset_univ X), card_univ,
    Fintype.card_fin, one_mul, mul_one] at hp hq ⊢
  omega

def Separate (s t : Move) : Prop :=
  t.1 ≠ s.1 ∧ t.2 ≠ s.2 ∧ t.1 ≠ s.2 ∧ t.2 ≠ s.1 ∧
    (t.1.1 ≠ s.1.1 ∨ t.2.1 ≠ s.2.1)

theorem separate_of_not_near {X : Finset Block} {s t : Move}
    (hs : s ∈ cross X) (ht : t ∈ cross X) (hne : t ≠ s) (h : t ∉ nearby X s) :
    Separate s t := by
  have hl := (mem_product.mp (mem_product.mp hs).1).1
  have hr := (mem_product.mp (mem_product.mp hs).2).1
  obtain ⟨ha, hb⟩ := mem_product.mp ht
  have ha' := (mem_product.mp ha).1
  have hb' := (mem_sdiff.mp (mem_product.mp hb).1).2
  have h1 : t.1 ≠ s.1 := by
    intro e
    have e' : t.2 ≠ s.2 := fun f => hne (Prod.ext e f)
    exact h (mem_union_left _ (mem_union_left _ (mem_product.mpr
      ⟨mem_singleton.mpr e, mem_erase.mpr ⟨e', hb⟩⟩)))
  have h2 : t.2 ≠ s.2 := by
    intro e
    exact h (mem_union_left _ (mem_union_right _ (mem_product.mpr
      ⟨mem_erase.mpr ⟨h1, ha⟩, mem_singleton.mpr e⟩)))
  refine ⟨h1, h2, fun e => (mem_sdiff.mp hr).2 (e ▸ ha'), fun e => hb' (e.symm ▸ hl), ?_⟩
  by_cases e : t.1.1 = s.1.1
  · right
    intro f
    exact h (mem_union_right _ (mem_product.mpr
      ⟨mem_erase.mpr ⟨h1, (mem_same _ _).mpr e⟩, mem_erase.mpr ⟨h2, (mem_same _ _).mpr f⟩⟩))
  · exact Or.inl e

/-- All moves touching either block of s, including s. -/
def adjacent (X : Finset Block) (s : Move) : Finset Move :=
  (same s.1 ×ˢ ((univ \ X) ×ˢ univ)) ∪
  (((X.erase s.1.1) ×ˢ univ) ×ˢ same s.2)

theorem adjacent_card {X : Finset Block} {s : Move} (hs : s ∈ cross X) :
    (adjacent X s).card ≤ 90 := by
  have hm := (mem_product.mp (mem_product.mp hs).1).1
  have hn := card_pos.mpr ⟨s.1.1, hm⟩
  have hb : X.card ≤ 11 := by simpa using card_le_univ X
  unfold adjacent
  refine (card_union_le _ _).trans ?_
  simp only [card_product, card_same, card_sdiff_of_subset (subset_univ X),
    card_erase_of_mem hm, card_univ, Fintype.card_fin]
  omega

theorem disjoint_blocks {X : Finset Block} {s t : Move}
    (hs : s ∈ cross X) (ht : t ∈ cross X) (h : t ∉ adjacent X s) :
    Disjoint ({s.1.1, s.2.1} : Finset Block) {t.1.1, t.2.1} := by
  obtain ⟨hs₁, hs₂⟩ := mem_product.mp hs
  obtain ⟨ht₁, ht₂⟩ := mem_product.mp ht
  have sa := (mem_product.mp hs₁).1
  have sb := (mem_sdiff.mp (mem_product.mp hs₂).1).2
  have ta := (mem_product.mp ht₁).1
  have tb := (mem_sdiff.mp (mem_product.mp ht₂).1).2
  have e : t.1.1 ≠ s.1.1 :=
    fun he => h (mem_union_left _ (mem_product.mpr ⟨(mem_same _ _).mpr he, ht₂⟩))
  have f : t.2.1 ≠ s.2.1 :=
    fun hf => h (mem_union_right _ (mem_product.mpr
      ⟨mem_product.mpr ⟨mem_erase.mpr ⟨e, ta⟩, mem_univ _⟩, (mem_same _ _).mpr hf⟩))
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with hi | hi
  · exact e hi.symm
  · exact tb (hi ▸ sa)
  · exact sb (hi.symm ▸ ta)
  · exact f hi.symm

end WildExchange
