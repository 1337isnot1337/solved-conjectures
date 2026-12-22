import Conjectures.CoverProductAvoid
import Conjectures.CoverProductSplit

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
structure Apart (V : Finset α) (E : Finset (Finset α)) (a b : α) : Prop where
  left : a ∈ V
  right : b ∈ V
  neq : a ≠ b
  separate : ¬ Adj E a b

def rest (V : Finset α) (a b : α) := V \ {a,b}

def Universal (V : Finset α) (E : Finset (Finset α)) (x : α) :=
  x ∈ V ∧ ∀ y ∈ V, Adj E x y

def Loose (V : Finset α) (E : Finset (Finset α)) (q : ℕ) (x : α) :=
  x ∈ V ∧ Covers (V.erase x) E (q+1)

omit [DecidableEq α] in
theorem Apart.symm (s : Apart V E a b) : Apart V E b a :=
  ⟨s.right,s.left,s.neq.symm,fun h => s.separate h.symm⟩

@[simp] theorem rest_mem : x ∈ rest V a b ↔ x ∈ V ∧ x ≠ a ∧ x ≠ b := by
  simp [rest]

theorem Apart.count (s : Apart V E a b) : (rest V a b).card+2 = V.card := by
  have h := card_sdiff_add_card_eq_card (insert_subset s.left (singleton_subset_iff.mpr s.right))
  simpa [rest,s.neq] using h

omit [DecidableEq α] in
theorem Apart.at_most (s : Apart V E a b) (he : e ∈ E) :
    a ∉ e ∨ b ∉ e := by
  by_cases h : a ∈ e
  · exact Or.inr fun h' => s.separate ⟨e,he,h,h'⟩
  exact Or.inl h

theorem Bad.has_loose (g : Bad V E r q d 1) (hx : x ∈ V) :
    ∃ y, Loose V E q y ∧ y ≠ x := by
  obtain ⟨e,he,hy⟩ := g.sys.through hx
  obtain ⟨A,ha,hp,hs⟩ := g.grow (g.sys.one he) (g.sys.inside he) g.pos
  obtain ⟨B,hb,ht,hA,hc⟩ := g.choose hp ha
  have hn := g.order
  have hh := card_sdiff_add_card_eq_card hb
  obtain ⟨y,heq⟩ := card_eq_one.mp (show (V \ B).card = 1 by omega)
  have h : y ∈ V \ B := heq.symm ▸ mem_singleton_self y
  have h' := hA (hs hy)
  have hu : V.erase y ⊆ B := by
    intro z hz
    by_contra hn
    have h : z ∈ V \ B := mem_sdiff.mpr ⟨(mem_erase.mp hz).2,hn⟩
    rw [heq] at h
    exact (mem_erase.mp hz).1 (mem_singleton.mp h)
  exact ⟨y,⟨(mem_sdiff.mp h).1,ht.weaken hu le_rfl⟩,by grind⟩

end
end CoverProduct
