import Conjectures.EventualComplementBasic

/-!
Across a gap (x,y), move every shift s and old point c to the B-component
of the representation of s+c. The reflected equation is injective except
for pairs with both entries below the initial threshold. The new points
sent back across the gap can use only the resulting vacant places.
-/

namespace EventualComplement
open Finset
open scoped Classical
noncomputable section
variable {A B : Set ℕ} {m x y R : ℕ}

structure Gap (B : Set ℕ) (x y : ℕ) : Prop where
  left : x ∈ B
  right : y ∈ B
  lt : x < y
  empty : ∀ b ∈ B, b < y → b ≤ x

def Cross (d : Data A B m) (x y R : ℕ) (p : ℕ × ℕ) : Prop :=
  (m ≤ p.1 ∧ p.1 ≤ R) ∧ p.2 ∈ B ∧ y ≤ p.2 ∧ d.b (p.1+p.2) ≤ x

variable (d : Data A B m)

private theorem reflected {s c c' : ℕ} (hs : m ≤ s) (hc : c ∈ B) (hc' : c' ∈ B)
    (h : m ≤ c ∨ m ≤ d.a (s+c)) (e : d.b (s+c) = d.b (s+c')) : c = c' := by
  have h1 := d.sum (s+c) (by omega)
  have h2 := d.sum (s+c') (by omega)
  have ha := d.am (s+c) (by omega)
  have ha' := d.am (s+c') (by omega)
  exact (d.unique ha' hc ha hc' (by omega) (by omega)).2

theorem across (g : Gap B x y) (hr : x + R < y)
    (T : Finset (ℕ × ℕ)) (ht : ∀ p ∈ T, Cross d x y R p) :
    T.card ≤ count B (R+m) * (m*m) := by
  let D := Icc m R ×ˢ seg B x
  let P := fun p : ℕ × ℕ => m ≤ p.2 ∨ m ≤ d.a (p.1+p.2)
  let U := D.filter P
  let W := D.filter (fun p => ¬P p)
  have hu : ∀ p ∈ U ∪ T, p.1 ∈ Icc m R ∧ p.2 ∈ B ∧ P p ∧ d.b (p.1+p.2) ≤ x := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hd, hP⟩ := mem_filter.mp hp
      obtain ⟨hs, hc⟩ := mem_product.mp hd
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hs
      obtain ⟨hb, hx⟩ := mem_seg.mp hc
      have h := d.sum (p.1+p.2) (by omega)
      exact ⟨hs, hb, hP, g.empty _ (d.bm _ (by omega)) (by omega)⟩
    · obtain ⟨⟨hl, hh⟩, hb, hy, hx⟩ := ht p hp
      exact ⟨mem_Icc.mpr ⟨hl, hh⟩, hb, Or.inl (by omega), hx⟩
  have hi : (U ∪ T).card ≤ D.card := by
    apply card_le_card_of_injOn (fun p => (p.1, d.b (p.1+p.2)))
    · intro p hp
      obtain ⟨hs, _, _, hx⟩ := hu _ hp
      have hl := (mem_Icc.mp hs).1
      exact mem_product.mpr ⟨hs, mem_seg.mpr ⟨d.bm _ (by omega), hx⟩⟩
    rintro ⟨s,c⟩ hp ⟨t,b⟩ hq he
    obtain ⟨hs, hc, hP, _⟩ := hu _ hp
    obtain ⟨_, hb, _, _⟩ := hu _ hq
    change (s, d.b (s+c)) = (t, d.b (t+b)) at he
    obtain ⟨rfl, e⟩ := Prod.mk.inj he
    exact Prod.ext rfl (reflected d (mem_Icc.mp hs).1 hc hb hP e)
  have hd : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht'
    have hl := (mem_seg.mp (mem_product.mp (mem_filter.mp hp).1).2).2
    have hh := (ht _ ht').2.2.1
    omega
  rw [card_union_of_disjoint hd] at hi
  have hsum : U.card + W.card = D.card := card_filter_add_card_filter_not _
  have hw : W.card ≤ (seg B (R+m) ×ˢ (range m ×ˢ range m)).card := by
    apply card_le_card_of_injOn (fun p => (d.b (p.1+p.2), d.a (p.1+p.2), p.2))
    · intro p hp
      obtain ⟨hD, hP⟩ := mem_filter.mp hp
      obtain ⟨hl, hh⟩ := mem_Icc.mp (mem_product.mp hD).1
      change ¬(m ≤ p.2 ∨ m ≤ d.a (p.1+p.2)) at hP
      have he := d.sum (p.1+p.2) (by omega)
      change (d.b (p.1+p.2), d.a (p.1+p.2), p.2) ∈ _
      exact mem_product.mpr ⟨mem_seg.mpr ⟨d.bm _ (by omega), by dsimp; omega⟩,
        mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩⟩
    intro p hp q hq e
    have hl := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
    have hl' := (mem_Icc.mp (mem_product.mp (mem_filter.mp hq).1).1).1
    have h1 := d.sum (p.1+p.2) (by omega)
    have h2 := d.sum (q.1+q.2) (by omega)
    simp only [Prod.mk.injEq] at e
    apply Prod.ext <;> omega
  simp only [card_product, card_range] at hw
  exact le_trans (show T.card ≤ W.card by omega) hw

end
end EventualComplement
