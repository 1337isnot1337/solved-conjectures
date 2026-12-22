import Conjectures.ErdosFaudreeOrdmanStarCheck

/-! A certificate for each feasible size and overlap pattern suffices
for the star bound on all masks. -/

namespace ErdosFaudreeOrdmanRectangle.Star
open Finset Lift
noncomputable section

structure Certificates (B : Box) (g : ℕ → ℕ → ℕ → ℕ) : Prop where
  unary_ok : ∀ a, 1 ≤ a → a ≤ B.q → ∃ s, unary B ⟨a,0,0⟩ s = true
  pair_ok : ∀ a b d, 1 ≤ a → a ≤ b → b ≤ B.q → 1 ≤ d → d ≤ a → a+b ≤ B.q+d →
    (a ≠ b ∨ d ≠ a) →
    (∃ s, group B ⟨a,b,d⟩ (g a b d) false s = true) ∧
    (¬ (a = 1 ∧ b = B.q) → ∃ s, group B ⟨a,b,d⟩ (g a b d) true s = true)

variable {B : Box} {Y : Mask B.q → Mask B.q → ℝ} {x : Mask B.q → ℝ}
    {D : Type} [Fintype D] {v : Mask B.q → D → ℝ} {g : ℕ → ℕ → ℕ → ℕ}

theorem certified (h : Dual (masks B.q) Y) (s : Stationary Y x) (a : Inputs B Y)
    (hu : 0 < x univ) (ha : ∀ i : Fin B.q, 0 < x {i})
    (vdata : Allocation.Coordinates (masks B.q) v)
    (gram : ∀ i j, meet (masks B.q) i j → i ≠ j → i.card ≤ j.card →
      (g i.card j.card (i ∩ j).card:ℝ) ≤ 10^8 * Packing.gram v i j)
    (cert : Certificates B g) (hd : 0 < B.den) (ht : 0 < B.theta) (hf : 500 ≤ B.floor) :
    bilinear x Y x ≤ B.target := by
  have size (i : Mask B.q) : i.card ≤ B.q := by simpa using card_le_univ i
  have hr (i : Mask B.q) (hi : i ≠ ∅) : 0 ≤ residual B Y i := by
    obtain ⟨sol,key⟩ := cert.unary_ok i.card (card_pos.mpr (nonempty_iff_ne_empty.mpr hi)) (size i)
    exact nonnegative h a hd i (s:=sol) key
  apply transfer h s hu ha vdata ht hr
  intro i j le hp
  have hm := h.present i j hp.ne'
  have ne : i ≠ j := by rintro rfl; exact hp.not_ge (h.diagonal _)
  have d : 1 ≤ (i ∩ j).card := by
    obtain ⟨c,hi,hj⟩ := hm
    exact card_pos.mpr ⟨c,mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩⟩
  have di : (i ∩ j).card ≤ i.card := card_le_card inter_subset_left
  have union : i.card+j.card ≤ B.q+(i ∩ j).card := by
    have e := card_inter_add_card_union i j
    have e' := size (i ∪ j)
    omega
  have distinct : i.card ≠ j.card ∨ (i ∩ j).card ≠ i.card := by
    by_contra! eq
    have e1 : i ∩ j = i := eq_of_subset_of_card_le inter_subset_left eq.2.ge
    have e2 : i ∩ j = j := eq_of_subset_of_card_le inter_subset_right (eq.2.trans eq.1).ge
    exact ne (e1.symm.trans e2)
  obtain ⟨⟨upper,key⟩,lower⟩ := cert.pair_ok _ _ _ (d.trans di) le (size j) d di union distinct
  have hi := hr i (nonempty_iff_ne_empty.mp (card_pos.mp (d.trans di)))
  have hj := hr j (nonempty_iff_ne_empty.mp (card_pos.mp ((d.trans di).trans le)))
  apply payment _ _ _ _ _ _ hp (Nat.cast_nonneg _) (gram i j hm ne le) hi hj
  · simpa using paid h a hd i j hi hj hp (g:=g i.card j.card (i ∩ j).card)
      (low:=false) (s:=upper) key
  intro lo
  have skip : ¬(i.card = 1 ∧ j.card = B.q) :=
    fun e => lo.not_ge (arm_skip h a hf i j e.1 e.2)
  obtain ⟨sol,key'⟩ := lower skip
  simpa using paid h a hd i j hi hj hp (g:=g i.card j.card (i ∩ j).card)
    (low:=true) (s:=sol) key'

end
end ErdosFaudreeOrdmanRectangle.Star
