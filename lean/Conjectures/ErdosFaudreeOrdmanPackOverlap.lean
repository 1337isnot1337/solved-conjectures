import Conjectures.ErdosFaudreeOrdmanPackGram
import Conjectures.ErdosFaudreeOrdmanPackPrice

/-! Check the packing inequalities on mask sizes and overlap.
The squared test uses a truncated natural subtraction. -/

namespace ErdosFaudreeOrdmanRectangle.Packing
open Finset Lift
noncomputable section

def PairOK (q t a b d : ℕ) : Prop :=
  let g := innerCode q a b d
  g + 2000000000 * capCode q a ≤ 1000000000000 ∧
    (t * 1000000000 - g) ^ 2 ≤
      (priceCode q a b * 1000000000) * (priceCode q b a * 1000000000)

instance (q t a b d : ℕ) : Decidable (PairOK q t a b d) := by
  unfold PairOK
  infer_instance

def Valid (q t : ℕ) : Prop :=
  (∀ a ∈ range (q+1), innerCode q a a a + 1000000000 * capCode q a ≤ 1000000000000) ∧
    ∀ a ∈ range (q+1), ∀ b ∈ range (q+1), ∀ d ∈ range (q+1),
      1 ≤ d → d ≤ a → d ≤ b → a + b ≤ q + d → (d ≠ a ∨ d ≠ b) → PairOK q t a b d

instance (q t : ℕ) : Decidable (Valid q t) := by
  unfold Valid
  infer_instance

theorem pair_real {q t a b d : ℕ} (h : PairOK q t a b d) :
    (innerCode q a b d : ℝ)/1000000000000 + 2*((capCode q a : ℝ)/1000) ≤ 1 ∧
    (t:ℝ)/1000 ≤ (innerCode q a b d : ℝ)/1000000000000 +
    Real.sqrt (((priceCode q a b : ℝ)/1000) * ((priceCode q b a : ℝ)/1000)) := by
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · have h' : (innerCode q a b d : ℝ) + 2000000000 * capCode q a ≤ 1000000000000 := by
      exact_mod_cast h₁
    linarith
  by_cases pos : innerCode q a b d ≤ t * 1000000000
  · have hs : ((t:ℝ) * 1000000000 - innerCode q a b d) ^ 2 ≤
        ((priceCode q a b : ℝ) * 1000000000) * (priceCode q b a * 1000000000) := by
      have he : (↑(t * 1000000000 - innerCode q a b d) : ℝ) ^ 2 ≤
          ((priceCode q a b : ℝ) * 1000000000) * (priceCode q b a * 1000000000) :=
        by exact_mod_cast h₂
      rw [Nat.cast_sub pos, Nat.cast_mul] at he
      norm_num at he
      exact he
    rw [← sub_le_iff_le_add']
    apply Real.le_sqrt_of_sq_le
    linarith
  have h' : (t:ℝ) * 1000000000 < innerCode q a b d := by exact_mod_cast lt_of_not_ge pos
  linarith [Real.sqrt_nonneg (((priceCode q a b : ℝ)/1000) * ((priceCode q b a : ℝ)/1000))]

variable {q t : ℕ}

theorem valid_pair (h : Valid q t) (i j : Finset (Fin q)) (ne : i ≠ j)
    (hm : meet (masks q) i j) : PairOK q t i.card j.card (i ∩ j).card := by
  have size (s : Finset (Fin q)) : s.card ≤ q :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have mem (s : Finset (Fin q)) := mem_range.mpr (Nat.lt_succ_of_le (size s))
  apply h.2 _ (mem i) _ (mem j) _ (mem (i ∩ j))
  · obtain ⟨x,hx,hy⟩ := hm
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩⟩
  · exact card_le_card inter_subset_left
  · exact card_le_card inter_subset_right
  · rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (size _) _
  · by_contra! he
    exact ne ((eq_of_subset_of_card_le inter_subset_left he.1.ge).symm.trans
      (eq_of_subset_of_card_le inter_subset_right he.2.ge))

theorem data (hq : q = 7 ∨ q = 8) (h : Valid q t) :
    Data (masks q) coord (fun i j => (priceCode q i.card j.card : ℝ)/1000)
      (fun i => (capCode q i.card : ℝ)/1000) ((t:ℝ)/1000) := by
  refine ⟨coord_nn,coord_clique,fun _ _ => by positivity,price_cap hq,?_,?_,?_⟩
  · intro i
    rw [coord_gram, inter_self]
    have hc : i.card ≤ q := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hd : (innerCode q i.card i.card i.card : ℝ) + 1000000000 * capCode q i.card ≤
        1000000000000 := by
      exact_mod_cast h.1 i.card (mem_range.mpr (Nat.lt_succ_of_le hc))
    linarith
  · intro i j ne hm
    rw [coord_gram]
    exact (pair_real (valid_pair h i j ne hm)).1
  · intro i j ne hm
    rw [coord_gram]
    exact (pair_real (valid_pair h i j ne hm)).2

end
end ErdosFaudreeOrdmanRectangle.Packing
