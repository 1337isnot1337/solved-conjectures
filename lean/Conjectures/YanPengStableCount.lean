import Conjectures.YanPengStableBinomial
import Conjectures.YanPengStableDefs

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

def SmallOutside (U W : Finset V) (b : ℝ) := ((U \ W).card:ℝ) ≤ b*U.card

theorem few_low (hr : 3 ≤ r) (hA : 0 ≤ A) (hτ : 0 < τ)
    (hb : 0 < b) (hb' : b ≤ 1/8) (budget : r*A-τ/2 < r*A*(1-2*b)^(r-1))
    (size : 1 ≤ b*U.card) (onU : On G U)
    (dense : (A-b*τ/2)*(U.card:ℝ)^r ≤ (G.card:ℝ))
    (bound : ∀ W ⊆ U, W.Nonempty → ((restrict G W).card:ℝ) ≤ A*(W.card:ℝ)^r) :
    SmallOutside U (highSet r U G (r*A-τ)) b := by
  let L := U \ highSet r U G (r*A-τ)
  by_contra h
  have many : b*U.card < (L.card:ℝ) := lt_of_not_ge h
  obtain ⟨Z,hZ,sz⟩ := exists_subset_card_eq (Nat.ceil_le.mpr many.le)
  have pos : 0 < (U.card:ℝ) := by
    by_contra! n
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le n]
  have kl : b*U.card ≤ (Z.card:ℝ) := by rw [sz]; exact Nat.le_ceil _
  have ku : (Z.card:ℝ) ≤ 2*b*U.card := by
    rw [sz]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ b*U.card by positivity)]
  have less : Z.card < U.card := by
    have le : (Z.card:ℝ) < U.card := by
      linarith [mul_le_mul_of_nonneg_right hb' pos.le]
    exact_mod_cast le
  have s : Z ⊆ U := hZ.trans sdiff_subset
  have upper := bound (U \ Z) sdiff_subset (sdiff_nonempty_of_card_lt_card less)
  rw [card_sdiff_of_subset s,Nat.cast_sub less.le] at upper
  have bad := deficit_contradiction r hA hτ pos hb hb' budget kl ku (by omega)
  exact (not_le.mpr bad) (dense.trans ((low_degree_sum onU hZ).trans (add_le_add upper le_rfl)))

theorem SmallOutside.half (h : SmallOutside U W b) (hb : b ≤ 1/2) :
    U.card ≤ 2*W.card := by
  have sub : U ⊆ (U \ W) ∪ W := by
    intro x hx
    by_cases p : x ∈ W
    · exact mem_union_right _ p
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,p⟩)
  have h1 := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at h1
  have h2 : (U.card:ℝ) ≤ 2*W.card := by
    unfold SmallOutside at h
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg U.card)]
  exact_mod_cast h2

theorem SmallOutside.mono (h : SmallOutside U W b) (s : W ⊆ Z) :
    SmallOutside U Z b :=
  le_trans (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl s))) h

theorem SmallOutside.weaken (h : SmallOutside U W b) (l : b ≤ τ) :
    SmallOutside U W τ :=
  le_trans h (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg _))

end
end YanPengSparsePerfection.Turan
