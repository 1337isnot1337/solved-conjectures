import Conjectures.MooreRouteSum

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem miss_cap (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (x y : V) :
    (misses G t x y).card ≤ w G x y := card_le_card sdiff_subset

theorem Thin.missed_many (h : Thin G) (t : ℕ) (large : 2*t < w G x y) :
    (misses G t x y).card^2 ≤ 2*costs G t x y := calc
  _ ≤ (misses G t x y).card * w G x y := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (miss_cap _ _ _ _)
  _ = ∑ _p ∈ misses G t x y, w G x y := by simp [smul_eq_mul]
  _ ≤ ∑ p ∈ misses G t x y, 2*(light G t x y p).card :=
    sum_le_sum (fun _ hp => h.cycle_low t large hp)
  _ ≤ _ := by
    rw [← mul_sum]
    apply Nat.mul_le_mul_left
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)

theorem Thin.missed (h : Thin G) (diam : G.ediam ≤ ↑(3:ℕ))
    (t : ℕ) (many : 2 ≤ w G x y) :
    (misses G t x y).card^2 ≤ 4*t*defect G x y + 2*costs G t x y := by
  by_cases large : 2*t < w G x y
  · exact (h.missed_many t large).trans (Nat.le_add_left _ _)
  have eq := defect_eq diam x y
  have size := miss_cap G t x y
  rw [sq]
  apply le_trans _ (Nat.le_add_right _ _)
  rw [show 4*t*defect G x y = (2*t)*(2*defect G x y) by ring]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem decomposition (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (x y : V) :
    (misses G t x y).card + (hit G t x y).card = w G x y :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

end
end MooreGap.Route
