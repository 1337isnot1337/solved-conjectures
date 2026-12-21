import Conjectures.MooreRouteStep

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem Thin.total (h : Thin G) (diam : G.ediam ≤ ↑(3:ℕ)) (t : ℕ) :
    ∑ x, ∑ y, costs G t x y ≤ ∑ x, ∑ y, t * defect G x y := by
  have eq : (source G t).card = ∑ x, ∑ y, costs G t x y := by
    simp only [source,card_over,costs,Fintype.sum_prod_type]
  rw [← eq]
  apply (h.rotate_bound t).trans
  simp only [target,card_over,Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases light : w G x y ≤ t
  · have same (q : V × V) (hq : q ∈ Trip G x y) :
        ((Trip G x y).erase q).card = w G x y - 1 := card_erase_of_mem hq
    simp only [ite_eq_left light]
    rw [sum_congr rfl same,sum_const,smul_eq_mul]
    have e := defect_eq diam x y
    exact Nat.mul_le_mul light (by omega)
  · simp [light]

theorem Thin.cycle_low (h : Thin G) (t : ℕ) {p : V × V}
    (large : 2*t < w G x y) (miss : p ∈ misses G t x y) :
    w G x y ≤ 2*(light G t x y p).card := by
  obtain ⟨a,b⟩ := p
  obtain ⟨hp,no⟩ := mem_sdiff.mp miss
  have r := h.in_R hp (show t < w G x y by omega)
  have few : (heavy G t x y (a,b)).card < t := by
    by_contra! ge
    exact no (mem_filter.mpr ⟨hp,h.in_L hp ge,r⟩)
  have eq : (heavy G t x y (a,b)).card + (light G t x y (a,b)).card = w G x y - 1 := by
    rw [heavy,light,w,← card_erase_of_mem hp]
    simpa only [not_lt] using (card_filter_add_card_filter_not
      (s:=(Trip G x y).erase (a,b)) (fun q => t < w G b q.1))
  omega

end
end MooreGap.Route
