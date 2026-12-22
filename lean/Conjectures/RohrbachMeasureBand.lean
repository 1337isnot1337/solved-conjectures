import Conjectures.RohrbachMeasureInterval
import Conjectures.RohrbachBands

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

theorem strip_mass {μ : Dist} (h : Majorizes μ b) (hb : 0 < b)
    (hn : 0 < n) (hm : 1 < m) (hs : m ≤ s) (hs' : s < n) :
    b*(((m:ℝ)-1)/n) ≤ (μ.toMeasure.prod μ.toMeasure).real (addPair ⁻¹' strip n m s) := by
  have hx := h.apply (S:=strip n m s) measurableSet_Ico (strip_sub hn hs hs')
  rw [strip_length,sums_apply _ (S:=strip n m s) measurableSet_Ico] at hx
  have hp : (1:ℝ) < m := by exact_mod_cast hm
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) hx
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hp.le) (Nat.cast_nonneg _))] at ht
  exact ht

theorem Majorizes.bands {μ : Dist} (h : Majorizes μ b) (hb : 0 < b) : Bands b := by
  intro m n hm hn
  refine ⟨weights μ n,weights_pos μ n,weights_total μ n,fun s hs hs' => ?_⟩
  have hl := (strip_mass h hb hn hm hs hs').trans
    (measureReal_mono (strip_cover hn m s) (measure_ne_top _ _))
  have hu := (hl.trans (measureReal_biUnion_finset_le _ _)).trans
    (sum_le_sum (fun t _ => boxes_upper μ n (s-t)))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm _ (n:ℝ)] at hu
  rw [window_formula _ (by omega)]
  exact hu

end
end Rohrbach
