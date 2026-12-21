import Conjectures.RohrbachMeasure
import Conjectures.RohrbachCore
import Mathlib.Topology.MetricSpace.Thickening

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

def net (n : ℕ) (S : Set ℝ) := (range (n+1)).filter fun i : ℕ => (i:ℝ)/n ∈ S

def block (n i : ℕ) := Set.Icc ((i:ℝ)/n) (((i:ℝ)+1)/n)

theorem net_cover {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1) (hn : 0 < n)
    (hd : 1/(n:ℝ) ≤ δ) :
    K ⊆ ⋃ i ∈ net n (Metric.cthickening δ K), block n i := by
  have hp : 0 < (n:ℝ) := by positivity
  intro x hx
  obtain ⟨h₀,h₁⟩ := hK hx
  let i := ⌊x*n⌋₊
  have hl : (i:ℝ) ≤ x*n := Nat.floor_le (mul_nonneg h₀ hp.le)
  have hu : x*n < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : i ≤ n := by exact_mod_cast (show (i:ℝ) ≤ n by nlinarith)
  have hix := (div_le_iff₀ hp).mpr hl
  have hdist : dist ((i:ℝ)/n) x ≤ δ := by
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hix)]
    apply le_trans _ hd
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
    linarith
  simp only [Set.mem_iUnion]
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),
    Metric.mem_cthickening_of_dist_le _ _ _ _ hx hdist⟩,hix,(le_div_iff₀ hp).mpr hu.le⟩

theorem block_length (n i : ℕ) :
    volume.real (block n i) = 1/(n:ℝ) := by
  rw [Measure.real,block,Real.volume_Icc,
    show ((i:ℝ)+1)/n-(i:ℝ)/n=1/n by ring,ENNReal.toReal_ofReal (by positivity)]

theorem net_mass {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1) (hn : 0 < n)
    (hd : 1/(n:ℝ) ≤ δ) :
    (n:ℝ)*volume.real K ≤ (net n (Metric.cthickening δ K)).card := by
  have hf : volume (⋃ i ∈ net n (Metric.cthickening δ K), block n i) ≠ ∞ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr
      fun i _ => measure_Icc_lt_top) |>.ne
  have hl := (measureReal_mono (μ:=volume) (net_cover hK hn hd) hf).trans
    (measureReal_biUnion_finset_le _ _)
  simp only [block_length,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hl
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hl

end
end Rohrbach
