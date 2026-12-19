import Conjectures.NonpowerWordSplitMerge

/-! Use the equal-mass bins of the original uniform-stick coupling.
The bin index starts at zero. Rounding changes the mass of each child
by at most one vertex divided by the degree, even for very short cycles. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def binTest (n : ℕ) (f : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ k : Fin (n+1), (cutBin n k).indicator (fun _ => f k.val) u

theorem bin_integral (n : ℕ) (f : ℕ → ℝ) :
    Integrable (binTest n f) unitUniform ∧
    (∫ u, binTest n f u ∂unitUniform) = offsetMean (n+1) f := by
  have hi (k : Fin (n+1)) (_ : k ∈ univ) :
      Integrable ((cutBin n k).indicator (fun _ => f k.val)) unitUniform :=
    (integrable_const _).indicator (measurableSet_cutBin _ _)
  unfold binTest
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,offsetMean,← Fin.sum_univ_eq_sum_range,
    Nat.cast_succ,Finset.sum_div]
  apply sum_congr rfl
  intro k _
  rw [integral_indicator_const _ (measurableSet_cutBin n k),cutBin_mass,smul_eq_mul]
  ring

theorem bin_value (n : ℕ) (f : ℕ → ℝ) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∃ d < n+1, binTest n f u = f d ∧
      (d : ℝ) ≤ u * ((n+1 : ℕ) : ℝ) ∧ u * ((n+1 : ℕ) : ℝ) < d+1 := by
  obtain ⟨k,hk⟩ := exists_cutBin n u
  refine ⟨k.val,k.isLt,?_,?_⟩
  · unfold binTest
    rw [sum_eq_single_of_mem k (mem_univ _),Set.indicator_of_mem hk]
    intro j _ hj
    apply Set.indicator_of_notMem
    intro he
    exact hj (Fin.ext (Nat.succ.inj (Eq.trans (Eq.symm
      (show cutSize (n+1) u = j.val+1 from he)) hk)))
  · have hp := mul_nonneg hu.1 (Nat.cast_nonneg (α := ℝ) (n+1))
    have hl : ⌊u * ((n+1 : ℕ) : ℝ)⌋₊ < n+1 :=
      (Nat.floor_lt hp).mpr (mul_lt_of_lt_one_left (by positivity) hu.2)
    change min (n+1) (⌊u * ((n+1 : ℕ) : ℝ)⌋₊ + 1) = k.val+1 at hk
    rw [min_eq_right hl,Nat.succ.injEq,Nat.floor_eq_iff hp] at hk
    exact hk

theorem bin_error {N l d : ℕ} (hl : 0 < l) {u a : ℝ} (ha : a = l / ((N : ℝ)+1))
    (hlo : (d : ℝ) ≤ u * l) (hhi : u * l < d+1) :
    |d / (l : ℝ) * a - u * a| ≤ 1 / ((N : ℝ)+1) := by
  rw [ha,div_mul_div_cancel₀ (by positivity : (l : ℝ) ≠ 0),
    ← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : (0 : ℝ) < N+1)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)

theorem coupled_split (F : RankTest) {δ ε : ℝ}
    (hm : ∀ x ∈ rankCube, ∀ y ∈ rankCube, (∀ k, |x k - y k| ≤ δ) → |F x - F y| ≤ ε)
    {N l : ℕ} (hN : 1 / ((N : ℝ)+1) ≤ δ) (hl : 0 < l) {x : ℕ → ℝ}
    (hx : subPartition x) {i : ℕ} (hi : x i = l / ((N : ℝ)+1)) :
    |offsetMean l (fun d => F (rankSplit i x (d / (l : ℝ)))) -
      ∫ u, F (rankSplit i x u) ∂unitUniform| ≤ ε := by
  obtain _|n := l
  · omega
  let f := fun d : ℕ => F (rankSplit i x (d / ((n+1 : ℕ) : ℝ)))
  rw [← (bin_integral n f).2]
  apply integral_diff_bound (bin_integral n f).1 (integrable_split F x i)
  intro u hu
  obtain ⟨d,hd,he,hlo,hhi⟩ := bin_value n f hu
  rw [he]
  have hd' : (d : ℝ) / ((n+1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity,div_le_one_of_le₀ (Nat.cast_le.mpr hd.le) (by positivity)⟩
  exact hm _ (split_cube hx i hd') _ (split_cube hx i (Set.Ico_subset_Icc_self hu))
    (fun k => (split_close x i _ _ k).trans ((bin_error hl hi hlo hhi).trans hN))

end
end FerayNonpower
