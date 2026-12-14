import Conjectures.NonpowerWordUniformMove

/-! Bounds for the truncated transition. Write the action on a test
as its original value plus the weighted increments for two hits. The
discarded pairs contribute only through the size of their increments. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x : ℕ → ℝ} {m n : ℕ} {ε : ℝ}

theorem weighted_abs (h : subPartition x) (he : 0 ≤ ε) {f : ℕ → ℝ}
    (hf : ∀ i < m, |f i| ≤ ε) : |∑ i ∈ range m, x i * f i| ≤ ε := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range m, x i * ε := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (h.1 i)]
      exact mul_le_mul_of_nonneg_left (hf _ (mem_range.mp hi)) (h.1 i)
    _ ≤ ε := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left he (h.2.2 m)

theorem rankPairMean_sub (m : ℕ) (x : ℕ → ℝ) (f g : ℕ → ℕ → ℝ) :
    rankPairMean m x (fun i j => f i j - g i j) =
      rankPairMean m x f - rankPairMean m x g := by
  simp only [rankPairMean,mul_sub,sum_sub_distrib]

theorem rankPairMean_diff (h : subPartition x) (he : 0 ≤ ε) {f g : ℕ → ℕ → ℝ}
    (hg : ∀ i < m, ∀ j < m, |f i j - g i j| ≤ ε) :
    |rankPairMean m x f - rankPairMean m x g| ≤ ε := by
  rw [← rankPairMean_sub]
  exact weighted_abs h he fun i hi => weighted_abs h he (hg i hi)

def keepPairs (m : ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if max i j < m then f i j else 0

theorem rankPairMean_keep (h : m ≤ n) (x : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    rankPairMean n x (keepPairs m f) = rankPairMean m x f := by
  unfold rankPairMean
  rw [← sum_subset (range_mono h) (f := fun i => x i *
    ∑ j ∈ range n, x j * keepPairs m f i j) (by
      intro i _ hi
      have hle := mt mem_range.mpr hi
      simp [keepPairs,max_lt_iff,hle])]
  refine sum_congr rfl fun i hi => ?_
  apply congrArg (x i * ·)
  rw [← sum_subset (range_mono h) (f := fun j => x j * keepPairs m f i j) (by
    intro j _ hj
    simp [keepPairs,max_lt_iff,mt mem_range.mpr hj])]
  exact sum_congr rfl fun j hj => by
    rw [keepPairs,ite_eq_left (max_lt (mem_range.mp hi) (mem_range.mp hj))]

theorem rankPairMean_tail (h : subPartition x) (he : 0 ≤ ε) (a b : ℕ)
    (ha : m ≤ a) (hb : m ≤ b) {f : ℕ → ℕ → ℝ}
    (hf : ∀ i j, m ≤ max i j → |f i j| ≤ ε) :
    |rankPairMean a x f - rankPairMean b x f| ≤ ε := by
  rw [← rankPairMean_keep (le_max_left a b),← rankPairMean_keep (le_max_right a b)]
  apply rankPairMean_diff h he
  intro i _ j _
  unfold keepPairs
  split <;> split
  · simpa using he
  · rw [sub_zero]
    exact hf i j (by omega)
  · rw [zero_sub,abs_neg]
    exact hf i j (by omega)
  · simpa using he

theorem rankPairMean_const (hm : headSum m x = 1) (c : ℝ) :
    rankPairMean m x (fun _ _ => c) = c := by
  unfold headSum at hm
  simp only [rankPairMean,← sum_mul,hm,one_mul]

end
end FerayNonpower
