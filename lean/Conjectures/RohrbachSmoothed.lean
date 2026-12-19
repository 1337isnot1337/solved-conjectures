import Conjectures.RohrbachAverage
import Mathlib.Analysis.Real.Sqrt
import Conjectures.RohrbachAtom

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def padded (m n : ℕ) (b : ℝ) (u : ℕ → ℝ) (i : ℕ) :=
  window m u i / m + if i < 2*m then Real.sqrt (b/n) else 0

theorem pad_lo (u : ℕ → ℝ) (m n : ℕ) (b : ℝ) (i : ℕ) :
    window m u i / m ≤ padded m n b u i := by
  rw [padded]
  split <;> linarith [Real.sqrt_nonneg (b/n)]

theorem pad_pos (hu : ∀ i, 0 ≤ u i) (m n : ℕ) (b : ℝ) (i : ℕ) :
    0 ≤ padded m n b u i :=
  (div_nonneg (window_pos hu m i) (Nat.cast_nonneg _)).trans (pad_lo u m n b i)

theorem total_padded (hu : ∀ i, 0 ≤ u i) (hw : total n u ≤ 1) (hm : 0 < m)
    (b : ℝ) : total n (padded m n b u) ≤ 1 + (2:ℝ)*m*Real.sqrt (b/n) := by
  have h₁ : total n (window m u) / m ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)),one_mul]
    exact (total_window hu m n).trans ((mul_le_mul_of_nonneg_left hw
      (Nat.cast_nonneg m)).trans_eq (mul_one _))
  let v := fun i : ℕ => if i < 2*m then Real.sqrt (b/n) else 0
  have h₂ : total n v ≤ (2:ℝ)*m*Real.sqrt (b/n) := by
    have hv : ∀ i, 0 ≤ v i := fun i => by unfold v;split <;> positivity
    have h := total_mono hv (show n ≤ max (2*m) n from le_max_right _ _)
    apply h.trans
    have he : (range (max (2*m) n)).filter (fun i => i < 2*m) = range (2*m) := by
      ext; simp only [mem_filter,mem_range];omega
    rw [total]
    simp only [v,← sum_filter,he,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact le_rfl
  unfold total padded
  rw [sum_add_distrib,← divide_sum]
  exact add_le_add h₁ h₂

theorem square_mono (hp : ∀ i, 0 ≤ u i) (hl : ∀ i, u i ≤ v i) (s : ℕ) :
    square u s ≤ square v s := by
  exact sum_le_sum fun i _ => mul_le_mul (hl _) (hl _) (hp _) ((hp _).trans (hl _))

end
end Rohrbach
