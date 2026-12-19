import Conjectures.RohrbachSmoothed

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {B₀ : ℝ}

theorem initial_bound (hu : ∀ i, 0 ≤ u i) (hb : 0 ≤ B₀) (hn : 0 < n)
    (h : s < 2*m) : B₀ ≤ (n:ℝ) * square (padded m n B₀ u) s := by
  have hm : 0 < 2*m := by omega
  let f := padded m n B₀ u
  have ht : ∀ i, 0 ≤ f i := pad_pos hu _ _ _
  have hl : Real.sqrt (B₀/n) ≤ f 0 := by
    rw [show f 0 = window m u 0 / m + Real.sqrt (B₀/n) by
      unfold f padded;rw [ite_eq_left hm]]
    exact le_add_of_nonneg_left (div_nonneg (window_pos hu _ _) (Nat.cast_nonneg _))
  have hl' : Real.sqrt (B₀/n) ≤ f s := by
    rw [show f s = window m u s / m + Real.sqrt (B₀/n) by
      unfold f padded;rw [ite_eq_left h]]
    exact le_add_of_nonneg_left (div_nonneg (window_pos hu _ _) (Nat.cast_nonneg _))
  have hz : f 0 * f (s-0) ≤ square f s :=
    single_le_sum (f:=fun i => f i * f (s-i)) (fun i _ => mul_nonneg (ht i) (ht _))
      (mem_range.mpr (Nat.succ_pos s))
  rw [mul_comm,← div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact le_trans (by rw [Nat.sub_zero,← Real.sq_sqrt (by positivity : 0 ≤ B₀/n),sq]
                     exact mul_le_mul hl hl' (Real.sqrt_nonneg _) (ht _)) hz

/-- A lower bound for the sum over m consecutive coefficients covers
all but a short initial interval after two independent uniform shifts. -/
theorem central_of (hm : 0 < m) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ j, m ≤ j → j < n → B₀*(m-1:ℝ) ≤ n * window m (square u) j)
    (hw : ∀ i, window m u i / m ≤ v i)
    (hs : 2*m ≤ s) (hs' : s < n) :
    B₀*((m:ℝ)-1)/m ≤ n * square v s := by
  have ht : (m:ℝ)*(B₀*((m:ℝ)-1)) ≤ n * window m (window m (square u)) s := by
    rw [window_formula _ (by omega),mul_sum]
    have hl := sum_le_sum (s:=range m) (f:=fun _ => B₀*((m:ℝ)-1))
      (g:=fun i => n * window m (square u) (s-i)) (fun i hi => by
        have := mem_range.mp hi
        exact h _ (by omega) (by omega))
    simpa only [sum_const,card_range,nsmul_eq_mul] using hl
  have hh : (∀ i, 0 ≤ window m u i / m) :=
    fun i => div_nonneg (window_pos hu _ _) (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (square_mono hh hw s)
    (Nat.cast_nonneg n))
  rw [square_div,square_window,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (m:ℝ)^2)).mpr
  exact le_trans (le_of_eq (by field_simp)) ht

theorem central (hm : 0 < m) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ j, m ≤ j → j < n → B₀*(m-1:ℝ) ≤ n * window m (square u) j)
    (hs : 2*m ≤ s) (hs' : s < n) :
    B₀*((m:ℝ)-1)/m ≤ n * square (padded m n B₀ u) s :=
  central_of hm hu h (pad_lo u m n B₀) hs hs'

end
end Rohrbach
