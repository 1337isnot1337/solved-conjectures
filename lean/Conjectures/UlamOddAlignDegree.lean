import Conjectures.UlamOddAlignFamily

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {n d K : ℕ} {C t z N E : ℝ} {R R' : System (Fin n)}
    {l : Finset (Fin n) → Finset (Fin n)}

theorem degree_sum (h : Uniform (d+1) R) :
    ∑ w, (degree R w:ℝ) = ((d:ℝ)+1)*R.card := by
  have eq : ∑ w, degree R w = (d+1) * R.card := by
    simp only [degree,card_filter]
    rw [sum_comm]
    have a (e) (m : e ∈ R) : ∑ w, (if w ∈ e then (1:ℕ) else 0) = d+1 := by
      simp [h e m]
    rw [sum_congr rfl a,sum_const,smul_eq_mul,mul_comm]
  rw [← Nat.cast_sum,eq]
  push_cast
  rfl

theorem Spread.make (s : Scale d K n C t z N) (a : Target d K C t z R l)
    (sub : R' ⊆ R) (half : (R.card:ℝ) ≤ 2*R'.card)
    (cap : ∀ u, 1 ≤ (u : Finset (Fin n)).card → u.card ≤ d →
      (codegree R' u:ℝ) ≤ R.card*(t/n)^u.card/N^1000) :
    ∃ U, Spread d n C t z N R.card R' U l := by
  let U := univ.filter fun w => (R.card:ℝ) ≤ 4*(n:ℝ)*degree R' w
  have r : Uniform (d+1) R' := fun _ m => a.uniform _ (sub m)
  have lab : Labels d R l N := ⟨fun e m => (a.light e m).trans s.labels,
    fun e i h => (a.bound e i h).trans s.labels⟩
  refine ⟨U,r,lab.mono sub,a.mass,?_,fun _ h => (mem_filter.mp h).2,cap⟩
  have pn := s.npos
  have small : 4 * ∑ w ∈ univ \ U, (degree R' w:ℝ) ≤ R.card := by
    have b (w) (m : w ∈ univ \ U) : 4*(n:ℝ)*degree R' w ≤ R.card :=
      le_of_not_ge fun g => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,g⟩)
    have e := sum_le_sum b
    rw [← mul_sum,sum_const,nsmul_eq_mul] at e
    have u : (univ \ U).card ≤ n :=
      (card_le_card sdiff_subset).trans_eq (by rw [card_univ,Fintype.card_fin])
    refine le_of_mul_le_mul_left ?_ pn
    rw [← mul_assoc,mul_comm (n:ℝ)]
    exact e.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (Nat.cast_nonneg _))
  have h := degree_sum r
  rw [← sum_sdiff (subset_univ U)] at h
  linarith only [half,h,small,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d)
    (Nat.cast_nonneg (α:=ℝ) R'.card)]

end
end Ulam.Odd.Align
