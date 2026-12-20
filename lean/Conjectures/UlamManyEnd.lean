import Conjectures.UlamManyNeed
import Conjectures.UlamStarPiece
import Conjectures.UlamRandom
import Conjectures.UlamDense

/-! The two potential payments for all positive edge counts, assuming the simultaneous middle-window lemma. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem step (hk : 4 ≤ k) (sim : Simultaneous k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin k → System (Fin n)},
      Inputs H m → 0 < m → ∃ F, Piece H F ∧
        (c*need m ((n:ℝ)^2) (rate k n) ≤ F.card ∨ c*need m (pivot k n) (rate k n) ≤ F.card) := by
  obtain ⟨d,pd,all⟩ := dense
  obtain ⟨v,pv,give⟩ := sim
  have pf := factor_pos k
  let c := min d (min (1/2) (v/factor k))
  have pc : 0 < c := by unfold c; positivity
  have cd : c ≤ d := min_le_left _ _
  have half : c ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have cv : c*factor k ≤ v :=
    (le_div_iff₀ pf).mp ((min_le_right _ _).trans (min_le_right _ _))
  have pos : 0 < k := by omega
  refine ⟨c,pc,?_⟩
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [give,dominate hk,eventually_gt_atTop 1,lim.eventually (eventually_ge_atTop 1)]
    with n middle rate_le hn hl
  intro m H h hm
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by positivity
  have pl := log_pos nn
  rcases le_total m (n^2) with low | high
  · obtain ⟨F,f,size⟩ := star_piece pos h hm
    refine ⟨F,f,.inl ?_⟩
    exact (mul_le_mul_of_nonneg_left (star_pay hm nn low rate_le) pc.le).trans
      ((mul_le_mul_of_nonneg_right half (by positivity)).trans (by linarith only [size]))
  rcases le_total (pivot k n) (m:ℝ) with last | below
  · obtain ⟨F,f,size⟩ := random h pos hm
    refine ⟨F,f,.inr ?_⟩
    exact (mul_le_mul_of_nonneg_left (far hk nn last) pc.le).trans
      ((mul_le_of_le_one_left (by unfold p; positivity) (by linarith)).trans size)
  rcases le_total (pivot k n/(log n)^2) (m:ℝ) with above | first
  · have win : Window k n m := ⟨above,below⟩
    have pw : 0 < W k n m := by linarith [win.weight hk nn hl hm]
    have ps := s_pos hm
    obtain ⟨F,f,size⟩ := middle h hm win
    refine ⟨F,f,.inr ?_⟩
    refine (mul_le_mul_of_nonneg_left (middle_need hk nn hl hm win) pc.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right cv (by positivity)).trans
      (by rw [← mul_div_assoc,← mul_assoc]; exact size)
  obtain ⟨F,f,size⟩ := all h pos hn high
  refine ⟨F,f,?_⟩
  rcases le_total ((m:ℝ)^(3/2:ℝ)/n^(5/2:ℝ)) ((m:ℝ)^(1/3:ℝ)) with first_le | last_le
  · rw [min_eq_left first_le] at size
    exact .inl ((mul_le_mul_of_nonneg_left (first_pay hm nn high rate_le) pc.le).trans
      ((mul_le_mul_of_nonneg_right cd (by positivity)).trans size))
  rw [min_eq_right last_le] at size
  exact .inr ((mul_le_mul_of_nonneg_left (early hk nn hm below first) pc.le).trans
    ((mul_le_mul_of_nonneg_right cd (s_pos hm).le).trans size))

end
end Ulam.Many
