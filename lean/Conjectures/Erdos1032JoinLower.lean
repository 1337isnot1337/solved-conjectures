import Conjectures.Erdos1032JoinScale

/-! Transfer the interval construction to every sufficiently large order, with the logarithmic degree bound. -/

namespace Erdos1032
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

open Real

theorem lower (iv : Interval) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), Critical G 3 ∧ ∀ v, c*n ≤ (G.degree v:ℝ)*log n := by
  obtain ⟨A,p,works⟩ := Join.all_orders iv
  have lp : 0 < log 2 := log_pos (by norm_num)
  let c := log 2/(2*A)
  have pc : 0 < c := by unfold c; positivity
  refine ⟨c,pc,?_⟩
  filter_upwards [works] with n hn
  obtain ⟨h,le,upper,G,critical,big⟩ := hn
  have lo : (2:ℝ)^h ≤ n := by exact_mod_cast le
  have top : (n:ℝ) ≤ A*((2:ℝ)^h*h) := by exact_mod_cast upper
  have rate := log_le_log (by positivity) lo
  rw [log_pow] at rate
  refine ⟨G,critical,fun v => ?_⟩
  have degree : (2:ℝ)^h ≤ 2*G.degree v := by exact_mod_cast big v
  calc
    _ ≤ c*(A*((2:ℝ)^h*h)) := mul_le_mul_of_nonneg_left top pc.le
    _ = (2:ℝ)^h * (h*log 2) / 2 := by unfold c; field_simp
    _ ≤ 2*(G.degree v:ℝ)*log n / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul degree rate (by positivity) (by positivity))
        (by norm_num)
    _ = _ := by ring

end
end Erdos1032
