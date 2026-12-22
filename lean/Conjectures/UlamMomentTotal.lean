import Conjectures.UlamMomentPrice
import Conjectures.UlamMomentMargin
import Conjectures.UlamMomentFactor
import Conjectures.UlamMomentCollect
import Conjectures.UlamMomentReduction

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

open Many
variable {k m z : ℕ} {η : ℝ}

/-- Uniform choice of the matching length multiplier. -/
theorem feasible (hk : 4 ≤ k) (hK : K+1 = k) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ {m z : ℕ} {A : Link n} {R : Fin K → Fin n → Link n},
      0 < m → Window k n m → (z:ℝ) ≤ 3*s m*log n → (A.card:ℝ) ≤ 12*(s m)^2 →
      Regime k m A R →
      Affordable A R (demand k n m η ((A.card:ℝ)/(s m)^2)) z := by
  let C := (1000000:ℝ)^K
  have pc : 0 < C := by unfold C; positivity
  obtain ⟨pa,_,_,_,_⟩ := exponents hk
  let η := min 1 (a k/5/(24*(3+2*C)))
  have pe : 0 < η := by unfold η; positivity
  have ue : η ≤ 1 := min_le_left _ _
  have he : 24*η*(3+2*C) ≤ a k/5 := by
    rw [mul_comm 24,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨η,pe,?_⟩
  filter_upwards [eventually_gt_atTop 1,lim.eventually (eventually_ge_atTop 1),
    window_power hk, reduction hk hK,
    log_growth 1 pa (show 0 < overhead K by unfold overhead; positivity),
    log_growth (2*k+1) (show 0 < a k/5 by positivity)
      (show 0 < 2+1000000*C by positivity),
    log_growth 2 (show 0 < 2*a k/15 by positivity) (by norm_num : (0:ℝ) < 440)]
    with n big hl bounds red logcost small cap
  intro m z A R hm win support top reg
  have hn : 1 < (n:ℝ) := by exact_mod_cast big
  have pn : 0 < (n:ℝ) := by linarith
  have l : 0 < log n := by linarith
  have ps := s_pos hm
  let ρ := (A.card:ℝ)/(s m)^2
  let r := demand k n m η ρ
  have low : c/log n ≤ ρ := by
    unfold ρ
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div]
    exact reg.initial
  have p := (div_pos c_pos l).trans_le low
  have high : ρ ≤ 12 := (div_le_iff₀ (by positivity : 0 < (s m)^2)).mpr top
  have hr : (r:ℝ) ≤ 20*log n := (demand_bound hl pe ue p high (win.weight hk hn hl hm) rfl).1
  obtain ⟨u₀,v₀,u,v,γ,β,budget,pu,hu,pv,hv,pw,hw,rare,rows⟩ := red hm win hr reg
  have hi := demand_cost hk win hm hn hl pc pe ue he low high pu hu small (r:=r) rfl
  have lo := cross_control r hl hr hv hw pn cap
  have d : 1 ≤ (n:ℝ)^(a k/5) := one_le_rpow hn.le (by positivity)
  obtain ⟨h₀,h₁⟩ := control pu pv pw d rare lo hi
  rw [pow_one] at logcost
  refine ⟨u₀,v₀,u,v,γ,β,budget,h₁,?_⟩
  exact fun i => margin hk hn hl (bounds win).2 logcost support (rows i) h₀

end
end Ulam.Moment
