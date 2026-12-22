import Conjectures.Asides.Xkcd2529Inputs

/-! # Choosing the window length -/

namespace MarbleWalk.Blocks
open Filter
noncomputable section

def radius (D : ℝ) (N : ℕ) := ⌊Real.sqrt N / (10*D)⌋₊

theorem radius_top {D : ℝ} (hd : 0 < D) : Tendsto (radius D) atTop atTop := by
  have e := sqrt_top.atTop_div_const (show 0 < 10*D by positivity)
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [e.eventually (eventually_ge_atTop (b:ℝ))] with n hn
  exact Nat.le_floor hn

theorem margin_top : Tendsto margin atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (b*10)] with n hn
  exact Nat.le_div_iff_mul_le (by decide : 0 < 10) |>.mpr hn

theorem scale_eventual {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ N in atTop, Scale N (radius D N) D := by
  have hd : 0 < D := by linarith
  have htop : Tendsto (fun n => (radius D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (radius_top hd)
  filter_upwards [htop.eventually (eventually_ge_atTop D),
    margin_top.eventually (eventually_ge_atTop 20),
    (radius_top hd).eventually (eventually_ge_atTop 2)] with N h₁ h₂ h₃
  let h := radius D N
  have hc : (D*h)^2 ≤ (margin N:ℝ) := by
    have hf : (h:ℝ) ≤ Real.sqrt N / (10*D) := Nat.floor_le (by positivity)
    have he : (h:ℝ)*(10*D) ≤ Real.sqrt N := (le_div_iff₀ (by positivity)).mp hf
    have hs := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg N)).mpr he
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hs
    have hm : (N:ℝ) ≤ 100 * margin N := by
      have hn : N ≤ 100 * margin N := by unfold margin at *; omega
      exact_mod_cast hn
    nlinarith
  refine ⟨h₂,by omega,?_,hd,h₁,hc⟩
  have hh : 2 ≤ (h:ℝ) := by exact_mod_cast h₃
  have he : (h:ℝ) ≤ D*h := le_mul_of_one_le_left (by positivity) hD
  have hn : 2*(h:ℝ) ≤ margin N :=
    (show 2*(h:ℝ) ≤ (h:ℝ)^2 by nlinarith).trans
      (((sq_le_sq₀ (by positivity) (by positivity)).mpr he).trans hc)
  exact_mod_cast hn

theorem excess_radius (hw : WalkExcess) {D δ : ℝ} (hd : 0 < D) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, Excess N (δ * radius D N) := by
  filter_upwards [hw.uniform (show 0 < δ / (20*D) by positivity),
    (radius_top hd).eventually (eventually_ge_atTop 1)] with N he hn
  intro j hj
  apply (he j hj).trans
  have hf : Real.sqrt N / (10*D) < (radius D N:ℝ) + 1 := Nat.lt_floor_add_one _
  have hc : (1:ℝ) ≤ radius D N := by exact_mod_cast hn
  have hb : Real.sqrt N ≤ (radius D N:ℝ) * (20*D) := by
    rw [div_lt_iff₀ (by positivity)] at hf
    nlinarith [mul_le_mul_of_nonneg_right hc hd.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hδ.le

end
end MarbleWalk.Blocks
