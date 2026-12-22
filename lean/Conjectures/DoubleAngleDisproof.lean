import Conjectures.DoubleAngleFamily
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
Bonfioli's double-angle exclusion fails even at scales strictly
smaller than 2v. The primitive sequence loses an asymptotic fraction
one eighth of that threshold.
-/

namespace DoubleAngle
noncomputable section
open Filter
open scoped Topology

theorem Param.angle_laws (p : Param) :
    let α := Real.arccos p.d
    Real.cos α = p.v / (2 * (p.u:ℝ)) ∧
    (p.a:ℝ)^2 = (p.b:ℝ)^2 + (p.c:ℝ)^2 - 2*p.b*p.c*Real.cos α ∧
    (p.c:ℝ)^2 = (p.a:ℝ)^2 + (p.b:ℝ)^2 - 2*p.a*p.b*Real.cos (2*α) ∧
    ((p.g:ℝ)*p.u*p.b)^2 = ((p.g:ℝ)*p.v*p.b)^2 + ((p.g:ℝ)*p.u*p.b)^2 -
      2*((p.g:ℝ)*p.v*p.b)*((p.g:ℝ)*p.u*p.b)*Real.cos α := by
  intro α
  have hd := p.altitude
  have h : Real.cos α = p.d := Real.cos_arccos (by nlinarith) (by nlinarith)
  rw [Real.cos_two_mul,h]
  refine ⟨rfl,?_,?_,?_⟩
  all_goals simp only [p.real_a,p.real_b,p.real_c,p.real_v]
  all_goals ring

theorem infinite_family {u : ℕ} (h : 4 ≤ u) :
    let v := 2*u-1
    let b := v^2-u^2
    let g := scale u v
    Nat.Coprime u v ∧ u < v ∧ v < 2*u ∧
      (u-1)/(v-u)+1 < g ∧ g < 2*v ∧
      Tiled (u^2) b (u*v) (g*v*b) (g*u*b) (b*g^2) := by
  intro v b g
  obtain ⟨a,l,k,hb⟩ := primitive u (by omega)
  have hv : v + 1 = 2*u := by unfold v; omega
  have hl : u < v := l
  have hu : 0 < u := by omega
  have w : 1 ≤ (v-u)^2/v := by
    apply (Nat.le_div_iff_mul_le (hu.trans hl)).mpr
    rw [one_mul,show v-u = u-1 by omega]
    have := Nat.mul_le_mul_left (u-1) (show 3 ≤ u-1 by omega)
    rw [pow_two]
    omega
  have e : (u-1)/(v-u) = 1 := by rw [show v-u=u-1 by omega]; exact Nat.div_self (by omega)
  refine ⟨a,l,k,?_,?_,(family u v hu hl k hb).2.2⟩
  · unfold g scale
    omega
  · unfold g
    rw [scale_eq hu hl]
    omega

theorem bounds {u : ℕ} (h : 4 ≤ u) :
    let v := 2*u-1
    7*v ≤ 4*scale u v ∧ 4*scale u v ≤ 7*v+6 := by
  intro v
  let k := (v-u)^2/v
  have hv : v+1 = 2*u := by unfold v; omega
  have vp : 0 < v := by omega
  have a : v*k ≤ (v-u)^2 := Nat.mul_div_le _ _
  have b : (v-u)^2 < (k+1)*v := (Nat.div_lt_iff_lt_mul vp).mp (Nat.lt_succ_self k)
  have e : 4*(v-u)^2 + 2*v = v^2 + 1 := by
    have t : 2*(v-u)+1 = v := by omega
    nlinarith [congrArg (· ^ 2) t]
  have z : 4*k ≤ v := by
    exact Nat.le_of_mul_le_mul_left (show v*(4*k) ≤ v*v by nlinarith) vp
  have w : v ≤ 4*k+6 := by
    exact Nat.le_of_mul_le_mul_left (show v*v ≤ v*(4*k+6) by nlinarith) vp
  rw [scale_eq (by omega : 0 < u) (by omega : u < v)]
  change 7*v ≤ 4*(2*v-k) ∧ 4*(2*v-k) ≤ 7*v+6
  omega

theorem scale_limit :
    Tendsto (fun u : ℕ => (scale u (2*u-1) : ℝ) / ((2*u-1 : ℕ):ℝ))
      atTop (𝓝 (7/4)) := by
  have ht : Tendsto (fun u : ℕ => ((2*u-1 : ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n+1,fun m h => by omega⟩)
  have hed : Tendsto (fun u : ℕ => (7/4:ℝ) + 2/((2*u-1 : ℕ):ℝ)) atTop (𝓝 (7/4)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (7/4:ℝ))).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hed ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with u hu
    let v := 2*u-1
    have hp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by unfold v; omega)
    have h : 7*(v:ℝ) ≤ 4*(scale u v:ℝ) := by exact_mod_cast (bounds hu).1
    exact (le_div_iff₀ hp).mpr (by linarith)
  · filter_upwards [eventually_ge_atTop 4] with u hu
    let v := 2*u-1
    have hp : (0:ℝ) < v := by exact_mod_cast (show 0 < v by unfold v; omega)
    have h : 4*(scale u v:ℝ) ≤ 7*(v:ℝ)+6 := by exact_mod_cast (bounds hu).2
    apply (div_le_iff₀ hp).mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith

end
end DoubleAngle
