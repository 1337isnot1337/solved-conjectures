import Conjectures.JointWordPowerPolynomial

/-! Approximate the test on the unit interval. For the comparison
model the distribution function is an explicit finite average. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J]  {m : ℕ} [NeZero m]
variable {d n k N : ℕ}

def powerCDF (d : ℕ) [NeZero d] (t : ℝ) :=
  uniformMean fun a : ZMod d => min 1 (max 0 (t * childrenCount d a))

theorem continuous_powerCDF (d : ℕ) [NeZero d] : Continuous (powerCDF d) := by
  unfold powerCDF uniformMean
  exact (continuous_finsetSum _ fun _ _ => continuous_const.min
    (continuous_const.max (continuous_id.mul continuous_const))).div_const _



namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a)

theorem Roots.power_continuous (h : c.Roots len) (hi : s.base i = i)
    (j : (N : ℕ) → Fin (N+1)) (d : ℕ) [NeZero d] {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (labelGap ht i (len i) d f j) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε / 4 := by positivity
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn _ hp
  have hl := h.power_polynomial ht j d hi P
  filter_upwards [(Metric.tendsto_nhds.mp hl _ hp)] with N hn
  have hv := label_gap_close ht j d (f := fun x => P.eval x) (g := f)
    (fun x hx => (hP x hx).le) i (len i) N
  rw [Real.dist_eq,sub_zero] at hn ⊢
  exact abs_lt.mpr (by constructor <;> linarith only [hε,abs_lt.mp hn,abs_le.mp hv])

theorem Roots.divided_cdf (h : c.Roots len) (hi : s.base i = i)
    (d : ℕ) [NeZero d] (t : ℝ) :
    Tendsto (fun N => fixedMark ht i (len i) (divideMean d (atMost t)) N 0)
      atTop (𝓝 (powerCDF d t)) := by
  have : NeZero (len i) := ⟨(h.pos i).ne'⟩
  have hu := tendsto_finsetSum univ fun (a : ZMod d) _ =>
    h.fixed_limit ht hi rfl (fun _ => 0) (t * childrenCount d a)
  refine (hu.div_const (Fintype.card (ZMod d) : ℝ)).congr fun N => ?_
  change uniformMean (fun a : ZMod d => fixedMark ht i (len i)
    (atMost (t * childrenCount d a)) N 0) = _
  unfold fixedMark
  rw [mean_comm]
  refine congrArg uniformMean (funext fun g => ?_)
  unfold divideMean
  refine congrArg uniformMean (funext fun a => ?_)
  have hp : 0 < (childrenCount d a : ℝ) := by
    exact_mod_cast (show 0 < childrenCount d a from Nat.gcd_pos_of_pos_right _ (NeZero.pos d))
  simp only [atMost,div_le_iff₀ hp]

end Circuits

end
end FerayNonpower.Joint
