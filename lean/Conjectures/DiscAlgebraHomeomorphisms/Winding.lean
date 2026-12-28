import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Winding numbers of `2π`-periodic curves

A curve is a function `γ : ℝ → ℂ` of the angle.  `HasWinding γ n` says that `γ` has a continuous
logarithm on `ℝ` that grows by `2πi n` over each period.  In particular `γ` has no zero.
-/

open Set Filter Topology
open scoped Real

namespace DiscAlgebraHomeomorphisms

/-- The curve `γ` misses `0`, is `2π`-periodic and winds `n` times around `0`: it has a continuous
logarithm that grows by `2πi n` over each period. -/
def HasWinding (γ : ℝ → ℂ) (n : ℤ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ (∀ t, Complex.exp (L t) = γ t) ∧
    ∀ t, L (t + 2 * π) = L t + n * (2 * π * Complex.I)

namespace HasWinding

theorem congr {γ δ : ℝ → ℂ} {n : ℤ} (h : HasWinding γ n) (e : ∀ t, δ t = γ t) :
    HasWinding δ n := by
  obtain rfl : δ = γ := funext e
  exact h

/-- The winding number is unique. -/
theorem unique {γ : ℝ → ℂ} {m n : ℤ} (h : HasWinding γ m) (h' : HasWinding γ n) : m = n := by
  obtain ⟨L, hL, hLe, hLp⟩ := h
  obtain ⟨M, hM, hMe, hMp⟩ := h'
  have hint : ∀ t, ∃ k : ℤ, L t = M t + k * (2 * π * Complex.I) := fun t =>
    Complex.exp_eq_exp_iff_exists_int.1 ((hLe t).trans (hMe t).symm)
  choose k hk using hint
  have hkc : Continuous fun t => (k t : ℝ) := by
    have : (fun t => (k t : ℝ)) = fun t => ((L t - M t) / (2 * π * Complex.I)).re := by
      funext t
      rw [hk t, add_sub_cancel_left, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
      simp
    rw [this]; fun_prop
  have hkc' : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hkc
  have hconst : k (0 + 2 * π) = k 0 := PreconnectedSpace.constant inferInstance hkc'
  have e1 := hLp 0
  rw [hk (0 + 2 * π), hk 0, hMp 0, hconst] at e1
  have : ((n : ℂ) - m) * (2 * π * Complex.I) = 0 := by linear_combination e1
  rcases mul_eq_zero.1 this with h | h
  · exact_mod_cast (sub_eq_zero.1 h).symm
  · exact absurd h Complex.two_pi_I_ne_zero

theorem mul {γ δ : ℝ → ℂ} {m n : ℤ} (h : HasWinding γ m) (h' : HasWinding δ n) :
    HasWinding (fun t => γ t * δ t) (m + n) := by
  obtain ⟨L, hL, hLe, hLp⟩ := h
  obtain ⟨M, hM, hMe, hMp⟩ := h'
  refine ⟨fun t => L t + M t, hL.add hM, fun t => by rw [Complex.exp_add, hLe, hMe], fun t => ?_⟩
  simp only [hLp, hMp]; push_cast; ring

theorem pow {γ : ℝ → ℂ} {m : ℤ} (h : HasWinding γ m) (k : ℕ) :
    HasWinding (fun t => γ t ^ k) (k * m) := by
  obtain ⟨L, hL, hLe, hLp⟩ := h
  refine ⟨fun t => k * L t, by fun_prop, fun t => by rw [Complex.exp_nat_mul, hLe], fun t => ?_⟩
  simp only [hLp]; push_cast; ring

/-- Reparametrisation by a degree one map does not change the winding number. -/
theorem comp {γ : ℝ → ℂ} {m : ℤ} (h : HasWinding γ m) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hp : ∀ t, ψ (t + 2 * π) = ψ t + 2 * π) : HasWinding (fun t => γ (ψ t)) m := by
  obtain ⟨L, hL, hLe, hLp⟩ := h
  exact ⟨fun t => L (ψ t), hL.comp hψ, fun t => hLe _, fun t => by simp only [hp, hLp]⟩

/-- A periodic curve in the slit plane has winding number `0`. -/
theorem of_slitPlane {γ : ℝ → ℂ} (hc : Continuous γ) (hp : ∀ t, γ (t + 2 * π) = γ t)
    (hs : ∀ t, γ t ∈ Complex.slitPlane) : HasWinding γ 0 :=
  ⟨fun t => Complex.log (γ t), hc.clog hs,
    fun t => Complex.exp_log (Complex.slitPlane_ne_zero (hs t)), fun t => by simp [hp]⟩

/-- A small perturbation does not change the winding number. -/
theorem of_norm_sub_lt {γ δ : ℝ → ℂ} {n : ℤ} (h : HasWinding γ n) (hγ : Continuous γ)
    (hγp : ∀ t, γ (t + 2 * π) = γ t) (hδ : Continuous δ) (hδp : ∀ t, δ (t + 2 * π) = δ t)
    (hlt : ∀ t, ‖δ t - γ t‖ < ‖γ t‖) : HasWinding δ n := by
  have h0 : ∀ t, γ t ≠ 0 := fun t => norm_pos_iff.1 ((norm_nonneg _).trans_lt (hlt t))
  have := h.mul (of_slitPlane (γ := fun t => δ t / γ t) (hδ.div₀ hγ h0)
    (fun t => by simp only [hγp, hδp]) fun t => by
      have key : ‖δ t / γ t - 1‖ < 1 → δ t / γ t ∈ Complex.slitPlane := fun h => by
        simpa using Complex.mem_slitPlane_of_norm_lt_one h
      apply key
      rw [div_sub_one (h0 t), norm_div, div_lt_one (norm_pos_iff.2 (h0 t))]
      exact hlt t)
  rw [add_zero] at this
  exact this.congr fun t => (mul_div_cancel₀ _ (h0 t)).symm

theorem const {c : ℂ} (hc : c ≠ 0) : HasWinding (fun _ => c) 0 :=
  ⟨fun _ => Complex.log c, continuous_const, fun _ => Complex.exp_log hc, fun _ => by simp⟩

/-- The curve `t ↦ exp (iψ(t))` winds `n` times if `ψ` grows by `2πn` over each period. -/
theorem of_angle {ψ : ℝ → ℝ} (hψ : Continuous ψ) {n : ℤ}
    (hp : ∀ t, ψ (t + 2 * π) = ψ t + n * (2 * π)) :
    HasWinding (fun t => Complex.exp (ψ t * Complex.I)) n :=
  ⟨fun t => ψ t * Complex.I, by fun_prop, fun _ => rfl, fun t => by
    simp only [hp]; push_cast; ring⟩

/-- Homotopy invariance of the winding number. -/
theorem homotopy {γ : ℝ → ℝ → ℂ} {a b : ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (Icc a b ×ˢ univ))
    (hp : ∀ s ∈ Icc a b, ∀ t, γ s (t + 2 * π) = γ s t)
    (h0 : ∀ s ∈ Icc a b, ∀ t, γ s t ≠ 0) {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b)
    {n : ℤ} (h : HasWinding (γ s) n) : HasWinding (γ s') n := by
  have hcs : ∀ u ∈ Icc a b, Continuous (γ u) := fun u hu => by
    rw [← continuousOn_univ]
    exact hc.comp (f := fun t : ℝ => (u, t)) (by fun_prop) fun t _ => ⟨hu, mem_univ _⟩
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 (2 * π) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcK : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) K := hc.mono (by
    exact prod_mono le_rfl (subset_univ _))
  have hKne : K.Nonempty := ⟨(s, 0), hs, by simp [Real.pi_pos.le]⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hKne hcK.norm
  set c := ‖γ p₀.1 p₀.2‖ with hcdef
  have hcpos : 0 < c := norm_pos_iff.2 (h0 _ hp₀.1 _)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hcK) c hcpos
  have hred : ∀ u ∈ Icc a b, ∀ t, ∃ t' ∈ Icc (0 : ℝ) (2 * π), ∀ v ∈ Icc a b, γ v t = γ v t' := by
    intro u _ t
    refine ⟨toIcoMod Real.two_pi_pos 0 t, ?_, fun v hv => ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      rw [zero_add] at this; exact Ico_subset_Icc_self this
    · have hper : Function.Periodic (γ v) (2 * π) := hp v hv
      rw [toIcoMod, hper.sub_zsmul_eq]
  have key : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist u v < δ → ∀ k : ℤ, HasWinding (γ u) k →
      HasWinding (γ v) k := by
    intro u hu' v hv huv k hk
    refine hk.of_norm_sub_lt (hcs u hu') (hp u hu') (hcs v hv) (hp v hv) fun t => ?_
    obtain ⟨t', ht', e⟩ := hred u hu' t
    rw [e u hu', e v hv]
    refine lt_of_lt_of_le ?_ (hmin (show (u, t') ∈ K from ⟨hu', ht'⟩))
    have := hu (v, t') ⟨hv, ht'⟩ (u, t') ⟨hu', ht'⟩ (by
      simpa [Prod.dist_eq, dist_comm v u] using huv)
    simpa [dist_eq_norm] using this
  have hpre : IsPreconnected (Icc a b) := isPreconnected_Icc
  exact hpre.induction₂' (fun u v => HasWinding (γ u) n → HasWinding (γ v) n)
    (fun u hu' => by
      have : ∀ᶠ v in 𝓝[Icc a b] u, dist v u < δ ∧ v ∈ Icc a b :=
        Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u hδ))
          self_mem_nhdsWithin
      filter_upwards [this] with v hv
      exact ⟨key u hu' v hv.2 (by rw [dist_comm]; exact hv.1) n, key v hv.2 u hu' hv.1 n⟩)
    (fun u v w _ _ _ h1 h2 h3 => h2 (h1 h3)) hs hs' h

end HasWinding

end DiscAlgebraHomeomorphisms
