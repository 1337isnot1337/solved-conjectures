import Conjectures.ErdosContinuumLemniscateArea.Saddles
import Conjectures.ErdosContinuumLemniscateArea.Wirtinger
import Conjectures.GrinshpanUnivalentDisk
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Critical points of the distance quotient of a univalent function

Let `f` be injective and analytic on a disc of radius `R > 1`. For a point `ξ` that is not on the
image of the unit circle we study `|f z - ξ|² / (1 - |z|²)²` on the unit disc. Its critical points
other than a zero of `f - ξ` are the solutions of `B z = ξ`, where
`B z = f z + (1 - |z|²) f' z / (2 conj z)`. The sign of the real Jacobian of `B` distinguishes
saddles from minima. The saddle count gives a comparison of the two signs in each fibre of `B`.
-/

open Filter Topology Set Metric
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- `f` is analytic and injective on a disc of radius `R > 1`. -/
structure Univalent (f : ℂ → ℂ) (R : ℝ) : Prop where
  one_lt : 1 < R
  hol : DifferentiableOn ℂ f (ball 0 R)
  inj : InjOn f (ball 0 R)

variable {f : ℂ → ℂ} {R : ℝ}

lemma Univalent.deriv_ne (h : Univalent f R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : deriv f z ≠ 0 :=
  (Grinshpan.Flow.Radial.Loewner.DiskMap.mk h.hol h.inj).regular hz

lemma Univalent.mem (h : Univalent f R) {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ ball (0 : ℂ) R := by
  simpa using hz.trans_lt h.one_lt

lemma Univalent.hasDerivAt (h : Univalent f R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasDerivAt f (deriv f z) z := (h.hol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

lemma Univalent.hol' (h : Univalent f R) : DifferentiableOn ℂ (deriv f) (ball 0 R) :=
  h.hol.deriv isOpen_ball

lemma Univalent.hasDerivAt' (h : Univalent f R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasDerivAt (deriv f) (deriv (deriv f) z) z :=
  (h.hol'.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

/-- The function `1 - |z|²`. -/
def sfun (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2

lemma sfun_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < sfun z := by
  have := norm_nonneg z
  unfold sfun; nlinarith

lemma hasWirt_sfun (z : ℂ) : HasWirt (fun w => (sfun w : ℂ)) (-conj z) (-z) z := by
  refine (((hasWirt_const 1 z).sub (hasWirt_sq_norm z)).congr (Eventually.of_forall fun w => ?_)
    ).congr_vals (by simp) (by simp)
  simp [sfun]

/-- The map `B`. -/
def Bmap (f : ℂ → ℂ) (z : ℂ) : ℂ := f z + sfun z * deriv f z / (2 * conj z)

/-- The holomorphic derivative of `B`. -/
def Bz (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv f z / 2 + sfun z * deriv (deriv f) z / (2 * conj z)

/-- The antiholomorphic derivative of `B`. -/
def Bzb (f : ℂ → ℂ) (z : ℂ) : ℂ := -deriv f z / (2 * conj z ^ 2)

/-- The real Jacobian of `B`. -/
def Jac (f : ℂ → ℂ) (z : ℂ) : ℝ := ‖Bz f z‖ ^ 2 - ‖Bzb f z‖ ^ 2

lemma sfun_eq (z : ℂ) : (sfun z : ℂ) = 1 - z * conj z := by
  simp [sfun, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma Univalent.hasWirt_B (h : Univalent f R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (h0 : z ≠ 0) :
    HasWirt (Bmap f) (Bz f z) (Bzb f z) z := by
  have hc : conj z ≠ 0 := by simpa using h0
  have h1 := (h.hasDerivAt hz).hasWirt
  have h2 := (h.hasDerivAt' hz).hasWirt
  have h3 := ((hasWirt_conj z).const_mul 2).inv (by simpa using h0)
  have h4 := h1.add (((hasWirt_sfun z).mul h2).mul h3)
  refine (h4.congr (Eventually.of_forall fun w => by simp [Bmap, div_eq_mul_inv])).congr_vals ?_ ?_
  · simp only [Bz]; field_simp; ring
  · simp only [Bzb, sfun_eq]; field_simp; ring

/-- The function whose critical points we count. -/
def quo (f : ℂ → ℂ) (ξ : ℂ) (z : ℂ) : ℝ := ‖f z - ξ‖ ^ 2 / sfun z ^ 2

/-- Half of the gradient of `log quo`. -/
def gradq (f : ℂ → ℂ) (ξ z : ℂ) : ℂ := deriv f z / (f z - ξ) + 2 * conj z / sfun z

section line

variable {ξ p : ℂ}

lemma Univalent.hasWirt_gradq (h : Univalent f R) (hp : ‖p‖ < 1) (hξ : f p ≠ ξ) :
    HasWirt (gradq f ξ) (deriv (deriv f) p / (f p - ξ) - deriv f p ^ 2 / (f p - ξ) ^ 2 +
      2 * conj p ^ 2 / sfun p ^ 2) ((2 / sfun p ^ 2 : ℝ) : ℂ) p := by
  have hz := h.mem hp.le
  have hs : (sfun p : ℂ) ≠ 0 := by exact_mod_cast (sfun_pos hp).ne'
  have hne : f p - ξ ≠ 0 := sub_ne_zero.2 hξ
  have h1 := (h.hasDerivAt' hz).hasWirt.mul
    (((h.hasDerivAt hz).hasWirt.sub (hasWirt_const ξ p)).inv hne)
  have h2 := ((hasWirt_conj p).const_mul 2).mul ((hasWirt_sfun p).inv hs)
  refine ((h1.add h2).congr (Eventually.of_forall fun w => by
    simp [gradq, div_eq_mul_inv])).congr_vals ?_ ?_
  · field_simp; ring
  · push_cast; field_simp; rw [sfun_eq]; ring

/-- The derivative of `log quo` along a line. -/
lemma Univalent.hasDerivAt_log_quo (h : Univalent f R) (hp : ‖p‖ < 1) (hξ : f p ≠ ξ) (v : ℂ) :
    HasDerivAt (fun t : ℝ => Real.log (quo f ξ (p + t * v))) (2 * (v * gradq f ξ p).re) 0 := by
  have hz := h.mem hp.le
  have hs := (sfun_pos hp).ne'
  have hne : f p - ξ ≠ 0 := sub_ne_zero.2 hξ
  have hn : ‖f p - ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hne)
  have hw : HasWirt (fun w => ((Real.log (‖f w - ξ‖ ^ 2) - 2 * Real.log (sfun w) : ℝ) : ℂ))
      (gradq f ξ p) (conj (gradq f ξ p)) p := by
    have h1 := (((h.hasDerivAt hz).hasWirt.sub (hasWirt_const ξ p)).sq_norm).real_comp
      (Real.hasDerivAt_log hn)
    have h2 := ((hasWirt_sfun p).real_comp (Real.hasDerivAt_log hs)).const_mul 2
    have hs' : (sfun p : ℂ) ≠ 0 := by exact_mod_cast hs
    have hcn : conj (f p - ξ) ≠ 0 := (map_ne_zero _).2 hne
    have hcn' : conj (f p) - conj ξ ≠ 0 := by simpa using hcn
    have hnn : ((‖f p - ξ‖ ^ 2 : ℝ) : ℂ) = (f p - ξ) * conj (f p - ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    refine ((h1.sub h2).congr (Eventually.of_forall fun w => by push_cast; rfl)).congr_vals ?_ ?_
    · rw [Complex.ofReal_inv, Complex.ofReal_inv, hnn]
      simp only [gradq, map_sub, sub_zero, map_zero, mul_zero, add_zero]
      field_simp; ring
    · rw [Complex.ofReal_inv, Complex.ofReal_inv, hnn]
      simp only [gradq, map_sub, sub_zero, zero_mul, zero_add, map_add, map_div₀,
        map_mul, Complex.conj_conj, Complex.conj_ofReal, map_ofNat]
      field_simp; ring
  have hl : HasDerivAt (fun t : ℝ => p + t * v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add p
  have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (show HasFDerivAt _ _ p from hw) hl (by simp))
  have h4 : ∀ᶠ t : ℝ in 𝓝 0, Real.log (quo f ξ (p + t * v)) =
      Real.log (‖f (p + t * v) - ξ‖ ^ 2) - 2 * Real.log (sfun (p + t * v)) := by
    have hc : ContinuousAt (fun t : ℝ => p + t * v) 0 := by fun_prop
    have e0 : p + ((0 : ℝ) : ℂ) * v = p := by simp
    have hcf : ContinuousAt (fun t : ℝ => f (p + t * v) - ξ) 0 :=
      (ContinuousAt.comp_of_eq (h.hasDerivAt hz).continuousAt hc e0).sub continuousAt_const
    have h5 : ∀ᶠ t : ℝ in 𝓝 0, f (p + t * v) - ξ ≠ 0 := hcf.eventually_ne (by simpa using hne)
    have h6 : ∀ᶠ t : ℝ in 𝓝 0, ‖p + t * v‖ < 1 :=
      hc.norm.eventually_lt continuousAt_const (by simpa using hp)
    filter_upwards [h5, h6] with t h5 h6
    rw [quo, Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.2 h5)) (pow_ne_zero _ (sfun_pos h6).ne'),
      Real.log_pow (sfun _)]
    norm_num
  have h5 : HasDerivAt (fun t : ℝ => Real.log (‖f (p + t * v) - ξ‖ ^ 2) -
      2 * Real.log (sfun (p + t * v)))
      (Complex.reCLM (wirt (gradq f ξ p) (conj (gradq f ξ p)) v)) 0 := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h3
  refine (h5.congr_of_eventuallyEq h4).congr_deriv ?_
  simp; ring

/-- A strict form of the second derivative test. -/
lemma eventually_lt_of_deriv2 {φ φ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in 𝓝 0, HasDerivAt φ (φ' t) t) (h0 : φ' 0 = 0) (h' : HasDerivAt φ' c 0) :
    ∀ᶠ t in 𝓝[≠] 0, φ 0 < φ t := by
  let ψ : ℝ → ℝ := fun t => φ t - c / 4 * t ^ 2
  have hψ : ∀ᶠ t in 𝓝 0, HasDerivAt ψ (φ' t - c / 2 * t) t := by
    filter_upwards [h] with t ht
    refine (ht.sub (((hasDerivAt_id t).pow 2).const_mul (c / 4))).congr_deriv ?_
    simp; ring
  have hd : deriv ψ =ᶠ[𝓝 0] fun t => φ' t - c / 2 * t := hψ.mono fun t ht => ht.deriv
  have hdd : deriv (deriv ψ) 0 = c / 2 := by
    rw [hd.deriv_eq]
    refine ((h'.sub ((hasDerivAt_id (0 : ℝ)).const_mul (c / 2))).congr_deriv ?_).deriv
    ring
  have hmin : IsLocalMin ψ 0 := isLocalMin_of_deriv_deriv_pos (by rw [hdd]; positivity)
    (by rw [hd.eq_of_nhds, h0]; simp) hψ.self_of_nhds.continuousAt
  filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin] with t ht ht0
  have h1 : 0 < c / 4 * t ^ 2 := by have : t ≠ 0 := ht0; positivity
  simp only [ψ] at ht
  linarith

/-- The behaviour of `quo` along lines at a critical point. -/
lemma Univalent.second_order (h : Univalent f R) (hp : ‖p‖ < 1) (hξ : f p ≠ ξ)
    (hg : gradq f ξ p = 0) {α : ℂ} (hα : α = deriv (deriv f) p / (f p - ξ) -
      deriv f p ^ 2 / (f p - ξ) ^ 2 + 2 * conj p ^ 2 / sfun p ^ 2) (v : ℂ) :
    (0 < (α * v ^ 2).re + 2 / sfun p ^ 2 * ‖v‖ ^ 2 →
      ∀ᶠ t : ℝ in 𝓝[≠] 0, quo f ξ p < quo f ξ (p + t * v)) ∧
    ((α * v ^ 2).re + 2 / sfun p ^ 2 * ‖v‖ ^ 2 < 0 →
      ∀ᶠ t : ℝ in 𝓝[≠] 0, quo f ξ (p + t * v) < quo f ξ p) := by
  have hz := h.mem hp.le
  let c : ℝ := 2 * ((α * v ^ 2).re + 2 / sfun p ^ 2 * ‖v‖ ^ 2)
  let φ : ℝ → ℝ := fun t => Real.log (quo f ξ (p + t * v))
  let φ' : ℝ → ℝ := fun t => 2 * (v * gradq f ξ (p + t * v)).re
  have hc : ContinuousAt (fun t : ℝ => p + t * v) 0 := by fun_prop
  have e0 : p + ((0 : ℝ) : ℂ) * v = p := by simp
  have h5 : ∀ᶠ t : ℝ in 𝓝 0, f (p + t * v) ≠ ξ :=
    (ContinuousAt.comp_of_eq (h.hasDerivAt hz).continuousAt hc e0).eventually_ne
      (by simpa using hξ)
  have h6 : ∀ᶠ t : ℝ in 𝓝 0, ‖p + t * v‖ < 1 :=
    hc.norm.eventually_lt continuousAt_const (by simpa using hp)
  have h1 : ∀ᶠ t in 𝓝 0, HasDerivAt φ (φ' t) t := by
    filter_upwards [h5, h6] with t h5 h6
    have := h.hasDerivAt_log_quo h6 h5 v
    have h7 := HasDerivAt.comp_sub_const (x := t) (a := t) (by rwa [sub_self])
    refine h7.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [φ]
    congr 2
    push_cast; ring
  have h2 : φ' 0 = 0 := by simp only [φ', e0, hg]; simp
  have hl : HasDerivAt (fun t : ℝ => p + t * v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add p
  have h3 : HasDerivAt φ' c 0 := by
    have h4 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (show HasFDerivAt _ _ p from h.hasWirt_gradq hp hξ) hl (by simp)
    have h7 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h4.const_mul v)).const_mul 2
    refine (show HasDerivAt φ' _ 0 from h7).congr_deriv ?_
    rw [← hα, wirt_apply]
    have : v * (α * v + ((2 / sfun p ^ 2 : ℝ) : ℂ) * conj v) =
        α * v ^ 2 + ((2 / sfun p ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul _ (‖v‖ ^ 2), ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
    rw [this, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re]
  have hpos : ∀ x, ‖x‖ < 1 → f x ≠ ξ → 0 < quo f ξ x := fun x hx hf =>
    div_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hf)) 2) (pow_pos (sfun_pos hx) 2)
  constructor
  · intro hQ
    filter_upwards [eventually_lt_of_deriv2 (by simp only [c]; linarith) h1 h2 h3,
      nhdsWithin_le_nhds h5, nhdsWithin_le_nhds h6] with t h7 h5 h6
    simp only [φ, e0] at h7
    exact (Real.log_lt_log_iff (hpos _ hp hξ) (hpos _ h6 h5)).1 h7
  · intro hQ
    filter_upwards [eventually_lt_of_deriv2 (φ := fun t => -φ t) (φ' := fun t => -φ' t) (c := -c)
      (by simp only [c]; linarith) (h1.mono fun t ht => ht.neg) (by simp [h2]) h3.neg,
      nhdsWithin_le_nhds h5, nhdsWithin_le_nhds h6] with t h7 h5 h6
    simp only [φ, e0, neg_lt_neg_iff] at h7
    exact (Real.log_lt_log_iff (hpos _ h6 h5) (hpos _ hp hξ)).1 h7

/-- A vector of length one that makes the quadratic term positive. -/
lemma exists_unit (α : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ α * u ^ 2 = ‖α‖ := by
  by_cases hα : α = 0
  · exact ⟨1, by simp, by simp [hα]⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (‖α‖ / α : ℂ) (n := 2) two_pos
  have hn : ‖α‖ ≠ 0 := norm_ne_zero_iff.2 hα
  refine ⟨u, ?_, by rw [hu]; field_simp⟩
  have : ‖u‖ ^ 2 = 1 := by rw [← norm_pow, hu]; simp [hn]
  nlinarith [norm_nonneg u]

/-- A local extremum is a zero of the gradient. -/
lemma Univalent.gradq_eq_zero (h : Univalent f R) (hp : ‖p‖ < 1) (hξ : f p ≠ ξ)
    (hm : IsLocalMin (quo f ξ) p ∨ IsLocalMax (quo f ξ) p) : gradq f ξ p = 0 := by
  set v := conj (gradq f ξ p) with hv
  have hd := h.hasDerivAt_log_quo hp hξ v
  have hc : ContinuousAt (fun t : ℝ => p + t * v) 0 := by fun_prop
  have e0 : p + ((0 : ℝ) : ℂ) * v = p := by simp
  have ht : Tendsto (fun t : ℝ => p + t * v) (𝓝 0) (𝓝 p) := by simpa [ContinuousAt] using hc
  have h5 : ∀ᶠ t : ℝ in 𝓝 0, f (p + t * v) ≠ ξ :=
    (ContinuousAt.comp_of_eq (h.hasDerivAt (h.mem hp.le)).continuousAt hc e0).eventually_ne
      (by simpa using hξ)
  have h6 : ∀ᶠ t : ℝ in 𝓝 0, ‖p + t * v‖ < 1 :=
    hc.norm.eventually_lt continuousAt_const (by simpa using hp)
  have hpos : ∀ x, ‖x‖ < 1 → f x ≠ ξ → 0 < quo f ξ x := fun x hx hf =>
    div_pos (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hf)) 2) (pow_pos (sfun_pos hx) 2)
  have h0 : 2 * (v * gradq f ξ p).re = 0 := by
    rcases hm with hm | hm
    · refine IsLocalMin.hasDerivAt_eq_zero (a := (0 : ℝ)) ?_ hd
      filter_upwards [ht.eventually hm] with t h1
      rw [e0]
      exact Real.log_le_log (hpos _ hp hξ) h1
    · refine IsLocalMax.hasDerivAt_eq_zero (a := (0 : ℝ)) ?_ hd
      filter_upwards [ht.eventually hm, h5, h6] with t h1 h5 h6
      rw [e0]
      exact Real.log_le_log (hpos _ h6 h5) h1
  have h1 : (v * gradq f ξ p).re = ‖gradq f ξ p‖ ^ 2 := by
    rw [hv, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1] at h0
  simpa using h0

end line

section fibre

variable {ξ p : ℂ}

/-- `quo` has no local maximum. -/
lemma Univalent.not_isLocalMax (h : Univalent f R) (hp : ‖p‖ < 1) : ¬ IsLocalMax (quo f ξ) p := by
  intro hm
  by_cases hξ : f p = ξ
  · have h0 : quo f ξ p = 0 := by simp [quo, hξ]
    have h1 : ∀ᶠ z in 𝓝 p, z = p := by
      filter_upwards [hm, continuous_norm.continuousAt.eventually_lt continuousAt_const hp]
        with z hz hz1
      rw [h0] at hz
      have h2 : quo f ξ z = 0 := le_antisymm hz (by unfold quo; positivity)
      rw [quo, div_eq_zero_iff] at h2
      have h3 : ‖f z - ξ‖ = 0 := by
        rcases h2 with h2 | h2
        · exact pow_eq_zero_iff two_ne_zero |>.1 h2
        · exact absurd h2 (pow_pos (sfun_pos hz1) 2).ne'
      exact h.inj (h.mem hz1.le) (h.mem hp.le)
        ((sub_eq_zero.1 (norm_eq_zero.1 h3)).trans hξ.symm)
    have h2 := (h1.filter_mono (nhdsWithin_le_nhds (s := {p}ᶜ))).and self_mem_nhdsWithin
    obtain ⟨z, h3, h4⟩ := h2.exists
    exact h4 h3
  · have hg := h.gradq_eq_zero hp hξ (Or.inr hm)
    obtain ⟨u, hu, hα⟩ := exists_unit (deriv (deriv f) p / (f p - ξ) -
      deriv f p ^ 2 / (f p - ξ) ^ 2 + 2 * conj p ^ 2 / sfun p ^ 2)
    have h1 := (h.second_order hp hξ hg rfl u).1 (by
      rw [hα, hu, Complex.ofReal_re]
      have := sfun_pos hp
      positivity)
    have ht : Tendsto (fun t : ℝ => p + t * u) (𝓝[≠] 0) (𝓝 p) := by
      have hc : ContinuousAt (fun t : ℝ => p + t * u) 0 := by fun_prop
      have : Tendsto (fun t : ℝ => p + t * u) (𝓝 0) (𝓝 p) := by simpa [ContinuousAt] using hc
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h2, h3⟩ := (h1.and (ht.eventually hm)).exists
    exact absurd h3 (not_le.2 h2)

/-- The critical points are the solutions of `B z = ξ`. -/
lemma Univalent.gradq_eq_zero_iff (h : Univalent f R) (hp : ‖p‖ < 1) (hξ : f p ≠ ξ) :
    gradq f ξ p = 0 ↔ p ≠ 0 ∧ Bmap f p = ξ := by
  have hne : f p - ξ ≠ 0 := sub_ne_zero.2 hξ
  have hs : (sfun p : ℂ) ≠ 0 := by exact_mod_cast (sfun_pos hp).ne'
  have hd := h.deriv_ne (h.mem hp.le)
  by_cases h0 : p = 0
  · subst h0
    simp [gradq, hd, hne]
  · have hc : conj p ≠ 0 := by simpa using h0
    simp only [gradq, Bmap, ne_eq, h0, not_false_eq_true, true_and]
    constructor
    · intro h1
      field_simp at h1 ⊢
      linear_combination h1
    · intro h1
      field_simp at h1 ⊢
      linear_combination h1

lemma Univalent.fibre_ne (h : Univalent f R) (hp : ‖p‖ < 1) (h0 : p ≠ 0) (hB : Bmap f p = ξ) :
    f p ≠ ξ := by
  have hs : (sfun p : ℂ) ≠ 0 := by exact_mod_cast (sfun_pos hp).ne'
  have hd := h.deriv_ne (h.mem hp.le)
  have hc : conj p ≠ 0 := by simpa using h0
  intro h1
  rw [Bmap, h1, add_eq_left] at hB
  have : (sfun p : ℂ) * deriv f p / (2 * conj p) ≠ 0 :=
    div_ne_zero (mul_ne_zero hs hd) (mul_ne_zero two_ne_zero hc)
  exact this hB

/-- A solution with positive Jacobian is a saddle. -/
lemma Univalent.isSaddle (h : Univalent f R) (hp : ‖p‖ < 1) (h0 : p ≠ 0) (hB : Bmap f p = ξ)
    (hJ : 0 < Jac f p) : IsSaddle (quo f ξ) p := by
  have hξ := h.fibre_ne hp h0 hB
  have hg := (h.gradq_eq_zero_iff hp hξ).2 ⟨h0, hB⟩
  have hs := sfun_pos hp
  have hsC : (sfun p : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd := h.deriv_ne (h.mem hp.le)
  have hc : conj p ≠ 0 := by simpa using h0
  set α := deriv (deriv f) p / (f p - ξ) - deriv f p ^ 2 / (f p - ξ) ^ 2 +
    2 * conj p ^ 2 / sfun p ^ 2 with hα
  have hfx : f p - ξ = -(sfun p * deriv f p / (2 * conj p)) := by
    rw [← hB, Bmap]; ring
  have hαB : α * (deriv f p * sfun p) = -(4 * conj p ^ 2 / sfun p) * Bz f p := by
    rw [hα, hfx, Bz]; field_simp; ring
  have hbB : ((2 / sfun p ^ 2 : ℝ) : ℂ) * (deriv f p * sfun p) =
      -(4 * conj p ^ 2 / sfun p) * Bzb f p := by
    rw [Bzb]; push_cast; field_simp; ring
  have hlt : 2 / sfun p ^ 2 < ‖α‖ := by
    have h1 : ‖Bzb f p‖ < ‖Bz f p‖ := by
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      have := hJ; unfold Jac at this; linarith
    have h2 := congrArg norm hαB
    have h3 := congrArg norm hbB
    rw [norm_mul, norm_mul _ (Bz f p)] at h2
    rw [norm_mul, norm_mul _ (Bzb f p), Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
    have h4 : 0 < ‖deriv f p * (sfun p : ℂ)‖ := norm_pos_iff.2 (mul_ne_zero hd hsC)
    have h5 : 0 < ‖-(4 * conj p ^ 2 / (sfun p : ℂ))‖ := norm_pos_iff.2 (by simp [hc, hsC])
    have h6 := mul_lt_mul_of_pos_left h1 h5
    rw [← h2, ← h3] at h6
    exact lt_of_mul_lt_mul_right h6 h4.le
  obtain ⟨u, hu, hαu⟩ := exists_unit α
  refine ⟨Complex.I * u, u, ?_, ?_, ?_⟩
  · rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  · refine (h.second_order hp hξ hg hα (Complex.I * u)).2 ?_
    rw [mul_pow, Complex.I_sq, mul_left_comm, hαu, norm_mul, Complex.norm_I, hu]
    simp; linarith
  · refine (h.second_order hp hξ hg hα u).1 ?_
    rw [hαu, hu, Complex.ofReal_re]; positivity

/-- The quantity `|z| / |f' z|`. -/
def Tfun (f : ℂ → ℂ) (z : ℂ) : ℝ := ‖z‖ / ‖deriv f z‖

/-- At a critical point the value of `quo` is `1 / (4 T²)`. -/
lemma Univalent.quo_lt_iff (h : Univalent f R) (hp : ‖p‖ < 1) (h0 : p ≠ 0) (hB : Bmap f p = ξ)
    {t : ℝ} (ht : 0 < t) : quo f ξ p < 1 / (4 * t ^ 2) ↔ t < Tfun f p := by
  have hs := sfun_pos hp
  have hd : 0 < ‖deriv f p‖ := norm_pos_iff.2 (h.deriv_ne (h.mem hp.le))
  have hc : 0 < ‖p‖ := norm_pos_iff.2 h0
  have hfx : f p - ξ = -(sfun p * deriv f p / (2 * conj p)) := by
    rw [← hB, Bmap]; ring
  have hq : quo f ξ p = 1 / (4 * Tfun f p ^ 2) := by
    rw [quo, hfx, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Complex.norm_conj, Tfun]
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  have hT : 0 < Tfun f p := div_pos hc hd
  rw [hq, one_div_lt_one_div (by positivity) (by positivity)]
  constructor
  · intro h1; exact lt_of_pow_lt_pow_left₀ 2 hT.le (by linarith)
  · intro h1; have := pow_lt_pow_left₀ h1 ht.le two_ne_zero; linarith

lemma Univalent.continuousOn_quo (h : Univalent f R) : ContinuousOn (quo f ξ) (ball 0 1) := by
  refine ContinuousOn.div ?_ (by unfold sfun; fun_prop) fun z hz =>
    pow_ne_zero _ (sfun_pos (by simpa using hz)).ne'
  exact ((h.hol.continuousOn.mono (ball_subset_ball h.one_lt.le)).sub continuousOn_const).norm.pow 2

lemma Univalent.isCompact_quo (h : Univalent f R) (hξ : ξ ∉ f '' sphere 0 1) (M : ℝ) :
    IsCompact {z ∈ ball (0 : ℂ) 1 | quo f ξ z ≤ M} := by
  have hcf : ContinuousOn f (closedBall 0 1) :=
    h.hol.continuousOn.mono fun z hz => h.mem (by simpa using hz)
  have hs : Continuous sfun := by unfold sfun; fun_prop
  have h1 : {z ∈ ball (0 : ℂ) 1 | quo f ξ z ≤ M} =
      closedBall 0 1 ∩ (fun z => ‖f z - ξ‖ ^ 2 - M * sfun z ^ 2) ⁻¹' Iic 0 := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨ball_subset_closedBall h1, ?_⟩
      rwa [quo, div_le_iff₀ (pow_pos (sfun_pos (by simpa using h1)) 2)] at h2
    · rintro ⟨h1, h2⟩
      have hz : ‖z‖ < 1 := by
        refine lt_of_le_of_ne (by simpa using h1) fun h3 => hξ ⟨z, by simpa using h3, ?_⟩
        have : sfun z = 0 := by simp [sfun, h3]
        rw [this] at h2
        have h4 : ‖f z - ξ‖ ^ 2 = 0 := le_antisymm (by simpa using h2) (by positivity)
        simpa [sub_eq_zero] using h4
      refine ⟨by simpa using hz, ?_⟩
      rwa [quo, div_le_iff₀ (pow_pos (sfun_pos hz) 2)]
  rw [h1]
  refine (isCompact_closedBall _ _).of_isClosed_subset ?_ inter_subset_left
  refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_closedBall isClosed_Iic
  exact ((hcf.sub continuousOn_const).norm.pow 2).sub (by fun_prop)

/-- The part of the disc with `T > t`. -/
def region (f : ℂ → ℂ) (t : ℝ) : Set ℂ := {z ∈ ball (0 : ℂ) 1 | z ≠ 0 ∧ t < Tfun f z}

/-- **Comparison in one fibre.** Outside the exceptional values, `B` has no more preimages with
positive Jacobian than with negative Jacobian in the set `T > t`. -/
theorem Univalent.fibre_card_le (h : Univalent f R) (hξ : ξ ∉ f '' sphere 0 1) {t : ℝ} (ht : 0 < t)
    (hreg : ∀ z ∈ region f t, Bmap f z = ξ → Jac f z ≠ 0) {S N : Finset ℂ}
    (hS : ∀ z ∈ S, z ∈ region f t ∧ 0 < Jac f z ∧ Bmap f z = ξ)
    (hN : ∀ z ∈ region f t, Jac f z < 0 → Bmap f z = ξ → z ∈ N) : S.card ≤ N.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨P, hP, hP1⟩ : ∃ P : Finset ℂ, (∀ z ∈ ball (0 : ℂ) 1, f z = ξ → z ∈ P) ∧ P.card ≤ 1 := by
    by_cases hex : ∃ z ∈ ball (0 : ℂ) 1, f z = ξ
    · obtain ⟨z, hz, hfz⟩ := hex
      refine ⟨{z}, fun y hy hfy => ?_, by simp⟩
      rw [Finset.mem_singleton]
      exact h.inj (h.mem (mem_ball_zero_iff.1 hy).le) (h.mem (mem_ball_zero_iff.1 hz).le) (hfy.trans hfz.symm)
    · push Not at hex
      exact ⟨∅, fun z hz hfz => absurd hfz (hex z hz), by simp⟩
  have key := card_saddles_lt (w := quo f ξ) (h := 1 / (4 * t ^ 2)) (S := S) (M := N ∪ P)
    h.continuousOn_quo (h.isCompact_quo hξ) (fun z hz => h.not_isLocalMax (by simpa using hz))
    (fun p hp => ?_) (fun z hz hzt hmin => ?_) hne
  · have := Finset.card_union_le N P
    omega
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hS p hp
    have h1' : ‖p‖ < 1 := by simpa using h1
    exact ⟨h1, (h.quo_lt_iff h1' h2 h5 ht).2 h3, h.isSaddle h1' h2 h5 h4⟩
  · have hz' : ‖z‖ < 1 := by simpa using hz
    rw [Finset.mem_union]
    by_cases hfz : f z = ξ
    · exact Or.inr (hP z hz hfz)
    · obtain ⟨h0, hB⟩ := (h.gradq_eq_zero_iff hz' hfz).1 (h.gradq_eq_zero hz' hfz (Or.inl hmin))
      have hreg' : z ∈ region f t := ⟨hz, h0, (h.quo_lt_iff hz' h0 hB ht).1 hzt⟩
      refine Or.inl (hN z hreg' ?_ hB)
      refine lt_of_le_of_ne (not_lt.1 fun hJ => ?_) (hreg z hreg' hB)
      obtain ⟨v, -, -, hv, -⟩ := h.isSaddle hz' h0 hB hJ
      have htt : Tendsto (fun t : ℝ => z + t * v) (𝓝[≠] 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + t * v) 0 := by fun_prop
        have : Tendsto (fun t : ℝ => z + t * v) (𝓝 0) (𝓝 z) := by simpa [ContinuousAt] using hc
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨x, h2, h3⟩ := (hv.and (htt.eventually hmin)).exists
      exact absurd h3 (not_le.2 h2)

end fibre

end

end ErdosContinuumLemniscateArea
