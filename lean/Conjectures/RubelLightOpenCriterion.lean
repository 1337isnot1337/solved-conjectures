import Conjectures.RubelLightOpenCriterion.HarmonicAnalytic
import Conjectures.RubelLightOpenCriterion.Obstruction

/-!
# Rubel's light open criterion is not sufficient in dimension at least three

L. A. Rubel asked (Problem 3.20 in Hayman and Lingham, *Research Problems in Function Theory*)
whether a continuous real function `u` on `ℝⁿ` is harmonic after a homeomorphism of `ℝⁿ` if and only
if `u` is the first component of a light open mapping of `ℝⁿ` into `ℝⁿ`.

Let `φ s = exp (-1 / s ^ 2) * sin (1 / s)` for `s ≠ 0` and `φ 0 = 0`. For `n ≥ 3` the mapping

`U x = (x₁ ^ 2 - x₂ ^ 2 + φ x₃, 2 * x₁ * x₂, x₃, …, x_n)`

is smooth, open and onto, and every point has at most two preimages. After a homeomorphism of any
neighbourhood of the origin onto an open set, its first component is not equal to a real analytic
function, and hence not to a harmonic function.

## The proof

The written proof compares small loops in the zero set of `u` with the local contractibility of
analytic sets, a theorem of Łojasiewicz. The formal proof uses a different invariant and assumes no
unproved theorem.

* `Weierstrass`: the Weierstrass division theorem for real analytic functions.
* `Extension`: extension of derivations in characteristic zero.
* `Critical`: a real analytic function `v` has the value `v q` at all critical points close to `q`.
* `Flat`, `Mapping`: the function `φ` and the mapping `U`.
* `Obstruction`: at a local maximum `s` of `φ` with `φ s > 0`, the set `u > φ s` is split by the
  hyperplane `x₁ = 0` close to the point `(0, 0, s, 0, …, 0)`. So the image of this point is a
  critical point of `v` with the value `φ s ≠ 0`. Such points accumulate at the origin.
* `Harmonic`, `HarmonicAnalytic`: harmonic functions are real analytic in dimension at least three.
-/

open Set Topology InnerProductSpace
open scoped ContDiff

namespace RubelLightOpenCriterion

/-- **Theorem.** For `n ≥ 3` the mapping `U` is smooth, open and onto, every point has at most two
preimages, `U` is light, and its first component is `u`. For every neighbourhood `W` of the origin
there are no homeomorphism `h` of `W` onto an open set `W'` and real analytic function `v` on `W'`
with `u = v ∘ h` on `W`. -/
theorem rubel_light_open_theorem {n : ℕ} (hn : 3 ≤ n) :
    (ContDiff ℝ ∞ (rubelMap hn) ∧ IsOpenMap (rubelMap hn) ∧ Function.Surjective (rubelMap hn) ∧
      (∀ y, (rubelMap hn ⁻¹' {y}).encard ≤ 2) ∧ IsLight (rubelMap hn) ∧
      ∀ x, rubelMap hn x ⟨0, by omega⟩ = rubelFun hn x) ∧
    ∀ W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ¬ ∃ (W' : Set (EuclideanSpace ℝ (Fin n))) (h : W ≃ₜ W') (v : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen W' ∧ AnalyticOnNhd ℝ v W' ∧ ∀ x : W, rubelFun hn x = v (h x) :=
  ⟨⟨contDiff_rubelMap hn, isOpenMap_rubelMap hn, surjective_rubelMap hn, encard_fibre_rubelMap hn,
    isLight_rubelMap hn, rubelMap_zero hn⟩, fun _ hW ↦ not_analytic_after_homeomorph hn hW⟩

/-- Near the origin `u` is not homeomorphic to any harmonic function. -/
theorem not_harmonic_after_local_homeomorph {n : ℕ} (hn : 3 ≤ n)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : W ∈ 𝓝 0) :
    ¬ ∃ (W' : Set (EuclideanSpace ℝ (Fin n))) (h : W ≃ₜ W') (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen W' ∧ HarmonicOnNhd v W' ∧ ∀ x : W, rubelFun hn x = v (h x) := by
  rintro ⟨W', h, v, hW', hv, huv⟩
  exact not_analytic_after_homeomorph hn hW
    ⟨W', h, v, hW', fun x hx ↦ analyticAt_of_harmonicAt (by simpa using hn) (hv x hx), huv⟩

/-- There is no homeomorphism `ψ` of an open set `Ω` onto `ℝⁿ` for which `u ∘ ψ` is harmonic
in `Ω`. -/
theorem not_harmonic_from_domain {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : Ω ≃ₜ EuclideanSpace ℝ (Fin n))
      (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen Ω ∧ HarmonicOnNhd v Ω ∧ ∀ x : Ω, v x = rubelFun hn (ψ x) := by
  rintro ⟨Ω, ψ, v, hΩ, hv, huv⟩
  refine not_harmonic_after_local_homeomorph hn Filter.univ_mem
    ⟨Ω, (Homeomorph.Set.univ _).trans ψ.symm, v, hΩ, hv, fun x ↦ ?_⟩
  rw [huv]
  simp

/-- There is no homeomorphism `ψ` of `ℝⁿ` for which `u ∘ ψ` is harmonic. -/
theorem not_harmonic_after_homeomorph {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      HarmonicOnNhd (rubelFun hn ∘ ψ) univ := by
  rintro ⟨ψ, hψ⟩
  exact not_harmonic_from_domain hn
    ⟨univ, (Homeomorph.Set.univ _).trans ψ, rubelFun hn ∘ ψ, isOpen_univ, hψ, fun _ ↦ rfl⟩

/-- **Rubel's criterion is not sufficient** for any `n ≥ 3`: not every continuous function that is
the first component of a continuous light open mapping of `ℝⁿ` into `ℝⁿ` is harmonic after a
homeomorphism of `ℝⁿ`. -/
theorem rubel_criterion_not_sufficient {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, Continuous u →
      (∃ U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Continuous U ∧ IsOpenMap U ∧ IsLight U ∧ ∀ x, U x ⟨0, by omega⟩ = u x) →
      ∃ ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
        HarmonicOnNhd (u ∘ ψ) univ := fun h ↦
  not_harmonic_after_homeomorph hn (h _ (contDiff_rubelFun hn).continuous
    ⟨rubelMap hn, (contDiff_rubelMap hn).continuous, isOpenMap_rubelMap hn, isLight_rubelMap hn,
      rubelMap_zero hn⟩)

/-- A constant function is not a component of an open mapping. -/
theorem component_not_const {X : Type*} [TopologicalSpace X] [Nonempty X] {n : ℕ}
    {U : X → EuclideanSpace ℝ (Fin n)} (hU : IsOpenMap U) (i : Fin n) (c : ℝ) :
    ¬ ∀ x, U x i = c := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : range U ∈ 𝓝 (U x) := hU.isOpen_range.mem_nhds (mem_range_self x)
  have h2 : Continuous fun t : ℝ ↦ U x + EuclideanSpace.single i t :=
    continuous_const.add (continuous_euclideanSingle i)
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), U x + EuclideanSpace.single i t ∈ range U := by
    have h := h2.tendsto 0
    rw [show U x + EuclideanSpace.single i (0 : ℝ) = U x by simp] at h
    exact h.eventually h1
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  obtain ⟨y, hy⟩ := h4 (ε / 2) (by simp [abs_of_pos hε, hε])
  have h5 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hy
  simp [h] at h5
  exact hε.ne' h5

/-- Every constant function is harmonic, so the criterion is not necessary for constant
functions. -/
theorem criterion_not_necessary_for_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    HarmonicOnNhd (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) univ ∧
      ¬ ∃ U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsOpenMap U ∧ ∀ x, U x ⟨0, hn⟩ = c :=
  ⟨fun _ _ ↦ harmonicAt_const c, fun ⟨_, hU, h⟩ ↦ component_not_const hU _ c h⟩

end RubelLightOpenCriterion
