import Conjectures.ConstantinescuSewing.EndType
import Conjectures.ConstantinescuSewing.Structure

/-!
# Sewing functions of every conformal type are uniformly dense

Let `α` be an increasing homeomorphism of `(0, ∞)` onto `(α(0), ∞)` with `α(0) ≥ 0`, let `ε` be a
positive continuous function on `(0, ∞)` and let `1 < ρ ≤ ∞`. We prove that there is a sewing
function `β` with `|β - α| < ε` whose sewn surface `X_β` is conformally equivalent to the annulus
`{1 < |z| < ρ}`, such that the end `∞` corresponds to `|z| → ρ`. This answers a question of
C. Constantinescu (Problem 6.63 in Hayman and Lingham, *Research Problems in Function Theory*) in
the negative: for no hyperbolic sewing function `α` are all sewing functions uniformly close to `α`
hyperbolic.

* `dense_sewing` is Theorem 1 of the written proof.
* `not_hyperbolic_stable` is the negative answer to the question, for every hyperbolic `α`.
* `not_parabolic_stable` is the corresponding statement for parabolic functions.
* `exists_hyperbolic` and `exists_parabolic` show that both classes are not empty.

All results about conformal maps that the proof needs and that are not in Mathlib (the Riemann
mapping theorem, the boundary extension for the domains that occur, the comparison of boundary
values) are proved in the submodules. The definitions are in
`Conjectures.ConstantinescuSewing.Surface`.
-/

open Set Filter Topology Complex
open scoped ENNReal

namespace ConstantinescuSewing

/-- **Theorem 1.** For every sewing function `α`, every positive continuous `ε` and every outer
radius `1 < ρ ≤ ∞` there is a sewing function `β` with the same value at `0` such that

* `|β x - α x| < ε x` for all `x > 0`;
* `β` is real analytic with positive derivative outside a set that has only finitely many points in
  every interval `[m, M]` with `m > 0`;
* `β` defines a conformal sewing, the conformal structure of `X_β` is unique, and `X_β` is
  conformally equivalent to `{1 < |z| < ρ}`, where `Re z → ∞` in the half-strip corresponds to
  `|z| → ρ`. -/
theorem dense_sewing (α : SewingFunction) (ε : ℝ → ℝ) (hε : ContinuousOn ε (Ioi 0))
    (hpos : ∀ x, 0 < x → 0 < ε x) (ρ : ℝ≥0∞) (hρ : 1 < ρ) :
    ∃ β : SewingFunction, β.start = α.start ∧
      (∀ x, 0 < x → |β x - α x| < ε x) ∧
      (∃ V ⊆ Ioi (0 : ℝ), (∀ m M : ℝ, 0 < m → (V ∩ Icc m M).Finite) ∧
        ∀ x, 0 < x → x ∉ V → AnalyticAt ℝ β x ∧ 0 < deriv β x) ∧
      DefinesSewing β ∧ (∀ s s' : ConformalStructure β, s.Same s') ∧
      ∀ s : ConformalStructure β, ∃ Ψ J, s.ConformalMap univ (annulus 1 ρ) Ψ J ∧
        comap (fun z => ‖Ψ (emb β z)‖ₑ) (𝓝 ρ) ⊓ 𝓟 Hs = comap re atTop ⊓ 𝓟 Hs ∧
        endFilter β = comap (fun x => ‖Ψ x‖ₑ) (𝓝 ρ) := by
  obtain ⟨c, hc, hcρ⟩ := exists_param hρ
  obtain ⟨β, g, V, h0, h1, h2, h3, h4, h5, h6⟩ := exists_sewing hc α hε hpos
  have he := h5.endFilter_eq hcρ
  refine ⟨β, h0, h1, ⟨V, h2, h3, h4⟩, h5.definesSewing hcρ, fun s => h5.same hcρ s h3 h6, fun s =>
    ⟨h5.map, h5.inv, h5.conformalMap hcρ s h3 h6, ?_, he⟩⟩
  rw [← h5.comap_endFilter, he, comap_comap]; rfl

/-- The function `β` of Theorem 1 has an end with the outer radius `ρ`, for every conformal
structure. -/
theorem dense_endModel (α : SewingFunction) (ε : ℝ → ℝ) (hε : ContinuousOn ε (Ioi 0))
    (hpos : ∀ x, 0 < x → 0 < ε x) (ρ : ℝ≥0∞) (hρ : 1 < ρ) :
    ∃ β : SewingFunction, (∀ x, 0 < x → |β x - α x| < ε x) ∧ DefinesSewing β ∧
      ∀ s : ConformalStructure β, s.EndModel ρ := by
  obtain ⟨β, -, h1, -, h2, -, h3⟩ := dense_sewing α ε hε hpos ρ hρ
  refine ⟨β, h1, h2, fun s => ?_⟩
  obtain ⟨Ψ, J, h4, -, h5⟩ := h3 s
  exact ⟨univ, 1, Ψ, J, hρ, h4, by rw [principal_univ, inf_top_eq, h5]⟩

/-- Close to every sewing function there is a parabolic one that is not hyperbolic. -/
theorem dense_parabolic (α : SewingFunction) (ε : ℝ → ℝ) (hε : ContinuousOn ε (Ioi 0))
    (hpos : ∀ x, 0 < x → 0 < ε x) :
    ∃ β : SewingFunction, (∀ x, 0 < x → |β x - α x| < ε x) ∧ DefinesSewing β ∧
      Parabolic β ∧ ¬ Hyperbolic β := by
  obtain ⟨β, h1, ⟨s⟩, h3⟩ := dense_endModel α ε hε hpos ⊤ ENNReal.one_lt_top
  exact ⟨β, h1, ⟨s⟩, ⟨s, h3 s⟩, fun ⟨s', _, hρ, h4⟩ => s'.not_both hρ h4 (h3 s')⟩

/-- Close to every sewing function there is a hyperbolic one that is not parabolic. -/
theorem dense_hyperbolic (α : SewingFunction) (ε : ℝ → ℝ) (hε : ContinuousOn ε (Ioi 0))
    (hpos : ∀ x, 0 < x → 0 < ε x) :
    ∃ β : SewingFunction, (∀ x, 0 < x → |β x - α x| < ε x) ∧ DefinesSewing β ∧
      Hyperbolic β ∧ ¬ Parabolic β := by
  obtain ⟨β, h1, ⟨s⟩, h3⟩ := dense_endModel α ε hε hpos 2 ENNReal.one_lt_two
  exact ⟨β, h1, ⟨s⟩, ⟨s, 2, ENNReal.ofNat_ne_top, h3 s⟩,
    fun ⟨s', h4⟩ => s'.not_both ENNReal.ofNat_ne_top (h3 s') h4⟩

/-- **The answer to Constantinescu's question is negative for every hyperbolic `α`.** There is no
positive continuous function `ε` such that every `β` that defines a conformal sewing and satisfies
`|β x - α x| < ε x` for all `x > 0` is hyperbolic. -/
theorem not_hyperbolic_stable (α : SewingFunction) (_ : Hyperbolic α) :
    ¬ ∃ ε : ℝ → ℝ, ContinuousOn ε (Ioi 0) ∧ (∀ x, 0 < x → 0 < ε x) ∧
      ∀ β : SewingFunction, DefinesSewing β → (∀ x, 0 < x → |β x - α x| < ε x) →
        Hyperbolic β := by
  rintro ⟨ε, hε, hpos, h⟩
  obtain ⟨β, h1, h2, -, h3⟩ := dense_parabolic α ε hε hpos
  exact h3 (h β h2 h1)

/-- Parabolic functions are not stable either. -/
theorem not_parabolic_stable (α : SewingFunction) (_ : Parabolic α) :
    ¬ ∃ ε : ℝ → ℝ, ContinuousOn ε (Ioi 0) ∧ (∀ x, 0 < x → 0 < ε x) ∧
      ∀ β : SewingFunction, DefinesSewing β → (∀ x, 0 < x → |β x - α x| < ε x) →
        Parabolic β := by
  rintro ⟨ε, hε, hpos, h⟩
  obtain ⟨β, h1, h2, -, h3⟩ := dense_hyperbolic α ε hε hpos
  exact h3 (h β h2 h1)

/-- The identity is a sewing function. -/
def idSewing : SewingFunction where
  toFun := id
  start := 0
  start_nonneg := le_rfl
  strictMonoOn := strictMonoOn_id
  continuousOn := continuousOn_id
  image_eq := image_id _

theorem exists_hyperbolic : ∃ β : SewingFunction, Hyperbolic β := by
  obtain ⟨β, -, -, h, -⟩ := dense_hyperbolic idSewing 1 continuousOn_const fun _ _ => one_pos
  exact ⟨β, h⟩

theorem exists_parabolic : ∃ β : SewingFunction, Parabolic β := by
  obtain ⟨β, -, -, h, -⟩ := dense_parabolic idSewing 1 continuousOn_const fun _ _ => one_pos
  exact ⟨β, h⟩

/-- A surface that is conformally a subset of the plane is a Hausdorff space with a countable
base. So the surfaces of `dense_sewing` are Riemann surfaces in the usual sense, although
`ConformalStructure` does not ask for these two properties. -/
theorem ConformalStructure.ConformalMap.t2_secondCountable {β : SewingFunction}
    {s : ConformalStructure β} {A : Set ℂ} {Ψ : Sewn β → ℂ} {J : ℂ → Sewn β}
    (h : s.ConformalMap univ A Ψ J) : T2Space (Sewn β) ∧ SecondCountableTopology (Sewn β) := by
  let _ := s.charts
  have hc : Continuous Ψ := continuousOn_univ.1 h.holomorphic.continuousOn
  have hJ : ContinuousOn J A := h.holomorphic'.continuousOn
  have hi : Topology.IsInducing Ψ := by
    refine ⟨le_antisymm hc.le_induced ?_⟩
    rw [le_iff_nhds]
    intro x
    rw [nhds_induced]
    intro t ht
    have h1 : J ⁻¹' t ∈ 𝓝[A] (Ψ x) := by
      refine hJ _ (h.mapsTo (mem_univ x)) ?_
      rwa [h.left_inv x (mem_univ x)]
    obtain ⟨v, hv, hv'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    refine ⟨v, hv, fun y hy => ?_⟩
    have := hv' ⟨hy, h.mapsTo (mem_univ y)⟩
    rwa [mem_preimage, h.left_inv y (mem_univ y)] at this
  exact ⟨.of_injective_continuous (fun x y e => by
    rw [← h.left_inv x (mem_univ x), e, h.left_inv y (mem_univ y)]) hc, hi.secondCountableTopology⟩

/-- If the conformal structure of `X_β` is unique, then `β` is not both hyperbolic and
parabolic. -/
theorem not_hyperbolic_and_parabolic {β : SewingFunction}
    (h : ∀ s s' : ConformalStructure β, s.Same s') : ¬ (Hyperbolic β ∧ Parabolic β) :=
  fun ⟨⟨s, _, hρ, h1⟩, ⟨s', h2⟩⟩ => s'.not_both hρ ((h s s').endModel h1) h2

end ConstantinescuSewing
