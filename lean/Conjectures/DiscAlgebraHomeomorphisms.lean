import Conjectures.DiscAlgebraHomeomorphisms.Shapiro
import Conjectures.DiscAlgebraHomeomorphisms.RadialMap
import Conjectures.DiscAlgebraHomeomorphisms.Sufficiency

/-!
# The disc algebra up to homeomorphisms of the circle

`ReparametrizedDiscAlgebra` is the class `Ã` of all functions `f ∘ φ` on the unit circle, where `f`
is in the disc algebra and `φ` is a sense-preserving homeomorphism of the circle.  H. S. Shapiro
asked for a characterisation of `Ã` and conjectured that no function in `Ã` coincides with
`L(e^{iθ}) = ∑_{n ≥ 1} 2^{-n} e^{-i 2^n θ}` on a set of positive measure (Hayman and Lingham,
Problem 8.12).

* `theorem_one`: every continuous function on the circle agrees with a function in `Ã` on a closed
  set of arc length larger than `2π - ε`, without an increase of the supremum.
* `shapiro_conjecture_false`: the case of `L`, with the statement that the set cannot have full
  measure.
* `theorem_two`: the characterisation of `Ã`.  It assumes `StoilowFactorisation`, the published
  factorisation of open light maps of the disc (Stoïlow's theorem with the uniformisation theorem).
  Only the sufficiency of the conditions uses this hypothesis.
* `theorem_two_necessity`: the necessity of the conditions, without any hypothesis from the
  literature.
* `const_mem` and `exists_extension_notMem`: constants belong to `Ã`, and the first condition of
  Theorem 2 cannot be left out.

The theorem of Rudin and Carleson, Fatou's theorem on radial limits and the case of the theorem of
F. and M. Riesz for an arc are proved in the submodules. A maximum-principle argument replaces
Lindelöf's theorem.
-/

open Set MeasureTheory
open scoped Real

namespace DiscAlgebraHomeomorphisms

/-- **Theorem 1.** Let `h` be a continuous function on the circle and `ε > 0`.  There is `g` in `Ã`
with `sup |g| ≤ sup |h|` that equals `h` on a closed set of arc length larger than `2π - ε`. -/
theorem theorem_one {h : Circle → ℂ} (hh : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ReparametrizedDiscAlgebra, (∀ z, ‖g z‖ ≤ ⨆ w, ‖h w‖) ∧
      ∃ C : Set Circle, IsClosed C ∧ ENNReal.ofReal (2 * π - ε) < arcLength C ∧
        ∀ z ∈ C, g z = h z :=
  exists_reparametrized_agreement hh hε

/-- **Shapiro's conjecture is false.** For every `ε > 0` some function in `Ã` equals `L` on a closed
set of arc length larger than `2π - ε`.  But `L` is not in `Ã`, and no function in `Ã` equals `L`
almost everywhere. -/
theorem shapiro_conjecture_false :
    (∀ ε : ℝ, 0 < ε → ∃ g ∈ ReparametrizedDiscAlgebra, ∃ C : Set Circle, IsClosed C ∧
      ENNReal.ofReal (2 * π - ε) < arcLength C ∧ ∀ z ∈ C, g z = shapiroL z) ∧
    shapiroL ∉ ReparametrizedDiscAlgebra ∧
    ∀ g ∈ ReparametrizedDiscAlgebra, ¬ g =ᵐ[arcLength] shapiroL := by
  refine ⟨fun ε hε => ?_, shapiroL_notMem, fun g hg => not_ae_eq_shapiroL hg⟩
  obtain ⟨g, hg, -, h⟩ := theorem_one continuous_shapiroL hε
  exact ⟨g, hg, h⟩

/-- **Theorem 2, necessity.** A nonconstant function in `Ã` is not constant on any arc of positive
length, and it has a continuous extension to the closed disc whose restriction to the open disc is
open, light and sense-preserving. -/
theorem theorem_two_necessity {g : Circle → ℂ} (hnc : ¬ ∃ c, ∀ z, g z = c)
    (hg : g ∈ ReparametrizedDiscAlgebra) : NotConstantOnArcs g ∧ HasOpenLightExtension g :=
  necessity hg hnc

/-- **Theorem 2**, with Stoïlow's factorisation as a hypothesis.  A nonconstant function `g` on the
circle belongs to `Ã` if and only if it is not constant on any arc of positive length and has a
continuous extension to the closed disc whose restriction to the open disc is open, light and
sense-preserving.  Each side implies that `g` is continuous. -/
theorem theorem_two (hSt : StoilowFactorisation) {g : Circle → ℂ} (hnc : ¬ ∃ c, ∀ z, g z = c) :
    g ∈ ReparametrizedDiscAlgebra ↔ NotConstantOnArcs g ∧ HasOpenLightExtension g :=
  ⟨theorem_two_necessity hnc, fun h => sufficiency hSt h.1 h.2⟩

/-- The proposer's conjecture, literally: no function in `Ã` coincides with `L` on a set of positive
measure.  It is false. -/
theorem not_shapiro_conjecture :
    ¬ ∀ g ∈ ReparametrizedDiscAlgebra, ∀ S : Set Circle, 0 < arcLength S →
      ¬ ∀ z ∈ S, g z = shapiroL z := by
  intro h
  obtain ⟨g, hg, C, -, hC, hgC⟩ := shapiro_conjecture_false.1 1 one_pos
  exact h g hg C (bot_le.trans_lt hC) hgC

/-- Complex conjugation is not sense-preserving in the disc. -/
theorem not_sensePreserving_conj : ¬ SensePreservingInDisc (starRingEnd ℂ) := by
  intro h
  obtain ⟨r, ⟨n, hn, hw⟩, hr⟩ :=
    ((h 0 (by simp)).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr)
  have h1 : HasWinding (fun t => (r : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) (0 + -1) :=
    (HasWinding.const hr0).mul (HasWinding.of_angle (ψ := fun t => -t) continuous_neg
      (n := -1) (by intro t; push_cast; ring))
  have := h1.unique (hw.congr fun t => by
    simp [← Complex.exp_conj])
  omega

/-- The function `z ↦ z⁻¹` on the circle is not in `Ã`. -/
theorem inv_notMem : (fun z : Circle => ((z⁻¹ : Circle) : ℂ)) ∉ ReparametrizedDiscAlgebra := by
  rintro ⟨f, hf, φ, ⟨ψ, hψc, hψm, hψ⟩, h⟩
  have h0 : ∀ z : ℂ, ‖z‖ = 1 → f z ≠ 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ : ∃ x : Circle, (x : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    have h1 := h (φ.symm x)
    rw [φ.apply_symm_apply] at h1
    rw [← h1]; exact Circle.coe_ne_zero _
  obtain ⟨n, hn, hw⟩ := hf.hasWinding h0
  have h2 := hw.comp hψc (lift_add_two_pi φ hψc hψm hψ)
  have h3 : HasWinding (fun t => Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) (-1) :=
    HasWinding.of_angle (ψ := fun t => -t) continuous_neg (n := -1) (by intro t; push_cast; ring)
  have := h3.unique (h2.congr fun t => by
    rw [← Circle.coe_exp, ← Circle.coe_exp, ← hψ, ← h, Circle.exp_neg])
  omega

end DiscAlgebraHomeomorphisms
