import Conjectures.DiscAlgebraHomeomorphisms.Winding
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The disc algebra up to homeomorphisms of the circle: definitions

The disc algebra consists of the functions `f : ℂ → ℂ` with `DiffContOnCl ℂ f (ball 0 1)`, that is,
holomorphic in the open unit disc and continuous on the closed disc.  Only the values on the closed
disc matter.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace DiscAlgebraHomeomorphisms

/-- `f` restricts to an element of the disc algebra: it is holomorphic in the open unit disc and
continuous on the closed unit disc. -/
def InDiscAlgebra (f : ℂ → ℂ) : Prop := DiffContOnCl ℂ f (ball 0 1)

/-- A homeomorphism of the circle is sense-preserving if in terms of the angle it is given by a
continuous strictly increasing function. -/
def SensePreservingHomeo (φ : Circle ≃ₜ Circle) : Prop :=
  ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMono ψ ∧ ∀ t, φ (Circle.exp t) = Circle.exp (ψ t)

/-- The class `Ã` of all functions `f ∘ φ` on the circle, where `f` is in the disc algebra and `φ`
is a sense-preserving homeomorphism of the circle. -/
def ReparametrizedDiscAlgebra : Set (Circle → ℂ) :=
  {g | ∃ f, InDiscAlgebra f ∧ ∃ φ : Circle ≃ₜ Circle, SensePreservingHomeo φ ∧
    ∀ z, g z = f (φ z)}

/-- Arc length on the unit circle, with total mass `2π`. -/
noncomputable def arcLength : Measure Circle :=
  Measure.map Circle.exp (volume.restrict (Ioc 0 (2 * π)))

/-- Shapiro's function `L(e^{iθ}) = ∑_{n ≥ 1} 2^{-n} e^{-i 2^n θ}`. -/
noncomputable def shapiroL (z : Circle) : ℂ :=
  ∑' n : ℕ, (2⁻¹ : ℂ) ^ (n + 1) * ((z⁻¹ : Circle) : ℂ) ^ 2 ^ (n + 1)

/-- `F` maps open subsets of the open unit disc to open sets. -/
def OpenInDisc (F : ℂ → ℂ) : Prop :=
  ∀ U ⊆ ball (0 : ℂ) 1, IsOpen U → IsOpen (F '' U)

/-- `F` is light in the open unit disc: no fibre contains a connected set with more than one
point. -/
def LightInDisc (F : ℂ → ℂ) : Prop :=
  ∀ w, ∀ S ⊆ ball (0 : ℂ) 1, (∀ z ∈ S, F z = w) → IsPreconnected S → S.Subsingleton

/-- `F` is sense-preserving in the open unit disc: for every `z₀` in the disc the winding number of
`F` about `F z₀` on every sufficiently small positively oriented circle about `z₀` is positive. -/
def SensePreservingInDisc (F : ℂ → ℂ) : Prop :=
  ∀ z₀ ∈ ball (0 : ℂ) 1, ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∃ n : ℤ, 0 < n ∧ HasWinding (fun t => F (z₀ + r * Complex.exp (t * Complex.I)) - F z₀) n

/-- `g` is not constant on any arc of positive length. -/
def NotConstantOnArcs (g : Circle → ℂ) : Prop :=
  ∀ a b : ℝ, a < b → ¬ ∃ c, ∀ t ∈ Ioo a b, g (Circle.exp t) = c

/-- `g` has a continuous extension to the closed unit disc whose restriction to the open disc is
open, light and sense-preserving. -/
def HasOpenLightExtension (g : Circle → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ (∀ z : Circle, F z = g z) ∧
    OpenInDisc F ∧ LightInDisc F ∧ SensePreservingInDisc F

/-- The published theorem of Stoïlow, combined with the uniformisation theorem: every continuous
open light map `F` of the open unit disc into the plane is `f ∘ h`, where `h` is a homeomorphism of
the disc onto `Ω`, `Ω` is the disc or the plane, and `f` is holomorphic on `Ω`.  This statement is
used as a hypothesis; it is not proved here. -/
def StoilowFactorisation : Prop :=
  ∀ F : ℂ → ℂ, ContinuousOn F (ball 0 1) → OpenInDisc F → LightInDisc F →
    ∃ (h : OpenPartialHomeomorph ℂ ℂ) (f : ℂ → ℂ), h.source = ball 0 1 ∧
      (h.target = ball 0 1 ∨ h.target = univ) ∧ DifferentiableOn ℂ f h.target ∧
      ∀ z ∈ ball (0 : ℂ) 1, F z = f (h z)

/-- The point of the circle with angle `t`, as a complex number. -/
local notation "𝐞" t => Complex.exp ((t : ℝ) * Complex.I)

theorem norm_e (t : ℝ) : ‖𝐞 t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem e_add_two_pi (t : ℝ) : (𝐞 (t + 2 * π)) = 𝐞 t := by
  have := Complex.exp_periodic ((t : ℂ) * Complex.I)
  rw [← this]; congr 1; push_cast; ring

theorem InDiscAlgebra.continuousOn {f : ℂ → ℂ} (h : InDiscAlgebra f) :
    ContinuousOn f (closedBall 0 1) := h.continuousOn_ball

theorem inDiscAlgebra_iff {f : ℂ → ℂ} : InDiscAlgebra f ↔
    DifferentiableOn ℂ f (ball 0 1) ∧ ContinuousOn f (closedBall 0 1) :=
  ⟨fun h => ⟨h.differentiableOn, h.continuousOn⟩, fun h =>
    ⟨h.1, by rw [closure_ball _ one_ne_zero]; exact h.2⟩⟩

theorem circle_exp_add_two_pi (t : ℝ) : Circle.exp (t + 2 * π) = Circle.exp t := by
  simp [Circle.exp_add]

theorem circle_mem_closedBall (z : Circle) : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp

/-- Lifts of circle homeomorphisms advance by one full turn. -/
theorem lift_add_two_pi (φ : Circle ≃ₜ Circle) {ψ : ℝ → ℝ} (hc : Continuous ψ) (hm : StrictMono ψ)
    (h : ∀ t, φ (Circle.exp t) = Circle.exp (ψ t)) (t : ℝ) : ψ (t + 2 * π) = ψ t + 2 * π := by
  have hπ := Real.two_pi_pos
  have e : Circle.exp (ψ (t + 2 * π)) = Circle.exp (ψ t) := by
    rw [← h, ← h, circle_exp_add_two_pi]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
  have hlt := hm (show t < t + 2 * π by linarith)
  have hk1 : 1 ≤ k := by
    by_contra hcon
    have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
    nlinarith
  have hk2 : k ≤ 1 := by
    by_contra hcon
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    obtain ⟨s, hs, hse⟩ := intermediate_value_Ioo (show t ≤ t + 2 * π by linarith) hc.continuousOn
      (show ψ t + 2 * π ∈ Ioo (ψ t) (ψ (t + 2 * π)) from ⟨by linarith, by rw [hk]; nlinarith⟩)
    have : Circle.exp s = Circle.exp t := φ.injective (by
      rw [h, h, hse, circle_exp_add_two_pi])
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 this
    have h3 : 0 < (m : ℝ) * (2 * π) := by linarith [hs.1]
    have h4 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hs.2]
    have h5 : (0 : ℝ) < m := pos_of_mul_pos_left h3 hπ.le
    have h6 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h4 hπ.le
    have h7 : 0 < m := by exact_mod_cast h5
    have h8 : m < 1 := by exact_mod_cast h6
    omega
  obtain rfl : k = 1 := le_antisymm hk2 hk1
  simpa using hk

/-- A continuous strictly increasing function that advances by one full turn over each period is
the angle function of a homeomorphism of the circle. -/
theorem exists_homeo_of_lift {ψ : ℝ → ℝ} (hc : Continuous ψ) (hm : StrictMono ψ)
    (hp : ∀ t, ψ (t + 2 * π) = ψ t + 2 * π) :
    ∃ φ : Circle ≃ₜ Circle, SensePreservingHomeo φ ∧
      ∀ t, φ (Circle.exp t) = Circle.exp (ψ t) := by
  have hq : IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hpz : ∀ (k : ℤ) t, ψ (t + k * (2 * π)) = ψ t + k * (2 * π) := by
    intro k t
    have hper : Function.Periodic (fun t => ψ t - t) (2 * π) := fun t => by
      simp only [hp]; ring
    have := hper.int_mul k t
    linarith
  have hfac : ∀ s t, Circle.exp s = Circle.exp t → Circle.exp (ψ s) = Circle.exp (ψ t) := by
    intro s t hst
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hst
    rw [hk, hpz]; exact Circle.exp_eq_exp.2 ⟨k, rfl⟩
  let g₀ : C(ℝ, Circle) := ⟨fun t => Circle.exp (ψ t), Circle.exp.continuous.comp hc⟩
  have hfac' : Function.FactorsThrough g₀ Circle.exp := fun s t => hfac s t
  let f : C(Circle, Circle) := hq.lift g₀ hfac'
  have hf : ∀ t, f (Circle.exp t) = Circle.exp (ψ t) := fun t =>
    DFunLike.congr_fun (hq.lift_comp g₀ hfac') t
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨s, rfl⟩ := Circle.exp_surjective x
    obtain ⟨t, rfl⟩ := Circle.exp_surjective y
    rw [hf, hf] at hxy
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hxy
    rw [← hpz] at hk
    exact Circle.exp_eq_exp.2 ⟨k, hm.injective hk⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨u, rfl⟩ := Circle.exp_surjective y
    have hrange : u ∈ range ψ := by
      have hπ := Real.two_pi_pos
      obtain ⟨n, hn⟩ := exists_nat_ge (|u - ψ 0| / (2 * π))
      have hn' : |u - ψ 0| ≤ n * (2 * π) := (div_le_iff₀ hπ).1 hn
      have h1 := hpz n 0
      have h2 := hpz (-n) 0
      push_cast at h1 h2
      exact mem_range_of_exists_le_of_exists_ge hc
        ⟨_, h2.le.trans (by linarith [(abs_le.1 hn').1])⟩
        ⟨_, le_trans (by linarith [(abs_le.1 hn').2]) h1.ge⟩
    obtain ⟨t, rfl⟩ := hrange
    exact ⟨_, hf t⟩
  let φ := f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)
  exact ⟨φ, ⟨ψ, hc, hm, hf⟩, hf⟩

/-- Continuous functions on the circle, seen as functions on a subset of the plane. -/
theorem exists_planar {g : Circle → ℂ} (hg : Continuous g) :
    ∃ G : ℂ → ℂ, ContinuousOn G (sphere 0 1) ∧ ∀ z : Circle, G z = g z := by
  classical
  let G : ℂ → ℂ := fun w => if h : ‖w‖ = 1 then g ⟨w, mem_sphere_zero_iff_norm.2 h⟩ else 0
  have hG : ∀ z : Circle, G z = g z := fun z => dite_eq_left (Circle.norm_coe z)
  refine ⟨G, ?_, hG⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have : (sphere (0 : ℂ) 1).domRestrict G = fun x => g ⟨x.1, x.2⟩ := by
    funext x; exact hG ⟨x.1, x.2⟩
  rw [this]
  exact hg.comp (Continuous.subtype_mk continuous_subtype_val _)

end DiscAlgebraHomeomorphisms
