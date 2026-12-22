import Conjectures.BukhRate.Field
import Conjectures.BukhRate.Law

/-!
# Averaging and projecting in one plane

Let `V` be a countable abelian group with a plane `E → V` and a complementary projection
`V → E`. We average a stationary law over the rotations of this plane and then replace the label
of the origin by its projection to the vectors that are continuous in the plane. The mean label
does not change. Correlations at displacements with a nonzero component in the plane do not change
in the second step, by rigidity.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace
open OAI.EuclideanFiveColor OAI.EuclideanFiveColor.ContinuousVectors
open OAI.PlaneFiveColor.InvariantMean

namespace BukhRate

variable {P : PlaneField}

namespace PlaneField

@[simp] theorem coeff_mul (u v : P.Unit) : coeff (u * v) = coeff u * coeff v := rfl

@[simp] theorem coeff_one : coeff (1 : P.Unit) = 1 := rfl

theorem coeff_injective : Function.Injective (coeff (P := P)) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : P.E => (z : ℂ)) h

instance : Infinite P.Unit := by
  refine Infinite.of_injective (fun x : ℚ => (⟨⟨(1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I),
    mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩ : P.Unit)) ?_
  · have h : (1 - (x : ℂ) * Complex.I) = (starRingEnd ℂ) (1 + (x : ℂ) * Complex.I) := by
      simp [sub_eq_add_neg]
    have hne : ‖(1 + (x : ℂ) * Complex.I)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h0
      have := congrArg Complex.re h0
      simp at this
    rw [norm_div, h, RCLike.norm_conj, div_self hne]
  · have hx : (x : ℂ) * Complex.I ∈ P.E := P.E.mul_mem (by simp) P.I_mem
    exact P.E.div_mem (P.E.add_mem P.E.one_mem hx) (P.E.sub_mem P.E.one_mem hx)
  · intro x y hxy
    have h := congrArg (fun u : P.Unit => (u.1 : ℂ)) hxy
    change (1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I) =
      (1 + (y : ℂ) * Complex.I) / (1 - (y : ℂ) * Complex.I) at h
    have hne (t : ℚ) : (1 - (t : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    rw [div_eq_div_iff (hne x) (hne y)] at h
    have h2 := congrArg Complex.im h
    simp at h2
    have h3 : (x : ℝ) = y := by linarith
    exact_mod_cast h3

end PlaneField

/-- A plane in an abelian group, with a projection to it. -/
structure Plane (P : PlaneField) (V : Type*) [AddCommGroup V] where
  /-- The inclusion of the plane. -/
  inc : P.E →+ V
  /-- The projection to the plane. -/
  pr : V →+ P.E
  pr_inc : ∀ z, pr (inc z) = z

namespace Plane

open PlaneField

variable {V : Type*} [AddCommGroup V] (Q : Plane P V)

/-- Rotation of the plane component. -/
def turn (k : P.Unit) (v : V) : V := v + Q.inc ((coeff k - 1) * Q.pr v)

theorem turn_add (k : P.Unit) (v w : V) : Q.turn k (v + w) = Q.turn k v + Q.turn k w := by
  simp only [turn, map_add, mul_add]
  abel

@[simp] theorem turn_zero (k : P.Unit) : Q.turn k 0 = 0 := by simp [turn]

theorem pr_turn (k : P.Unit) (v : V) : Q.pr (Q.turn k v) = coeff k * Q.pr v := by
  simp only [turn, map_add, Q.pr_inc]
  ring

theorem turn_inc (k : P.Unit) (z : P.E) : Q.turn k (Q.inc z) = Q.inc (coeff k * z) := by
  simp only [turn, Q.pr_inc, ← map_add]
  congr 1
  ring

theorem turn_of_pr_eq_zero (k : P.Unit) {v : V} (h : Q.pr v = 0) : Q.turn k v = v := by
  simp [turn, h]

theorem turn_turn (k l : P.Unit) (v : V) : Q.turn k (Q.turn l v) = Q.turn (k * l) v := by
  rw [turn, pr_turn]
  simp only [turn, coeff_mul, add_assoc, ← map_add]
  congr 2
  ring

@[simp] theorem turn_one (v : V) : Q.turn 1 v = v := by simp [turn]

/-- Rotation as a permutation. -/
def turnEquiv (k : P.Unit) : V ≃ V where
  toFun := Q.turn k
  invFun := Q.turn k⁻¹
  left_inv v := by rw [turn_turn]; simp
  right_inv v := by rw [turn_turn]; simp

/-- Rotation of arrays. -/
def spin (k : P.Unit) : Arr V ≃ₜ Arr V :=
  Homeomorph.piCongrLeft (Y := fun _ => Set.Icc (0 : ℝ) 1) (Q.turnEquiv k).symm

@[simp] theorem spin_apply (k : P.Unit) (ω : Arr V) (v : V) : Q.spin k ω v = ω (Q.turn k v) := by
  have h : v = (Q.turnEquiv k).symm (Q.turn k v) := ((Q.turnEquiv k).symm_apply_apply v).symm
  conv_lhs => rw [h]
  exact Equiv.piCongrLeft_apply_apply (fun _ => Set.Icc (0 : ℝ) 1) (Q.turnEquiv k).symm ω _

theorem spin_spin (k l : P.Unit) (ω : Arr V) : Q.spin k (Q.spin l ω) = Q.spin (k * l) ω := by
  funext v
  simp only [spin_apply, turn_turn, mul_comm]

theorem move_spin (k : P.Unit) (w : V) (ω : Arr V) :
    move w (Q.spin k ω) = Q.spin k (move (Q.turn k w) ω) := by
  funext v
  simp only [spin_apply, move_apply, turn_add]

variable [Countable V]

/-- Averaging a stationary law over the rotations of a plane. -/
theorem exists_spin_invariant (μ : Measure (Arr V)) (hμ : Stationary μ) :
    ∃ ν : Measure (Arr V), Stationary ν ∧ (∀ k, MeasurePreserving (Q.spin k) ν ν) ∧
      level ν = level μ ∧
      (∀ v, {k | corr μ (Q.turn k v) ≠ 0}.Finite → corr ν v = 0) ∧
      ∀ v, Q.pr v = 0 → diff ν v = diff μ v := by
  have := hμ.prob
  let _ : TopologicalSpace (Additive P.Unit) := ⊥
  have : DiscreteTopology (Additive P.Unit) := ⟨rfl⟩
  obtain ⟨ν, h1, h2, h3, h4⟩ := exists_average (G := Additive P.Unit) μ
    (fun k => Q.spin k.toMul) (fun a b ω => Q.spin_spin _ _ ω)
  have hconst (f : C(Arr V, ℝ)) (c : ℝ) (hf : ∀ k : P.Unit, ∫ ω, f (Q.spin k ω) ∂μ = c) :
      ∫ ω, f ω ∂ν = c := by
    rw [h4 f]
    refine Eq.trans (congrArg mean ?_) (mean_const (G := Additive P.Unit) c)
    ext k
    exact hf k.toMul
  refine ⟨ν, ⟨h1, fun w => preserving_of_integral ν (move w) fun f => ?_⟩, fun k => h2 (.ofMul k),
    ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [h4 f]
    refine (h4 (f.comp ⟨move w, (move w).continuous⟩)).trans (congrArg mean ?_)
    ext k
    change ∫ ω, f (move w (Q.spin k.toMul ω)) ∂μ = ∫ ω, f (Q.spin k.toMul ω) ∂μ
    simp only [move_spin]
    exact (hμ.move (Q.turn k.toMul w)).integral_comp (move _).measurableEmbedding
      (fun ω => f (Q.spin k.toMul ω))
  · exact hconst (label 0) _ fun k => by simp [level]
  · refine (h4 (label 0 * label v)).trans (mean_eq_zero_of_finite _ (fun k => ?_) ?_)
    · exact integral_nonneg fun ω => mul_nonneg (Q.spin _ ω 0).2.1 (Q.spin _ ω v).2.1
    · refine (hv.preimage (f := Additive.toMul) Additive.toMul.injective.injOn).subset fun k hk => ?_
      simpa [corr] using hk
  · exact hconst ((label v - label 0) ^ 2) (diff μ v) fun k => by
      simp [diff, Q.turn_of_pr_eq_zero k hv]

end Plane

end BukhRate
