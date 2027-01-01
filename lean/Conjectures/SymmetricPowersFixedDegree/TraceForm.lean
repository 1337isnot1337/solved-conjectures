import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The `E`-valued form `b` (PROOF.md, §2)

Let `E` be a finite-dimensional commutative `K`-algebra whose trace form is nondegenerate (for
instance a finite product of finite separable field extensions of `K`, such as the algebra `E`
of the written proof over `K = ℚ`), and let `E` act on a `K`-space `W` by operators that are
self-adjoint for a `K`-bilinear form `β`.  Then there is a unique map `b : W → W → E` with
`Tr_{E/K}(a · b(v, w)) = β(a v, w)` for all `a ∈ E` (`traceValued_spec`); it is `E`-linear in
the first variable (`traceValued_smul_left`), and symmetric when `β` is
(`traceValued_symm`).  Positivity at the real places is not formalized.
-/

namespace SymmetricPowersFixedDegree

open Algebra LinearMap

variable {K E W : Type*} [Field K] [CommRing E] [Algebra K E] [FiniteDimensional K E]
  [AddCommGroup W] [Module K W] [Module E W] [IsScalarTower K E W]

/-- The functional `a ↦ β(a v, w)` on `E`. -/
def pairingFunctional (β : W →ₗ[K] W →ₗ[K] K) (v w : W) : Module.Dual K E where
  toFun a := β (a • v) w
  map_add' a a' := by simp [add_smul]
  map_smul' c a := by simp [smul_assoc]

variable (hnd : (traceForm K E).Nondegenerate)

/-- The `E`-valued form: `b(v, w)` is the element dual to `a ↦ β(a v, w)` under the trace
pairing. -/
noncomputable def traceValued (β : W →ₗ[K] W →ₗ[K] K) (v w : W) : E :=
  ((traceForm K E).toDual hnd).symm (pairingFunctional β v w)

theorem traceValued_spec (β : W →ₗ[K] W →ₗ[K] K) (v w : W) (a : E) :
    trace K E (a * traceValued hnd β v w) = β (a • v) w := by
  have h := congrArg (fun φ : Module.Dual K E ↦ φ a)
    (((traceForm K E).toDual hnd).apply_symm_apply (pairingFunctional β v w))
  simp only [BilinForm.toDual_def, traceForm_apply] at h
  rw [mul_comm]
  exact h

omit [FiniteDimensional K E] in
include hnd in
/-- Elements with the same traces against all of `E` are equal. -/
theorem eq_of_trace_eq {x y : E} (h : ∀ a : E, trace K E (a * x) = trace K E (a * y)) :
    x = y := by
  rw [← sub_eq_zero]
  refine hnd.2 (x - y) fun a ↦ ?_
  rw [traceForm_apply, mul_comm, sub_mul, map_sub, mul_comm x, mul_comm y, h, sub_self]

/-- Uniqueness of `b`. -/
theorem traceValued_unique (β : W →ₗ[K] W →ₗ[K] K) (b : W → W → E)
    (hb : ∀ a v w, trace K E (a * b v w) = β (a • v) w) (v w : W) :
    b v w = traceValued hnd β v w :=
  eq_of_trace_eq hnd fun a ↦ by rw [hb, traceValued_spec]

theorem traceValued_smul_left (β : W →ₗ[K] W →ₗ[K] K) (c : E) (v w : W) :
    traceValued hnd β (c • v) w = c * traceValued hnd β v w :=
  eq_of_trace_eq hnd fun a ↦ by
    rw [traceValued_spec, ← mul_assoc, traceValued_spec, smul_smul]

/-- If `β` is symmetric and the action of `E` is self-adjoint for `β`, then `b` is symmetric. -/
theorem traceValued_symm (β : W →ₗ[K] W →ₗ[K] K) (hsymm : ∀ v w, β v w = β w v)
    (hsa : ∀ (a : E) v w, β (a • v) w = β v (a • w)) (v w : W) :
    traceValued hnd β v w = traceValued hnd β w v :=
  eq_of_trace_eq hnd fun a ↦ by
    rw [traceValued_spec, traceValued_spec, hsa, hsymm]

end SymmetricPowersFixedDegree
