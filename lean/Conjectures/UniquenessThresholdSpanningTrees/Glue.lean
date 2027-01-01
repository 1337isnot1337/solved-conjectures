import Mathlib.GroupTheory.PushoutI
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Abel

/-!
# Functions on an amalgam with prescribed increments

Let `G` be an amalgam of two groups and let `φ i : G → M` be functions into an abelian group. If the
increments of `φ true` and `φ false` along the amalgamated subgroup agree, then there is a function
`f` on `G` whose increments along the factor `i` are those of `φ i`. The proof applies the universal
property of the amalgam to actions on `G × M`.
-/

open Monoid

namespace UniquenessThresholdSpanningTrees

section Move

variable {G M H : Type*} [Group G] [AddCommGroup M] [Group H]

/-- The action of `H` on `G × M` by translations, with the increments of `φ`. -/
def mvHom (j : H →* G) (φ : G → M) : H →* Equiv.Perm (G × M) where
  toFun h :=
    { toFun := fun z ↦ (z.1 * (j h)⁻¹, z.2 + φ (z.1 * (j h)⁻¹) - φ z.1)
      invFun := fun z ↦ (z.1 * j h, z.2 + φ (z.1 * j h) - φ z.1)
      left_inv := fun z ↦ by
        refine Prod.ext (by simp) ?_
        simp only [inv_mul_cancel_right]; abel
      right_inv := fun z ↦ by
        refine Prod.ext (by simp) ?_
        simp only [mul_inv_cancel_right]; abel }
  map_one' := Equiv.ext fun z ↦ by
    refine Prod.ext (by simp) ?_
    simp
  map_mul' a b := Equiv.ext fun z ↦ by
    refine Prod.ext (by simp [mul_assoc]) ?_
    simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, map_mul, mul_inv_rev,
      mul_assoc]
    abel

lemma mvHom_apply (j : H →* G) (φ : G → M) (h : H) (z : G × M) :
    mvHom j φ h z = (z.1 * (j h)⁻¹, z.2 + φ (z.1 * (j h)⁻¹) - φ z.1) := rfl

end Move

section Pushout

variable {M H : Type*} {K : Bool → Type*} [AddCommGroup M] [Group H] [∀ i, Group (K i)]
  {θ : ∀ i, H →* K i}

/-- Functions on an amalgam with prescribed increments along the two factors. -/
theorem exists_glue (φ : Bool → PushoutI θ → M)
    (hφ : ∀ x h, φ true (x * PushoutI.base θ h) - φ true x =
      φ false (x * PushoutI.base θ h) - φ false x) (m : M) :
    ∃ f : PushoutI θ → M, f 1 = m ∧
      ∀ i x (k : K i), f (x * PushoutI.of i k) = f x + φ i (x * PushoutI.of i k) - φ i x := by
  have hc : ∀ i, (mvHom (PushoutI.of (φ := θ) i) (φ i)).comp (θ i) =
      mvHom (PushoutI.base θ) (φ true) := by
    intro i
    refine MonoidHom.ext fun h ↦ Equiv.ext fun z ↦ ?_
    rw [MonoidHom.comp_apply, mvHom_apply, mvHom_apply, PushoutI.of_apply_eq_base]
    refine Prod.ext rfl ?_
    cases i
    · have := hφ z.1 h⁻¹
      rw [map_inv] at this
      change z.2 + _ - _ = z.2 + _ - _
      rw [add_sub_assoc, add_sub_assoc, this]
    · rfl
  let F : PushoutI θ →* Equiv.Perm (PushoutI θ × M) :=
    PushoutI.lift (fun i ↦ mvHom (PushoutI.of i) (φ i)) _ hc
  have hF : ∀ i (k : K i) z, F (PushoutI.of i k) z =
      (z.1 * (PushoutI.of i k)⁻¹, z.2 + φ i (z.1 * (PushoutI.of i k)⁻¹) - φ i z.1) := by
    intro i k z
    change PushoutI.lift _ _ hc (PushoutI.of i k) z = _
    rw [PushoutI.lift_of]; rfl
  have h1 : ∀ g z, (F g z).1 = z.1 * g⁻¹ := by
    intro g
    induction g using PushoutI.induction_on with
    | of i k => intro z; rw [hF]
    | base h => intro z; rw [← PushoutI.of_apply_eq_base θ true h, hF]
    | mul x y hx hy =>
      intro z
      rw [map_mul, Equiv.Perm.mul_apply, hx, hy, mul_inv_rev, mul_assoc]
  refine ⟨fun x ↦ (F x⁻¹ (1, m)).2, by simp, fun i x k ↦ ?_⟩
  have h2 : (F x⁻¹ (1, m)).1 = x := by rw [h1]; simp
  change (F (x * PushoutI.of i k)⁻¹ (1, m)).2 = _
  rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, ← map_inv, hF, h2, ← map_inv, inv_inv]

end Pushout

end UniquenessThresholdSpanningTrees
