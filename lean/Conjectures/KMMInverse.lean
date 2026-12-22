import Conjectures.KMMUnboundedDefs
import Conjectures.KMMForm

/-!
# The resolvent at a real point

At a real regular point the resolvent of a self-adjoint operator is an
injective bounded self-adjoint operator whose range is the domain.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem mul_at (S T : H →L[ℂ] H) (x : H) : (S*T) x = S (T x) := rfl

omit [CompleteSpace H] in
theorem one_at (x : H) : (1 : H →L[ℂ] H) x = x := rfl

/-- `R` is the inverse of `A-m`. -/
structure IsResolvent (A : H →ₗ.[ℂ] H) (m : ℝ) (R : H →L[ℂ] H) : Prop where
  selfAdjoint : IsSelfAdjoint R
  right : ∀ y, ∃ x : A.domain, (x : H) = R y ∧ A x-m • (x : H) = y
  left : ∀ x : A.domain, R (A x-m • (x : H)) = x

variable {A : H →ₗ.[ℂ] H} {m : ℝ} {R : H →L[ℂ] H}

theorem exists_resolvent (hA : IsSelfAdjoint A) (hm : (m : ℂ) ∉ spec A) :
    ∃ R, IsResolvent A m R := by
  obtain ⟨⟨c, hc, hb⟩, hs⟩ := regular_iff.mp hm
  simp only [Complex.coe_smul] at hb hs
  choose f hf using hs
  have inj {x y : A.domain} (h : A x-m • (x : H) = A y-m • (y : H)) : x = y := by
    have h1 := hb (x-y)
    have h2 : A (x-y)-m • ((x-y : A.domain) : H) = 0 := by
      rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub, sub_sub_sub_comm, h, sub_self]
    rw [h2, norm_zero] at h1
    have h3 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 hc)
    exact sub_eq_zero.mp (Subtype.ext h3)
  let g : H →ₗ[ℂ] A.domain :=
    { toFun := f
      map_add' := fun x y => inj <| by
        rw [hf, LinearPMap.map_add, Submodule.coe_add, smul_add, add_sub_add_comm, hf, hf]
      map_smul' := fun a x => inj <| by
        rw [hf, RingHom.id_apply, LinearPMap.map_smul, Submodule.coe_smul, smul_comm m a,
          ← smul_sub, hf] }
  let R : H →L[ℂ] H := (A.domain.subtype ∘ₗ g).mkContinuous c⁻¹ fun x => by
    have h := hb (f x)
    rw [hf] at h
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact h
  have hR (x : H) : R x = f x := rfl
  refine ⟨R, ?_, fun y => ⟨f y, rfl, hf y⟩, fun x => ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ
    rw [hR, hR]
    conv_lhs => rw [← hf y]
    conv_rhs => rw [← hf x]
    rw [inner_sub_left, inner_sub_right, symmetric hA, inner_smul_left_eq_smul,
      inner_smul_right_eq_smul]
  · rw [hR, inj (hf _)]

namespace IsResolvent

variable (hR : IsResolvent A m R)
include hR

theorem injective : Function.Injective R := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, h1, h2⟩ := hR.right y
  rw [hy] at h1
  have : x = 0 := Subtype.ext h1
  rw [← h2, this, LinearPMap.map_zero]; simp

theorem mem_iff {x : H} : x ∈ A.domain ↔ ∃ y, R y = x :=
  ⟨fun h => ⟨_, hR.left ⟨x, h⟩⟩, fun ⟨y, h⟩ => by
    obtain ⟨x', h1, _⟩ := hR.right y
    rw [← h, ← h1]; exact x'.2⟩

theorem denseRange (hd : Dense (A.domain : Set H)) : DenseRange R := by
  have : (A.domain : Set H) = range R := by
    ext x; exact hR.mem_iff
  rwa [DenseRange, ← this]

/-- The operator on a value of the resolvent. -/
theorem apply (x : A.domain) (y : H) (h : (x : H) = R y) : A x = y+m • R y := by
  obtain ⟨x', h1, h2⟩ := hR.right y
  have : x = x' := Subtype.ext (h.trans h1.symm)
  rw [this, ← h1]
  exact (sub_eq_iff_eq_add.mp h2)

/-- A projection reduces the operator exactly when it commutes with the
resolvent. -/
theorem reduces_iff {P : H →L[ℂ] H} :
    (∀ x : A.domain, ∃ y : A.domain, (y : H) = P x ∧ A y = P (A x)) ↔ ∀ x, P (R x) = R (P x) := by
  constructor
  · intro h y
    obtain ⟨x, h1, h2⟩ := hR.right y
    obtain ⟨x', h3, h4⟩ := h x
    have := hR.left x'
    rw [h4, h3, ← map_smul_of_tower P m (x : H), ← map_sub, h2, h1] at this
    exact this.symm
  · intro h x
    obtain ⟨y, hy⟩ := hR.mem_iff.mp x.2
    obtain ⟨x', h1, h2⟩ := hR.right (P y)
    refine ⟨x', by rw [h1, ← h, hy], ?_⟩
    rw [hR.apply x' _ h1, hR.apply x _ hy.symm, map_add, map_smul_of_tower, h]

end IsResolvent

end KMM
