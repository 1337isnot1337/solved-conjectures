import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-!
# Complex regular representations, generation and squared displacement
-/

namespace PermExpanders

open scoped BigOperators InnerProductSpace

section RegularRep

variable (G : Type*) [Group G] [Fintype G]

/-- The orthogonal complement of constant functions in `EuclideanSpace ℂ G`. -/
def L2Zero : Submodule ℂ (EuclideanSpace ℂ G) where
  carrier := {f | ∑ g : G, f g = 0}
  add_mem' {f₁ f₂} h₁ h₂ := by
    change ∑ g : G, (f₁ g + f₂ g) = 0
    rw [Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_mem' := by
    change ∑ _ : G, (0 : ℂ) = 0
    simp
  smul_mem' c {f} hf := by
    change ∑ g : G, c * f g = 0
    rw [← Finset.mul_sum, hf, mul_zero]

/-- Left regular translation operator `L_s f (x) = f (s⁻¹ * x)` on `EuclideanSpace ℂ G`. -/
noncomputable def regOp (s : G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 (fun x : G => f (s⁻¹ * x))
      map_add' := fun f₁ f₂ => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }

@[simp] theorem regOp_apply (s : G) (f : EuclideanSpace ℂ G) (x : G) :
    regOp G s f x = f (s⁻¹ * x) := rfl

/-- `regOp G s` is an isometry (unitary on `EuclideanSpace ℂ G`). -/
theorem regOp_norm (s : G) (f : EuclideanSpace ℂ G) : ‖regOp G s f‖ = ‖f‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ (fun _ => rfl)

/-- `regOp G s` preserves `L2Zero G`. -/
theorem regOp_mem_L2Zero (s : G) {f : EuclideanSpace ℂ G} (hf : f ∈ L2Zero G) :
    regOp G s f ∈ L2Zero G := by
  change ∑ x : G, f (s⁻¹ * x) = 0
  exact (Fintype.sum_equiv (Equiv.mulLeft s⁻¹)
    (fun x => f (s⁻¹ * x)) (fun x => f x) (fun _ => rfl)).trans hf

/-- `regOp G` is a multiplicative homomorphism: `regOp (s * t) = regOp s ∘ regOp t`. -/
theorem regOp_mul (s t : G) (f : EuclideanSpace ℂ G) :
    regOp G (s * t) f = regOp G s (regOp G t f) := by
  ext x
  simp [regOp_apply, mul_assoc]

/-- `regOp G 1 = id`. -/
@[simp] theorem regOp_one (f : EuclideanSpace ℂ G) : regOp G 1 f = f := by
  ext x
  simp [regOp_apply]

/-- Adjoint identity: `⟪regOp G s f, g⟫ = ⟪f, regOp G s⁻¹ g⟫`. -/
theorem regOp_inner (s : G) (f g : EuclideanSpace ℂ G) :
    ⟪regOp G s f, g⟫_ℂ = ⟪f, regOp G s⁻¹ g⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, regOp_apply, Pi.star_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun x => ?_
  simp

/-- Normalized average operator `avgOp G S = (1 / |S|) ∑_{s ∈ S} regOp G s`. -/
noncomputable def avgOp (S : List G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G :=
  ((S.length : ℂ)⁻¹) • (S.map (regOp G)).sum

/-- `HasBias G S b` means `S` is nonempty and `‖avgOp G S f‖ ≤ b * ‖f‖` for all `f ∈ L2Zero G`. -/
def HasBias (S : List G) (b : ℝ) : Prop :=
  S ≠ [] ∧ ∀ f ∈ L2Zero G, ‖avgOp G S f‖ ≤ b * ‖f‖

/-- A list is **good** (`tools.md`) if its bias is at most `1 / 2`. -/
def IsGood (S : List G) : Prop := HasBias G S (1 / 2)

/-- For any group, `[1]` has bias `0` if `G` is subsingleton (trivial group). -/
theorem isGood_singleton_one [Subsingleton G] : IsGood G [1] := by
  refine ⟨List.cons_ne_nil _ _, fun f hf => ?_⟩
  have hf0 : f = 0 := by
    ext x
    have hsum : ∑ y : G, f y = 0 := hf
    rw [Fintype.sum_subsingleton _ x] at hsum
    exact hsum
  simp [hf0]

/-- Bias strictly below `1` implies `S` generates `G` (`tools.md`):
otherwise the indicator of the generated subgroup `H = closure S` minus its mean
lies in `L2Zero G`, is nonzero, and is fixed by `avgOp G S`. -/
theorem subgroup_closure_eq_top_of_hasBias_lt_one {S : List G} {b : ℝ}
    (hb : b < 1) (hS : HasBias G S b) :
    Subgroup.closure {s : G | s ∈ S} = ⊤ := by
  classical
  set H := Subgroup.closure {s : G | s ∈ S}
  by_contra hH
  have hcard_lt : Fintype.card H < Fintype.card G := by
    obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
      by_contra! h
      exact hH (top_unique fun x _ => h x)
    exact Fintype.card_subtype_lt (p := fun x : G => x ∈ H) hx
  have hH_pos : 0 < Fintype.card H := Fintype.card_pos
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos
  -- Test function: f(x) = |G| if x ∈ H else 0, minus |H|.
  let f : EuclideanSpace ℂ G := WithLp.toLp 2 fun x : G =>
    (if x ∈ H then (Fintype.card G : ℂ) else 0) - (Fintype.card H : ℂ)
  have hf_zero : f ∈ L2Zero G := by
    change ∑ x : G, ((if x ∈ H then (Fintype.card G : ℂ) else 0) - (Fintype.card H : ℂ)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.sum_const, Finset.card_univ]
    have hfilt : (Finset.univ.filter (fun x : G => x ∈ H)).card = Fintype.card H := by
      rw [← Fintype.card_subtype]
    rw [hfilt, nsmul_eq_mul, nsmul_eq_mul, mul_comm, sub_self]
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : f 1 = 0 := congrFun (congrArg WithLp.ofLp h0) 1
    simp only [f, Subgroup.one_mem, ↓reduceIte] at h1
    have hcast : (Fintype.card G : ℂ) = (Fintype.card H : ℂ) := sub_eq_zero.mp h1
    have hnat : Fintype.card G = Fintype.card H := by exact_mod_cast hcast
    omega
  have hf_fixed : ∀ s ∈ S, regOp G s f = f := by
    intro s hs
    have hsH : s ∈ H := Subgroup.subset_closure hs
    ext x
    simp only [regOp_apply, f]
    have hiff : s⁻¹ * x ∈ H ↔ x ∈ H := H.mul_mem_cancel_left (H.inv_mem hsH)
    simp [hiff]
  have havg_f : avgOp G S f = f := by
    simp only [avgOp, smul_apply]
    have hsum_list : ∀ (L : List G), (∀ s ∈ L, regOp G s f = f) →
        (L.map (regOp G)).sum f = (L.length : ℂ) • f := by
      intro L hL
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, add_apply,
          List.length_cons, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [hL a (List.mem_cons_self), ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)),
          add_comm]
    rw [hsum_list S hf_fixed, smul_smul]
    have hlen_ne : (S.length : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hS.1).ne'
    rw [inv_mul_cancel₀ hlen_ne, one_smul]
  have hbound := hS.2 f hf_zero
  rw [havg_f] at hbound
  have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  nlinarith

/-- Mean squared displacement identity (`tools.md`, `alternating.md`):
for any `f ∈ L2Zero G`, `∑_{g : G} ‖regOp G g f - f‖^2 = 2 * |G| * ‖f‖^2`. -/
theorem sum_sq_norm_regOp_sub_eq {f : EuclideanSpace ℂ G} (hf : f ∈ L2Zero G) :
    ∑ g : G, ‖regOp G g f - f‖ ^ 2 = 2 * (Fintype.card G : ℝ) * ‖f‖ ^ 2 := by
  have hsum_reg : ∑ g : G, regOp G g f = 0 := by
    ext x
    change EuclideanSpace.projₗ (𝕜 := ℂ) x (∑ g : G, regOp G g f) = 0
    rw [map_sum]
    change ∑ g : G, f (g⁻¹ * x) = 0
    have h1 : ∑ g : G, f (g⁻¹ * x) = ∑ y : G, f y :=
      Fintype.sum_equiv
        { toFun := fun g => g⁻¹ * x
          invFun := fun y => x * y⁻¹
          left_inv := fun g => by group
          right_inv := fun y => by group }
        _ _ (fun _ => rfl)
    rw [h1]
    exact hf
  have hexpand : ∀ g : G, ‖regOp G g f - f‖ ^ 2 =
      2 * ‖f‖ ^ 2 - 2 * RCLike.re ⟪regOp G g f, f⟫_ℂ := by
    intro g
    rw [norm_sub_sq (𝕜 := ℂ), regOp_norm]
    ring
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← map_sum, ← sum_inner, hsum_reg, inner_zero_left, map_zero, mul_zero,
    sub_zero]
  ring

end RegularRep

end PermExpanders
