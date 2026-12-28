import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UnitInterval

/-!
# Copies of a set and motions inside a convex body

The basic notions of Croft's question. Rotations are the elements of the special orthogonal group
of real matrices with its usual topology, and a motion is a pair of continuous maps from the unit
interval to this group and to the space.
-/

namespace CroftRotation

/-- Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The group `SO(d)`. -/
abbrev SO (d : ℕ) := Matrix.specialOrthogonalGroup (Fin d) ℝ

variable {d : ℕ}

/-- The action of a rotation on the space, by matrix multiplication. -/
noncomputable def act (ρ : SO d) : Space d →ₗ[ℝ] Space d := Matrix.toEuclideanLin ρ.1

/-- The copy `ρ(S) + w`. -/
def copy (S : Set (Space d)) (ρ : SO d) (w : Space d) : Set (Space d) :=
  (fun x => act ρ x + w) '' S

/-- A convex body: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set (Space d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- `K` contains a translate of every rotated copy of `S`. -/
def IsKakeya (S K : Set (Space d)) : Prop := ∀ ρ : SO d, ∃ w, copy S ρ w ⊆ K

/-- The copies `ρ₀(S) + w₀` and `ρ₁(S) + w₁` can be rotated into each other within `K`. -/
def CanRotate (S K : Set (Space d)) (ρ₀ : SO d) (w₀ : Space d) (ρ₁ : SO d) (w₁ : Space d) : Prop :=
  ∃ (γ : unitInterval → SO d) (δ : unitInterval → Space d), Continuous γ ∧ Continuous δ ∧
    γ 0 = ρ₀ ∧ δ 0 = w₀ ∧ γ 1 = ρ₁ ∧ δ 1 = w₁ ∧ ∀ t, copy S (γ t) (δ t) ⊆ K

/-- Any two copies of `S` in a convex body that contains a copy of `S` in every orientation can be
rotated into each other. -/
def RotationProperty (S : Set (Space d)) : Prop :=
  ∀ K, IsConvexBody K → IsKakeya S K → ∀ ρ₀ w₀ ρ₁ w₁, copy S ρ₀ w₀ ⊆ K → copy S ρ₁ w₁ ⊆ K →
    CanRotate S K ρ₀ w₀ ρ₁ w₁

lemma act_one (x : Space d) : act (1 : SO d) x = x := by simp [act]

lemma act_mul (ρ σ : SO d) (x : Space d) : act (ρ * σ) x = act ρ (act σ x) := by
  simp [act]

lemma act_inv_act (ρ : SO d) (x : Space d) : act ρ⁻¹ (act ρ x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

lemma act_act_inv (ρ : SO d) (x : Space d) : act ρ (act ρ⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma act_injective {ρ σ : SO d} (h : ∀ x, act ρ x = act σ x) : ρ = σ :=
  Subtype.ext (Matrix.toEuclideanLin.injective (LinearMap.ext h))

lemma norm_act (ρ : SO d) (x : Space d) : ‖act ρ x‖ = ‖x‖ := by
  have h : (ρ.1.transpose * ρ.1) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 ρ.2).1
  have : ‖act ρ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have e : ∀ y : Fin d → ℝ, ∑ i, y i ^ 2 = y ⬝ᵥ y := fun y => by simp [dotProduct, sq]
    rw [e, e]
    change (ρ.1.mulVec x.ofLp) ⬝ᵥ (ρ.1.mulVec x.ofLp) = _
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- A rotation as a linear isometry. -/
noncomputable def actₗᵢ (ρ : SO d) : Space d →ₗᵢ[ℝ] Space d := ⟨act ρ, norm_act ρ⟩

lemma inner_act (ρ : SO d) (x y : Space d) : inner ℝ (act ρ x) (act ρ y) = inner ℝ x y :=
  (actₗᵢ ρ).inner_map_map x y

lemma continuous_act : Continuous fun p : SO d × Space d => act p.1 p.2 :=
  (Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end CroftRotation
