import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Dimensions of products of subspaces

`Expands β P N` says that multiplication by the space `P` does not lower the dimension of any
subspace of `N`. This property passes from the members of a separating family of quotients to the
module, which covers finite direct sums and graded submodules. The second part is the exchange
argument that bounds `dim R X U` by `dim R U`.
-/

namespace ZanelloLevelFirstHalf

open Module Submodule

variable {K : Type*} [Field K]

/-- The dimension of a subspace is the sum of the dimensions of its image and of its part in the
kernel. -/
theorem finrank_map_add {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] (U : Submodule K V) [FiniteDimensional K U] (f : V →ₗ[K] V') :
    finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← finrank_map_subtype_eq U, map_comap_subtype]

theorem finite_map₂ {R M M' : Type*} [AddCommGroup R] [Module K R] [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] (β : R →ₗ[K] M →ₗ[K] M') (P : Submodule K R)
    (U : Submodule K M) [hP : FiniteDimensional K P] [hU : FiniteDimensional K U] :
    FiniteDimensional K (map₂ β P U) :=
  Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 hP).map₂ β (Module.Finite.iff_fg.1 hU))

section Family

variable {R M M' : Type*} [AddCommGroup R] [Module K R] [AddCommGroup M] [Module K M]
  [AddCommGroup M'] [Module K M']

/-- Multiplication by `P` does not lower the dimension of any subspace of `N`. -/
def Expands (β : R →ₗ[K] M →ₗ[K] M) (P : Submodule K R) (N : Submodule K M) : Prop :=
  ∀ U ≤ N, finrank K U ≤ finrank K (map₂ β P U)

/-- The property `Expands` can be checked on a separating finite family of quotients. -/
theorem expands_of_family {ι : Type*} (s : Finset ι) {β : R →ₗ[K] M →ₗ[K] M}
    {β' : R →ₗ[K] M' →ₗ[K] M'} (φ : ι → M →ₗ[K] M') (hφ : ∀ j p u, φ j (β p u) = β' p (φ j u))
    {P : Submodule K R} {N : Submodule K M} [FiniteDimensional K P] [FiniteDimensional K N]
    (h : ∀ j ∈ s, Expands β' P (N.map (φ j))) (hN : ∀ u ∈ N, (∀ j ∈ s, φ j u = 0) → u = 0) :
    Expands β P N := by
  classical
  have main : ∀ t ⊆ s, ∀ U ≤ N, finrank K U ≤ finrank K (map₂ β P U) +
      finrank K ↥(U ⊓ ⨅ j ∈ t, LinearMap.ker (φ j)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ U _
      rw [show U ⊓ ⨅ j ∈ (∅ : Finset ι), LinearMap.ker (φ j) = U by simp]
      exact Nat.le_add_left _ _
    | insert j t hj ih =>
      intro ht U hU
      have : FiniteDimensional K U := finiteDimensional_of_le hU
      have : FiniteDimensional K (map₂ β P U) := finite_map₂ β P U
      let U₁ := U ⊓ LinearMap.ker (φ j)
      have : FiniteDimensional K U₁ := finiteDimensional_of_le (inf_le_left : U₁ ≤ U)
      have h1 := ih (fun x hx => ht (Finset.mem_insert_of_mem hx)) U₁ (inf_le_left.trans hU)
      have h2 := h j (ht (Finset.mem_insert_self j t)) (U.map (φ j)) (map_mono hU)
      have h3 : map₂ β' P (U.map (φ j)) = (map₂ β P U).map (φ j) := by
        apply le_antisymm
        · rw [map₂_le]
          rintro p hp _ ⟨u, hu, rfl⟩
          exact ⟨_, apply_mem_map₂ _ hp hu, hφ j p u⟩
        · rw [map_le_iff_le_comap, map₂_le]
          intro p hp u hu
          rw [mem_comap, hφ]
          exact apply_mem_map₂ _ hp (mem_map_of_mem hu)
      have h4 := finrank_map_add U (φ j)
      have h5 := finrank_map_add (map₂ β P U) (φ j)
      have h6 : finrank K (map₂ β P U₁) ≤
          finrank K ↥(map₂ β P U ⊓ LinearMap.ker (φ j)) := by
        have : FiniteDimensional K ↥(map₂ β P U ⊓ LinearMap.ker (φ j)) :=
          finiteDimensional_of_le inf_le_left
        refine finrank_mono (le_inf (map₂_le_map₂_right inf_le_left) ?_)
        rw [map₂_le]
        intro p _ u hu
        have h7 : φ j u = 0 := hu.2
        rw [LinearMap.mem_ker, hφ, h7, map_zero]
      have h8 : U₁ ⊓ ⨅ j ∈ t, LinearMap.ker (φ j) = U ⊓ ⨅ i ∈ insert j t, LinearMap.ker (φ i) := by
        rw [Finset.iInf_insert, inf_assoc]
      rw [h8] at h1
      rw [h3] at h2
      change _ + finrank K U₁ = _ at h4
      omega
  intro U hU
  have h1 := main s subset_rfl U hU
  have h2 : U ⊓ ⨅ j ∈ s, LinearMap.ker (φ j) = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu, h3⟩
    simp only [SetLike.mem_coe, mem_iInf, LinearMap.mem_ker] at h3
    exact hN u (hU hu) h3
  rwa [h2, finrank_bot, add_zero] at h1

end Family

section Exchange

variable {B : Type*} [CommRing B] [Algebra K B]

theorem finite_mul (P U : Submodule K B) [FiniteDimensional K P]
    [FiniteDimensional K U] : FiniteDimensional K ↥(P * U) := by
  rw [mul_eq_map₂]
  exact finite_map₂ _ P U

/-- Adjoining one element `a` to `R` enlarges `R * U` by the codimension of the space of all
`u` in `U` with `a * u ∈ R * U`. -/
theorem finrank_sup_span_mul (R U : Submodule K B) [FiniteDimensional K R] [FiniteDimensional K U]
    (a : B) : finrank K ↥((R ⊔ K ∙ a) * U) +
      finrank K ↥(U ⊓ (R * U).comap (LinearMap.mulLeft K a)) =
        finrank K ↥(R * U) + finrank K U := by
  have hf : FiniteDimensional K ↥((R ⊔ K ∙ a) * U) := finite_mul _ _
  have h1 : (K ∙ a) * U = U.map (LinearMap.mulLeft K a) := by
    ext x
    simp [mem_span_singleton_mul]
  have h2 := finrank_map_add ((R ⊔ K ∙ a) * U) (R * U).mkQ
  have h3 := finrank_map_add U ((R * U).mkQ ∘ₗ LinearMap.mulLeft K a)
  have h4 : ((R ⊔ K ∙ a) * U).map (R * U).mkQ = U.map ((R * U).mkQ ∘ₗ LinearMap.mulLeft K a) := by
    rw [Submodule.sup_mul, Submodule.map_sup, h1, map_comp, mkQ_map_self, bot_sup_eq]
  have h5 : (R ⊔ K ∙ a) * U ⊓ LinearMap.ker (R * U).mkQ = R * U := by
    rw [ker_mkQ]
    exact inf_eq_right.2 (mul_le_mul_left le_sup_left _)
  have h6 : LinearMap.ker ((R * U).mkQ ∘ₗ LinearMap.mulLeft K a) =
      (R * U).comap (LinearMap.mulLeft K a) := by
    rw [LinearMap.ker_comp, ker_mkQ]
  rw [h5, h4] at h2
  rw [h6] at h3
  omega

/-- **Exchange.** If passing from any subspace `U'` to `U` costs at least as many dimensions as
passing from `X * U'` to `X * U`, then `dim R * (X * U) ≤ dim R * U` for every `R`. -/
theorem finrank_mul_mul_le {X U : Submodule K B} [FiniteDimensional K X] [FiniteDimensional K U]
    (h : ∀ U' ≤ U, finrank K ↥(X * U) + finrank K U' ≤ finrank K U + finrank K ↥(X * U'))
    (R : Submodule K B) [hR : FiniteDimensional K R] :
    finrank K ↥(R * (X * U)) ≤ finrank K ↥(R * U) := by
  classical
  obtain ⟨s, rfl⟩ := Module.Finite.iff_fg.1 hR
  clear hR
  have : FiniteDimensional K ↥(X * U) := finite_mul X U
  induction s using Finset.induction_on with
  | empty =>
    have h0 : span K ((∅ : Finset B) : Set B) = ⊥ := by simp
    rw [h0, Submodule.bot_mul, Submodule.bot_mul]
  | insert a s _ ih =>
    rw [Finset.coe_insert, span_insert, sup_comm]
    have : FiniteDimensional K (span K (s : Set B)) := FiniteDimensional.span_finset K s
    have : FiniteDimensional K ↥(span K (s : Set B) * (X * U)) := finite_mul _ _
    have h1 := finrank_sup_span_mul (K := K) (span K (s : Set B)) U a
    have h2 := finrank_sup_span_mul (K := K) (span K (s : Set B)) (X * U) a
    let U' := U ⊓ (span K (s : Set B) * U).comap (LinearMap.mulLeft K a)
    have h3 := h U' inf_le_left
    have h4 : X * U' ≤ X * U ⊓ (span K (s : Set B) * (X * U)).comap (LinearMap.mulLeft K a) := by
      refine le_inf (mul_le_mul_right inf_le_left _) (mul_le.2 fun x hx u hu => ?_)
      have h5 : a * u ∈ span K (s : Set B) * U := hu.2
      have h6 := mul_mem_mul hx h5
      rw [mul_left_comm X, mul_left_comm x] at h6
      exact h6
    have : FiniteDimensional K
        ↥(X * U ⊓ (span K (s : Set B) * (X * U)).comap (LinearMap.mulLeft K a)) :=
      finiteDimensional_of_le inf_le_left
    have h5 := finrank_mono h4
    change _ + finrank K U' = _ at h1
    omega

end Exchange

end ZanelloLevelFirstHalf
