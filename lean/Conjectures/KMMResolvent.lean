import Conjectures.KMMForm
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Unbounded self-adjoint operators

An unbounded operator is a partially defined linear map, and self-adjointness
is equality with its adjoint. A bounded self-adjoint perturbation keeps the
domain and self-adjointness.
-/

namespace KMM

open Complex ContinuousLinearMap Set
open scoped InnerProductSpace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem cauchy_of_dist_le {u v : ℕ → H} (hu : CauchySeq u)
    (h : ∀ m n, dist (v m) (v n) ≤ dist (u m) (u n)) : CauchySeq v := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun m hm n hn => (h m n).trans_lt (hN m hm n hn)⟩

/-- The perturbation of an operator by a bounded one, on the same domain. -/
noncomputable def perturb (A : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := A.toFun+V.toLinearMap ∘ₗ A.domain.subtype

omit [CompleteSpace H] in
theorem perturb_apply (A : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) (x : A.domain) :
    perturb A V x = A x+V x := rfl

section SelfAdjoint

variable {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
include hA

theorem symmetric (x y : A.domain) : ⟪A x, (y : H)⟫_ℂ = ⟪(x : H), A y⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
  exact h x y

/-- Membership in the domain through the adjoint. -/
theorem mem_of_adjoint {y w : H} (h : ∀ x : A.domain, ⟪w, (x : H)⟫_ℂ = ⟪y, A x⟫_ℂ) :
    ∃ y' : A.domain, (y' : H) = y ∧ A y' = w := by
  have hy : y ∈ A†.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨w, h⟩
  have h1 : A† ⟨y, hy⟩ = w := LinearPMap.adjoint_apply_eq hA.dense_domain ⟨y, hy⟩ h
  have h2 : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have h3 : ∀ B : H →ₗ.[ℂ] H, B = A → ∀ hy : y ∈ B.domain, B ⟨y, hy⟩ = w →
      ∃ y' : A.domain, (y' : H) = y ∧ A y' = w := by
    rintro B rfl hy h
    exact ⟨⟨y, hy⟩, rfl, h⟩
  exact h3 _ h2 hy h1

theorem perturb_selfAdjoint {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (perturb A V) := by
  have hd : Dense ((perturb A V).domain : Set H) := hA.dense_domain
  have hf : (perturb A V).IsFormalAdjoint (perturb A V) := fun x y => by
    change ⟪A x+V x, (y : H)⟫_ℂ = ⟪(x : H), A y+V y⟫_ℂ
    rw [inner_add_left, inner_add_right, sa_inner hV]
    congr 1
    exact symmetric hA x y
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hf.le_adjoint hd)
  refine LinearPMap.le_of_le_graph fun p hp => ?_
  rw [LinearPMap.mem_graph_iff] at hp ⊢
  obtain ⟨y, hy1, hy2⟩ := hp
  obtain ⟨y', h1, h2⟩ := mem_of_adjoint hA (y := p.1) (w := p.2-V p.1) fun x => by
    have h := LinearPMap.adjoint_isFormalAdjoint hd y (show (perturb A V).domain from x)
    rw [hy1, hy2, perturb_apply, inner_add_right] at h
    rw [inner_sub_left, h, sa_inner hV]
    exact add_sub_cancel_right _ _
  exact ⟨y', h1, by rw [perturb_apply, h2, h1]; abel⟩

end SelfAdjoint

end KMM
