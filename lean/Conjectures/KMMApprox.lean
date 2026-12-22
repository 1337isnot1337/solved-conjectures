import Conjectures.KMMForm
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.TietzeExtension

/-!
# Uniform polynomial approximation of the functional calculus

On a fixed compact set one polynomial approximates a continuous function for
all self-adjoint operators with spectrum in that set. This passes intertwining
relations and strong limits through the calculus.
-/

namespace KMM

open ContinuousLinearMap Filter Set Polynomial
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {f g : ℝ → ℝ} {K : Set ℝ}

theorem cfc_near_polynomial (hK : IsCompact K) (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ A : H →L[ℂ] H, IsSelfAdjoint A → spectrum ℝ A ⊆ K →
      ‖cfc f A-aeval A p‖ ≤ ε := by
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩ : C(K, ℝ))
  have hF' : ∀ x ∈ K, F x = f x := fun x hx => congr($hF ⟨x, hx⟩)
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b F F.continuous.continuousOn ε hε
  refine ⟨p, fun A hA hs => ?_⟩
  rw [← cfc_polynomial p A hA, ← cfc_sub f p.eval A (hf.mono hs) p.continuous.continuousOn]
  refine norm_cfc_le hε.le fun x hx => ?_
  rw [Real.norm_eq_abs, abs_sub_comm, ← hF' x (hs hx)]
  exact (hp x ⟨ha (hs hx), hb (hs hx)⟩).le

end KMM
