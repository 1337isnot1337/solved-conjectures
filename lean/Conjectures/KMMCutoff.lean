import Conjectures.KMMParts
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Bounded truncations

For `c > 0` let `F` be the projection onto the kernel of `(c-|R|)⁺`. The
operator is bounded there. Replacing it by a constant from the appropriate
spectral set on the complement gives a bounded operator with the same spectral
projection and with spectrum in the same two sets.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {m : ℝ} {R P F : H →L[ℂ] H}

/-- The properties of the cutoff projection at level `c`. -/
structure Cutoff (R : H →L[ℂ] H) (c : ℝ) (F : H →L[ℂ] H) : Prop where
  proj : IsStarProjection F
  comm : ∀ T : H →L[ℂ] H, IsSelfAdjoint T → (∀ x, T (R x) = R (T x)) → ∀ x, F (T x) = T (F x)
  below : ∀ x, c*‖F x‖ ≤ ‖R (F x)‖
  above : ∀ x, ‖R (x-F x)‖ ≤ c*‖x-F x‖

theorem exists_cutoff (hR : IsSelfAdjoint R) {c : ℝ} (hc : 0 < c) : ∃ F, Cutoff R c F := by
  let k : ℝ → ℝ := fun w => max 0 (c-|w|)
  have hk : Continuous k := by fun_prop
  have hk0 (w : ℝ) : 0 ≤ k w := le_max_left _ _
  let G := cfc k R
  have hG : IsSelfAdjoint G := sa _ _
  let N : Submodule ℂ H := LinearMap.ker (G : H →ₗ[ℂ] H)
  have hNc : IsClosed (N : Set H) := G.isClosed_ker
  let : CompleteSpace N := hNc.completeSpace_coe
  let F := N.starProjection
  have hF : IsStarProjection F := isStarProjection_starProjection
  have GF (x : H) : G (F x) = 0 := N.starProjection_apply_mem x
  have hFf {x : H} (hx : G x = 0) : F x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have id' : cfc (fun w : ℝ => w) R = R := cfc_id' ℝ R hR
  have nR (x : H) : ‖R x‖^2 = form (cfc (fun w : ℝ => w^2) R) x := by
    have := norm_cfc_sq (A := R) (f := fun w : ℝ => w) continuousOn_id x
    rwa [id'] at this
  have comm {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hTG : ∀ x, T (G x) = G (T x)) (x : H) :
      F (T x) = T (F x) := by
    have h1 : F*T*F = T*F := by
      ext x
      refine hFf (x := T (F x)) ?_
      rw [← hTG, GF, map_zero]
    have h2 := congr(star $h1)
    simp only [star_mul, hF.isSelfAdjoint.star_eq, hT.star_eq] at h2
    exact congr($(h2.symm.trans ((mul_assoc _ _ _).symm.trans h1)) x)
  refine ⟨F, hF, fun T hT hTR => comm hT fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h : Commute R T := by ext x; exact (hTR x).symm
    exact congr($((Commute.cfc_real h k).eq) x).symm
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    let y := F x
    have hGy : cfc k R y = 0 := GF x
    have h1 : form (cfc (fun w => 2*c*k w) R) y = 0 := by
      rw [form_cfc_smul _ hk.continuousOn, form, hGy, inner_zero_left]
      simp
    have h2 := form_mono (A := R) (f := fun _ => c^2) (g := fun w => w^2+2*c*k w)
      (by fun_prop) (by fun_prop) (fun w _ => ?_) y
    · rw [form_const hR, form_cfc_add (by fun_prop) (by fun_prop), h1, add_zero, ← nR] at h2
      rw [mul_pow]; exact h2
    · rcases le_total c |w| with h | h
      · have := hk0 w
        have h3 : c^2 ≤ w^2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ hc.le h 2
        nlinarith [mul_nonneg hc.le this]
      · have : k w = c-|w| := max_eq_right (by linarith)
        rw [this, ← sq_abs w]
        nlinarith [abs_nonneg w]
  · -- the complement is the closure of the range of `(c-|R|)⁺`
    let y := x-F x
    have hy : F y = 0 := by rw [map_sub, proj_idem hF, sub_self]
    have hyN : y ∈ Nᗮ := by
      rw [← Submodule.starProjection_apply_eq_zero_iff]; exact hy
    have hcl : y ∈ closure (range G) := by
      have h1 : Nᗮ = (LinearMap.range (G : H →ₗ[ℂ] H)).topologicalClosure := by
        have h2 : N = (LinearMap.range (G : H →ₗ[ℂ] H))ᗮ := by
          ext u
          rw [Submodule.mem_orthogonal]
          constructor
          · rintro hu _ ⟨v, rfl⟩
            have hu' : G u = 0 := hu
            change ⟪G v, u⟫_ℂ = 0
            rw [sa_inner hG, hu']; exact inner_zero_right _
          · intro hu
            have := hu (G (G u)) ⟨G u, rfl⟩
            rw [sa_inner hG] at this
            exact (inner_self_eq_zero (𝕜 := ℂ)).mp this
        rw [h2, Submodule.orthogonal_orthogonal_eq_closure]
      rw [h1] at hyN
      exact hyN
    have hclosed : IsClosed {u : H | ‖R u‖ ≤ c*‖u‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ hclosed hcl
    rintro _ ⟨u, rfl⟩
    change ‖R (G u)‖ ≤ c*‖G u‖
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : R (G u) = cfc (fun w => w*k w) R u := by
      have := cfc_apply_mul (A := R) (f := fun w : ℝ => w) (g := k) continuousOn_id
        hk.continuousOn u
      rwa [id'] at this
    rw [e, norm_cfc_sq (by fun_prop), mul_pow, norm_cfc_sq hk.continuousOn,
      ← form_cfc_smul _ (by fun_prop)]
    refine form_mono (by fun_prop) (by fun_prop) (fun w _ => ?_) u
    rcases le_total c |w| with h | h
    · have : k w = 0 := max_eq_left (by linarith)
      simp [this]
    · rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

end KMM
