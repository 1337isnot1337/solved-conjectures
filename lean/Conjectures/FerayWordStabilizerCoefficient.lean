import Conjectures.FerayWordMarkedSupport

/-! Normalized, bounded coefficients for the intermediate degrees in
Féray's word. Maximize over the finite orbit, then average over the
stabilizer. No choice of invariant inner product is needed. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


private theorem orbit_normalization (V : FDRep ℂ (S n)) (v : V) (hv : v ≠ 0) :
    ∃ f : Module.Dual ℂ V, f v = 1 ∧ ∀ g, ‖f (V.ρ g v)‖ ≤ 1 := by
  obtain ⟨a, ha⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let t := fun g => a (V.ρ g v)
  obtain ⟨g, _, hg⟩ := Finset.exists_max_image Finset.univ (fun g => ‖t g‖)
    Finset.univ_nonempty
  have hp : 0 < ‖t g‖ := by
    have h := hg 1 (Finset.mem_univ _)
    have he : t 1 = 1 := by simp [t, ha]
    rw [he, norm_one] at h
    exact one_pos.trans_le h
  refine ⟨(t g)⁻¹ • (a.comp (V.ρ g)), inv_mul_cancel₀ (norm_pos_iff.mp hp), ?_⟩
  intro h
  change ‖(t g)⁻¹ * a (V.ρ g (V.ρ h v))‖ ≤ 1
  rw [← Module.End.mul_apply, ← map_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
  exact hg (g*h) (Finset.mem_univ _)

private def meanDual (V : FDRep ℂ (S n)) (H : Subgroup (S n))
    (f : Module.Dual ℂ V) : Module.Dual ℂ V :=
  (Fintype.card H : ℂ)⁻¹ • ∑ h : H, f.comp (V.ρ h.val)

private theorem meanDual_apply (V : FDRep ℂ (S n)) (H : Subgroup (S n))
    (f : Module.Dual ℂ V) (w : V) : meanDual V H f w =
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, f (V.ρ h.val w) := by
  simp only [meanDual, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    smul_eq_mul]

theorem marked_normalization {V : FDRep ℂ (S n)} {A : Finset (Fin n)}
    (h : hasMarkedVector V A) :
    ∃ (v : V) (f : Module.Dual ℂ V), f v = 1 ∧ (∀ g, ‖f (V.ρ g v)‖ ≤ 1) ∧
      (∀ g ∈ markStab A, V.ρ g v = v) ∧
      (∀ g ∈ markStab A, ∀ w : V, f (V.ρ g w) = f w) := by
  obtain ⟨v, hv, hs⟩ := h
  obtain ⟨a, ha, hb⟩ := orbit_normalization V v hv
  let H := markStab A
  refine ⟨v, meanDual V H a, ?_, ?_, hs, ?_⟩
  · rw [meanDual_apply]
    simp_rw [show ∀ g : H, V.ρ g.val v = v from fun g => hs g.val g.property, ha]
    simp
  · intro g
    rw [meanDual_apply, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card H), mul_one]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : H, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        rw [← Module.End.mul_apply, ← map_mul]
        exact hb _
      _ = _ := by simp
  · intro g hg w
    rw [meanDual_apply, meanDual_apply]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight (⟨g,hg⟩ : H))
    intro t
    change a (V.ρ t.val (V.ρ g w)) = a (V.ρ (t.val * g) w)
    rw [map_mul, Module.End.mul_apply]


end
end FerayConjugatePowerWord.Mixture
