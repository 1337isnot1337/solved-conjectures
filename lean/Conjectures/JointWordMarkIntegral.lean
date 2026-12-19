import Conjectures.JointWordMarkLaw

/-! Averages over the independent mark sequence agree with giving
one independent uniform mark per observed equivalence class. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} [NeZero m] {M : ℝ} {H : Reading (Fin k) m → ℝ}

variable {x : ℕ → ℝ}

theorem mark_sample (H : Reading (Fin k) m → ℝ) (r : Fin k → ℕ) :
    (∫ a, H (recordDraw (x,a) r) ∂markLaw m) =
      recolor H (relationOf r,(0 : Fin k → ZMod m)) := by
  let s := univ.image r
  let e : Set.range r ↪ s := ⟨fun i => ⟨i.val,by
    obtain ⟨j,hj⟩ := i.property
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩⟩,
    fun i j he => Subtype.ext (congrArg (fun t : s => t.val) he)⟩
  let f := fun a : Set.range r → ZMod m => H (relationOf r,a ∘ Set.rangeFactorization r)
  have h₁ := mark_mean s (fun a => f (a ∘ e))
  obtain ⟨b,hb⟩ := leader_section r
  have he : b ∘ Set.rangeFactorization r = leader (relationOf r) := funext hb
  have h₂ := mean_restrict b f
  have h₃ := mean_restrict e f
  have heq : (fun p q : Fin k => Classical.propDecidable (p = q)) =
      (inferInstance : DecidableEq (Fin k)) := Subsingleton.elim _ _
  rw [heq] at h₂
  have heqs : (fun p q : s => Classical.propDecidable (p = q)) =
      (inferInstance : DecidableEq s) := Subsingleton.elim _ _
  rw [heqs] at h₃
  rw [recolor,← he]
  exact h₁.trans (h₃.trans h₂.symm)

theorem mark_draw (hH : ∀ w, |H w| ≤ M) (hx : GoodMass x) :
    (∫ a, draw H (x,a) ∂markLaw m) = draw (recolor H) (x,(0 : ℕ → ZMod m)) := by
  let F := fun (r : Fin k → ℕ) (a : ℕ → ZMod m) => contribution H (x,a) r
  have hb (r a) : ‖F r a‖ ≤ chance x r * M := by
    rw [Real.norm_eq_abs]
    exact contribution_bound hH _ hx _
  have hi (r) : Integrable (F r) (markLaw m) := by
    have hu : Measurable (fun a : ℕ → ZMod m => a ∘ r) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (r i)
    have hv := measurable_of_finite (fun b : Fin k → ZMod m => H (relationOf r,b))
    exact Integrable.of_bound ((measurable_const (a := chance x r)).mul (hv.comp hu)).aestronglyMeasurable _
      (Eventually.of_forall (hb r))
  have hs : Summable (fun r => ∫ a, ‖F r a‖ ∂markLaw m) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((chance_total hx k).summable.mul_right M)
    intro r
    simpa using integral_mono (hi r).norm (integrable_const _) (hb r)
  refine (integral_tsum_of_summable_integral_norm hi hs).symm.trans ?_
  refine tsum_congr fun r => ?_
  simp only [F,contribution]
  rw [integral_const_mul,mark_sample]
  rfl

end
end FerayNonpower.Joint
