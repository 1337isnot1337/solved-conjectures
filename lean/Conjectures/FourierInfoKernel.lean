import Conjectures.FourierInfoIdentity

/-! Conditioning on the first vertex of a stationary step. -/

namespace FourierDim.Info
open Finset Real
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def comp (t : X → Y → ℝ) (v : Y → Z → ℝ) := fun i => mix (t i) v

omit [Fintype Z] in
theorem mix_comp (p : X → ℝ) (t : X → Y → ℝ) (v : Y → Z → ℝ) :
    mix p (comp t v) = mix (mix p t) v := by
  ext z
  exact (mix_avg p t (fun y => v y z)).symm

variable {p : X → ℝ} {t : X → Y → ℝ} {v : Y → Z → ℝ}

theorem mi_step (hp : Law p) (ht : ∀ i, Law (t i)) (hv : ∀ y, Law (v y)) :
    mi (mix p t) v = (∑ i, p i * mi (t i) v) + mi p (comp t v) := by
  unfold mi
  rw [mix_comp, mix_avg p t (fun y => KL (v y) (mix (mix p t) v)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp.nn i).eq_or_lt with e|a
  · simp [← e]
  rw [← mul_add]
  have h : AC (mix (t i) v) (mix (mix p t) v) := by
    rw [← mix_comp]
    exact fun _ => mix_pos hp (fun j => (ht j).mix_law hv) a
  exact congrArg (p i * ·) (avg_kl (ht i) hv h)

theorem mi_stationary {u : X → X → ℝ} {v : X → Z → ℝ} (hp : Law p)
    (hu : ∀ i, Law (u i)) (hv : ∀ i, Law (v i)) (stat : mix p u = p) :
    mi p v = (∑ i, p i * mi (u i) v) + mi p (comp u v) := by
  simpa only [stat] using mi_step hp hu hv

end
end FourierDim.Info
