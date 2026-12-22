import Conjectures.FourierInfoChain

/-! Cost of recording a second observation conditional on the first. -/

namespace FourierDim.Info
open Finset
noncomputable section

variable {X O W : Type} [Fintype X] [Fintype O] [Fintype W]
variable {p : X → ℝ} {u : X → O → ℝ} {v : X → O → W → ℝ} {q : W → ℝ}

theorem joint_mi_le (hp : Law p) (hu : ∀ i, Law (u i))
    (hv : ∀ i o, Law (v i o)) (hq : Law q) (pos : ∀ w, 0 < q w) :
    mi p (fun i => joint (u i) (v i)) ≤
      mi p u + ∑ i, p i * ∑ o, u i o * KL (v i o) q := by
  let b := mix p u
  have hb : Law b := hp.mix_law hu
  have abs : AC (mix p (fun i => joint (u i) (v i))) (joint b (fun _ => q)) := by
    intro z h
    apply mul_pos _ (pos z.2)
    apply ac_total (p := fun i => p i * joint (u i) (v i) z)
      (q := fun i => p i * u i z.1) _ _ _ h
    · exact fun i => mul_nonneg (hp.nn i) ((joint_law (hu i) (hv i)).nn z)
    · exact fun i => mul_nonneg (hp.nn i) ((hu i).nn z.1)
    · intro i a
      by_contra! h'
      have e := le_antisymm h' (mul_nonneg (hp.nn i) ((hu i).nn z.1))
      change 0 < p i * (u i z.1 * v i z.1 z.2) at a
      rw [← mul_assoc, e, zero_mul] at a
      exact lt_irrefl _ a
  refine (mutual_le hp (fun i => joint_law (hu i) (hv i))
    (joint_law hb (fun _ => hq)) abs).trans_eq ?_
  unfold mi
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp.nn i).eq_or_lt with e|a
  · simp [← e]
  rw [← mul_add]
  exact congrArg (p i * ·) (kl_joint (hu i) (hv i) (fun _ => mix_pos hp hu a) pos)

end
end FourierDim.Info
