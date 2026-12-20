import Conjectures.FourierInfoSum

/-! Conditioning a finite input on its observation. On observations of
probability zero the posterior defaults to the prior. -/

namespace FourierDim.Info
open Finset Real
noncomputable section

variable {X O : Type} [Fintype X] [Fintype O]
variable {p : X → ℝ} {L : X → O → ℝ}

def post (p : X → ℝ) (L : X → O → ℝ) (o : O) (i : X) : ℝ :=
  if mix p L o = 0 then p i else p i * L i o / mix p L o

theorem post_mul (hp : Law p) (hL : ∀ i, Law (L i)) (o : O) (i : X) :
    mix p L o * post p L o i = p i * L i o := by
  unfold post
  split
  next e =>
    rw [e,zero_mul]
    exact le_antisymm (mul_nonneg (hp.nn i) ((hL i).nn o))
      ((single_le_sum (f:=fun j => p j * L j o)
        (fun j _ => mul_nonneg (hp.nn j) ((hL j).nn o)) (mem_univ i)).trans e.le)
  next ne => exact mul_div_cancel₀ _ ne

theorem post_law (hp : Law p) (hL : ∀ i, Law (L i)) (o : O) :
    Law (post p L o) := by
  by_cases e : mix p L o = 0
  · simpa only [show post p L o = p by funext i; simp [post,e]] using hp
  refine ⟨fun i => ?_,?_⟩
  · rw [post,ite_eq_right e]
    exact div_nonneg (mul_nonneg (hp.nn i) ((hL i).nn o)) ((hp.mix_law hL).nn o)
  apply mul_left_cancel₀ e
  simp only [mul_sum,post_mul hp hL,mul_one]
  rfl

theorem post_ac (hp : Law p) (_hL : ∀ i, Law (L i)) (o : O) :
    AC (post p L o) p := by
  intro i pi
  exact (hp.nn i).lt_of_ne fun e => by simp [post,← e] at pi

/-- The average posterior divergence equals the average divergence of
the observation laws from their mixture, including at zero masses. -/
theorem post_kl (hp : Law p) (hL : ∀ i, Law (L i)) :
    ∑ o, mix p L o * KL (post p L o) p = ∑ i, p i * KL (L i) (mix p L) := by
  simp only [KL,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun o _ => ?_
  rw [← scale_term _ _ _ ((hp.mix_law hL).nn o),← scale_term _ _ _ (hp.nn i),
    post_mul hp hL,mul_comm (mix p L o) (p i)]

end
end FourierDim.Info
