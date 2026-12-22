import Conjectures.ABSSProbMoment
import Conjectures.ABSSProbUnion

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}
variable {D : V → S → ℝ} {f : (V → S) → ℝ} {b v t : ℝ}

private theorem signed_tail (h : Envelope D f)
    (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (cap : ∀ z s, D z s ≤ b) (charge : (∑ z, avg (p z) (D z)) ≤ v)
    (hb : 0 ≤ b) (small : |t| * b ≤ 1) (ε : ℝ) (E : (V → S) → Prop)
    (he : ∀ ω, E ω → t * avg (law p) f + ε ≤ t * f ω) :
    chance (law p) E ≤ exp (t^2 * b * v - ε) := by
  apply le_of_mul_le_mul_left _ (exp_pos (t * avg (law p) f + ε))
  rw [← avg_indicator,← exp_add]
  refine (avg_mono (law_nonneg hp) (g:=fun ω => exp (t * f ω)) ?_).trans ?_
  · intro ω
    split
    · next hw => exact exp_le_exp.mpr (he ω hw)
    · exact (exp_pos _).le
  exact (h.moment hp hs cap charge hb small).trans_eq (congrArg exp (by ring))

theorem Envelope.upper (h : Envelope D f)
    (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (cap : ∀ z s, D z s ≤ b) (charge : (∑ z, avg (p z) (D z)) ≤ v)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (small : t * b ≤ 1) (η : ℝ) :
    chance (law p) (fun ω => avg (law p) f + η ≤ f ω) ≤ exp (t^2 * b * v - t * η) := by
  refine signed_tail h hp hs cap charge hb (by rwa [abs_of_nonneg ht]) _ _ fun ω hw => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hw ht

theorem Envelope.lower (h : Envelope D f)
    (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (cap : ∀ z s, D z s ≤ b) (charge : (∑ z, avg (p z) (D z)) ≤ v)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (small : t * b ≤ 1) (η : ℝ) :
    chance (law p) (fun ω => f ω ≤ avg (law p) f - η) ≤ exp (t^2 * b * v - t * η) := by
  rw [← neg_sq t]
  refine signed_tail h hp hs cap charge hb (by rwa [abs_neg,abs_of_nonneg ht]) _ _ fun ω hw => ?_
  linarith only [mul_le_mul_of_nonneg_left hw ht]

theorem Envelope.tail (h : Envelope D f)
    (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (cap : ∀ z s, D z s ≤ b) (charge : (∑ z, avg (p z) (D z)) ≤ v)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (small : t * b ≤ 1) (η : ℝ) :
    chance (law p) (fun ω => η ≤ |f ω - avg (law p) f|) ≤ 2 * exp (t^2 * b * v - t * η) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (h.upper hp hs cap charge hb ht small η)
    (h.lower hp hs cap charge hb ht small η))
  refine le_trans ?_ (chance_or (law_nonneg hp) _ _)
  refine chance_mono (law_nonneg hp) fun ω hw => ?_
  rcases le_abs.mp hw with h' | h'
  · exact Or.inl (by linarith only [h'])
  · exact Or.inr (by linarith only [h'])

end
end ABSS
