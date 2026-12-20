import Conjectures.CliqueFreePackingScore

/-!
# Oscillation of weighted resource tests

Each term reads flags at either one or two endpoints. A change at
the first endpoint can reach every neighbor, so its contribution to
the pair test is multiplied by the old conflict load.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I A : Type} {N : I → Finset I} {R : Finset I}
    {F S : I → Finset A} {x : I → ℝ} {p C Λ : ℝ}

private theorem single_change {Z : Finset A} {f : (A → Bool) → ℝ}
    (bound : ∀ ω, 0 ≤ f ω ∧ f ω ≤ C)
    (reads : ∀ ω ω', (∀ a ∈ Z, ω a = ω' a) → f ω = f ω')
    {a : A} {ω ω' : A → Bool} (agree : ∀ b, b ≠ a → ω b = ω' b) :
    |f ω - f ω'| ≤ C * incident Z a := by
  unfold incident
  split
  · rw [mul_one,abs_le]
    exact ⟨by linarith only [(bound ω).1,(bound ω').2],
      by linarith only [(bound ω').1,(bound ω).2]⟩
  next ha =>
    have eq := reads ω ω' (fun b hb => agree b (fun e => ha (e ▸ hb)))
    rw [eq,sub_self,abs_zero,mul_zero]

theorem first_oscillation (N : I → Finset I) (S : I → Finset A)
    {f : I → (A → Bool) → ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hx : ∀ i, 0 ≤ x i)
    (bound : ∀ i ∈ R, ∀ ω, 0 ≤ f i ω ∧ f i ω ≤ C*(p*x i))
    (reads : ∀ i ∈ R, ∀ ω ω', (∀ a ∈ F i, ω a = ω' a) → f i ω = f i ω') :
    Oscillation (fun a => C*influence R N F S x p a) (fun ω => ∑ i ∈ R, f i ω) := by
  intro a ω ω' agree
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ R, C*(p*x i)*incident (F i) a :=
      sum_le_sum fun i hi => single_change (bound i hi) (reads i hi) agree
    _ = C*firstCost R F x p a := by
      simp only [firstCost,mul_sum,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (second_nonneg hx hp a)) hC

variable [DecidableEq A]

private theorem pair_change {i : I} {g : I → (A → Bool) → ℝ}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hx : ∀ b, 0 ≤ x b) (light : load N x i ≤ Λ)
    (bound : ∀ j ∈ N i, ∀ ω, 0 ≤ g j ω ∧ g j ω ≤ C*p*x i*x j)
    (reads : ∀ j ∈ N i, ∀ ω ω', (∀ a ∈ F i ∪ S j, ω a = ω' a) → g j ω = g j ω')
    {a : A} {ω ω' : A → Bool} (agree : ∀ b, b ≠ a → ω b = ω' b) :
    |∑ j ∈ N i, g j ω - ∑ j ∈ N i, g j ω'| ≤
      C*(Λ*(p*(x i*incident (F i) a)) +
        p*(x i*∑ j ∈ N i, x j*incident (S j) a)) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ N i, C*p*x i*x j*(incident (F i) a + incident (S j) a) := by
      refine sum_le_sum fun j hj => (single_change (bound j hj) (reads j hj) agree).trans ?_
      exact mul_le_mul_of_nonneg_left (incident_union _ _ _)
        (mul_nonneg (mul_nonneg (mul_nonneg hC hp) (hx i)) (hx j))
    _ = C*(load N x i*(p*(x i*incident (F i) a)) +
        p*(x i*∑ j ∈ N i, x j*incident (S j) a)) := by
      unfold load
      simp only [mul_add,sum_add_distrib,sum_mul,mul_sum]
      exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring)
        (sum_congr rfl fun _ _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right light (mul_nonneg hp
        (mul_nonneg (hx i) (incident_nonneg _ _)))) _) hC

theorem pair_oscillation {g : I → I → (A → Bool) → ℝ}
    (hp : 0 ≤ p) (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hx : ∀ i, 0 ≤ x i)
    (light : ∀ i ∈ R, load N x i ≤ Λ)
    (bound : ∀ i ∈ R, ∀ j ∈ N i, ∀ ω, 0 ≤ g i j ω ∧ g i j ω ≤ C*p*x i*x j)
    (reads : ∀ i ∈ R, ∀ j ∈ N i, ∀ ω ω', (∀ a ∈ F i ∪ S j, ω a = ω' a) → g i j ω = g i j ω') :
    Oscillation (fun a => C*(Λ+1)*influence R N F S x p a)
      (fun ω => ∑ i ∈ R, ∑ j ∈ N i, g i j ω) := by
  intro a ω ω' agree
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum fun i hi =>
    pair_change hp hC hx (light i hi) (bound i hi) (reads i hi) agree
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  refine h.trans ?_
  change C*(Λ*firstCost R F x p a + secondCost R N S x p a) ≤
    C*(Λ+1)*(firstCost R F x p a + secondCost R N S x p a)
  have h₁ : 0 ≤ firstCost R F x p a := first_nonneg hx hp a
  have h₂ : 0 ≤ secondCost R N S x p a := second_nonneg hx hp a
  linarith only [mul_nonneg hC h₁,mul_nonneg (mul_nonneg hC hΛ) h₂]

omit [DecidableEq A] in
theorem penalized_oscillation {W H Y : (A → Bool) → ℝ} {c : A → ℝ}
    {β m e y w : ℝ} (hβ : 0 ≤ β)
    (hm : Oscillation (fun a => m*c a) W) (he : Oscillation (fun a => e*c a) H)
    (hy : Oscillation (fun a => y*c a) Y) :
    Oscillation (fun a => (y+e+β*m)*c a) (fun ω => Y ω + H ω + β*(w-W ω)) := by
  intro a ω ω' agree
  obtain ⟨m₁,m₂⟩ := abs_le.mp (hm a ω ω' agree)
  obtain ⟨e₁,e₂⟩ := abs_le.mp (he a ω ω' agree)
  obtain ⟨y₁,y₂⟩ := abs_le.mp (hy a ω ω' agree)
  exact abs_le.mpr ⟨by linarith only [y₁,e₁,mul_le_mul_of_nonneg_left m₂ hβ],
    by linarith only [y₂,e₂,mul_le_mul_of_nonneg_left m₁ hβ]⟩

end
end CliqueFreePacking.Drift
