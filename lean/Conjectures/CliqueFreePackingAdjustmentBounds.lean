import Conjectures.CliqueFreePackingBalance

/-!
# Fee and covariance bounds for localized operations

In both sums only flags at the first cell can contribute. The
charge and the product of two centered multipliers are each at
most U², so the rate bound gives the same cap for both terms.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype A] {L U : ℝ}

namespace Adjustment

private theorem delta_abs (hU : 1 ≤ U) {m : ℝ} (hm : 0 ≤ m) (upper : m ≤ U) :
    |m-1| ≤ U := abs_le.mpr ⟨by linarith,by linarith⟩

theorem fee_cross (d : Adjustment I A) {J : I → Finset A}
    (off : ∀ i a, a ∉ J i → d.mult a i = 1)
    (rate : ∀ i, d.drop i + ∑ a ∈ J i, d.rate a ≤ L)
    (upper : ∀ a i, d.mult a i ≤ U) (hU : 1 ≤ U) :
    (∀ i, d.fee i ≤ L*U^2) ∧ (∀ i j, d.cross i j ≤ L*U^2) := by
  have bound (a i) := delta_abs hU (d.mult_nonneg a i) (upper a i)
  have sub (i) (f : A → ℝ) (zero : ∀ a, a ∉ J i → f a = 0) (cap : ∀ a, f a ≤ U^2) :
      ∑ a, d.rate a * f a ≤ (∑ a ∈ J i, d.rate a)*U^2 := by
    rw [← sum_subset (subset_univ (J i)) (fun a _ ha => by rw [zero a ha,mul_zero]),sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (cap a) (d.rate_nonneg a)
  constructor
  · intro i
    have h := mul_le_mul_of_nonneg_right (rate i) (sq_nonneg U)
    rw [add_mul] at h
    refine le_trans (add_le_add
      (le_mul_of_one_le_right (d.drop_nonneg i) (one_le_pow₀ hU)) ?_) h
    refine sub i (fun a => charge (d.mult a i)) ?_ ?_
    · intro a ha
      rw [off i a ha,charge,log_one]
      norm_num
    intro a
    refine (charge_upper (d.mult_nonneg a i)).trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (bound a i) _
  intro i j
  have hr : ∑ a ∈ J i, d.rate a ≤ L :=
    (le_add_of_nonneg_left (d.drop_nonneg i)).trans (rate i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (sq_nonneg U))
  refine sub i (fun a => (d.mult a i-1)*(d.mult a j-1)) ?_ ?_
  · intro a ha
    rw [off i a ha,sub_self,zero_mul]
  intro a
  refine (le_abs_self _).trans ?_
  rw [abs_mul,sq]
  exact mul_le_mul (bound a i) (bound a j) (abs_nonneg _) (zero_le_one.trans hU)

end Adjustment

variable {B V : Type} [Fintype B] [Fintype V] {k n : ℕ}
    {G : SimpleGraph V} {parts : B → Finset V} {D : B → Board k V}
    {x : Cell B k V → ℝ} {θ Λ μ g E P : ℝ} {R : ℕ}
    {d : Adjustment (Cell B k V) A} {J : Cell B k V → Finset A}

structure Operations (G : SimpleGraph V) (D : B → Board k V) (x : Cell B k V → ℝ)
    (d : Adjustment (Cell B k V) A) (J : Cell B k V → Finset A)
    (Λ g L U P : ℝ) : Prop where
  off : ∀ i a, a ∉ J i → d.mult a i = 1
  covered : ∀ a, ∃ i, a ∈ J i
  rate : ∀ i, d.drop i + ∑ a ∈ J i, d.rate a ≤ L
  upper : ∀ a i, d.mult a i ≤ U
  count : ∀ t a, readsCount (support D t) J a ≤ P
  weight : ∀ a, ∑ i, x i * incident (J i) a ≤ P
  budget : ∀ t, ∀ i ∈ support D t, d.Budget (boardNeighbors G D) x Λ g i

theorem Operations.caps (o : Operations G D x d J Λ g L U P)
    (s : State G parts D x θ Λ μ g E n) (hL : 0 ≤ L) (hU : 1 ≤ U) :
    StepCaps G D d x Λ μ (L*U^2) := by
  obtain ⟨fee,cross⟩ := Adjustment.fee_cross d o.off o.rate o.upper hU
  exact ⟨fun i hi => ((s.cells i).2.2 ((s.cells i).2.1.mp hi)).1,s.exposure,
    by positivity,fee,cross⟩

end
end CliqueFreePacking.Drift
