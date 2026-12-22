import Conjectures.CliqueFreePackingConcentration
import Conjectures.CliqueFreePackingProvisional

/-!
# Counting changes of bounded local tests

The weight of a term bounds its change across all samples. A flag
can only change terms that read it. Summing the resulting oscillation
bounds against the flag probabilities counts the rates at each term.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I J K : Type}

def affected (R : Finset K) (Z : K → Finset I) (w : K → ℝ) (i : I) :=
  ∑ j ∈ R.filter (fun j => i ∈ Z j), w j

structure LocalTests (R : Finset K) (Z : K → Finset I) (w : K → ℝ)
    (f : K → (I → Bool) → ℝ) : Prop where
  change : ∀ j ∈ R, ∀ ω ω', |f j ω - f j ω'| ≤ w j
  reads : ∀ j ∈ R, ∀ ω ω', (∀ i ∈ Z j, ω i = ω' i) → f j ω = f j ω'

variable {R : Finset K} {Z : K → Finset I} {w : K → ℝ} {f : K → (I → Bool) → ℝ}

theorem LocalTests.nonneg (h : LocalTests R Z w f) {j : K} (hj : j ∈ R) : 0 ≤ w j :=
  (abs_nonneg _).trans (h.change j hj (fun _ => false) (fun _ => false))

theorem LocalTests.oscillation (h : LocalTests R Z w f) :
    Oscillation (affected R Z w) (fun ω => ∑ j ∈ R, f j ω) := by
  intro i ω ω' hag
  rw [← sum_sub_distrib,affected,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  split
  · exact h.change j hj ω ω'
  next hz =>
    have eq := h.reads j hj ω ω' (fun a ha => hag a (fun he => hz (he ▸ ha)))
    rw [eq,sub_self,abs_zero]

variable [Fintype I] {p : I → ℝ}

theorem affected_sum (R : Finset K) (Z : K → Finset I) (w : K → ℝ) (p : I → ℝ) :
    ∑ i, p i * affected R Z w i = ∑ j ∈ R, w j * ∑ i ∈ Z j, p i := by
  simp only [affected,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  have eq : univ.filter (fun i => i ∈ Z j) = Z j := by ext; simp
  rw [eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem LocalTests.total (h : LocalTests R Z w f) {D : ℝ}
    (rate : ∀ j ∈ R, ∑ i ∈ Z j, p i ≤ D) :
    ∑ i, p i * affected R Z w i ≤ D * ∑ j ∈ R, w j := by
  rw [affected_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (rate j hj) (h.nonneg hj)

variable [DecidableEq I]

theorem LocalTests.tail (h : LocalTests R Z w f) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 1) {C D r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (max_change : ∀ i, affected R Z w i ≤ C)
    (rate : ∀ j ∈ R, ∑ i ∈ Z j, p i ≤ D) :
    let g := fun ω => ∑ j ∈ R, f j ω
    ∑ ω ∈ univ.filter (fun ω => r < |g ω - mean (law p) g|), law p ω ≤
      2 * exp (-(r^2 / (4*C*(D*(∑ j ∈ R, w j)+r)))) :=
  sparse_tail hp hp' h.oscillation hC hr max_change (h.total rate)

/-- The single sample whose first component contains the adjustment
flags and whose second component contains the proposal flags. -/
def together (g : (I → Bool) → (J → Bool) → ℝ) (ω : I ⊕ J → Bool) :=
  g (fun i => ω (.inl i)) (fun j => ω (.inr j))

variable [Fintype J] [DecidableEq J]

theorem together_mean (p : I → ℝ) (q : J → ℝ) (g : (I → Bool) → (J → Bool) → ℝ) :
    mean (law (Sum.elim p q)) (together g) = jointMean (law p) (law q) g := by
  calc
    _ = ∑ z : (I → Bool) × (J → Bool), law p z.1 * law q z.2 * g z.1 z.2 := by
      unfold mean
      refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J Bool) _ _ fun ω => ?_
      unfold law
      rw [Fintype.prod_sum_type]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [jointMean,mean,mul_sum,mul_assoc]

/-- The same tail bound around the iterated mean used by the resource
estimates. Each sensitivity is charged to its own flag probability. -/
theorem together_tail {q : J → ℝ} {c : I ⊕ J → ℝ}
    {g : (I → Bool) → (J → Bool) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hq : ∀ j, 0 ≤ q j) (hq' : ∀ j, q j ≤ 1)
    (h : Oscillation c (together g)) {C S r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (max_change : ∀ i, c i ≤ C)
    (rate : (∑ i, p i * c (.inl i)) + (∑ j, q j * c (.inr j)) ≤ S) :
    ∑ ω ∈ univ.filter (fun ω => r < |together g ω - jointMean (law p) (law q) g|),
      law (Sum.elim p q) ω ≤ 2 * exp (-(r^2 / (4*C*(S+r)))) := by
  rw [← together_mean]
  refine sparse_tail ?_ ?_ h hC hr max_change ?_
  · exact Sum.rec hp hq
  · exact Sum.rec hp' hq'
  rw [Fintype.sum_sum_type]
  exact rate

end
end CliqueFreePacking.Drift
