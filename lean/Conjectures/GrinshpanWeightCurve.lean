import Conjectures.GrinshpanPotential
import Conjectures.GrinshpanWeinstein

/-!
# Weight curves from the Weinstein coefficients

For b = 0 take the upper tail of degree p+m starting at p+j.
For b = 1 use degree p+m-1 starting at p+j-1, multiplied by exp t.
The derivative identity for two adjacent modes telescopes along the
tail. Both differential systems thus follow from the same recurrence.
-/

namespace Grinshpan.Flow.Weinstein
open Finset Filter Real Generating
open scoped Topology
noncomputable section

variable {n k p m : ℕ} {t : ℝ}

/-- Include the kth mode and all larger nonnegative modes. -/
def tail (n k : ℕ) (t : ℝ) := ∑ i ∈ Ico k (n+1), W n i t

theorem tail_zero (hk : n < k) (t : ℝ) : tail n k t = 0 := by
  rw [tail,Ico_eq_empty_of_le hk,sum_empty]

theorem tail_next (n k : ℕ) (t : ℝ) : tail n k t = W n k t + tail n (k+1) t := by
  by_cases hk : k < n+1
  · exact sum_eq_sum_Ico_succ_bot hk _
  rw [tail_zero (by omega : n < k),tail_zero (by omega : n < k+1),
    support (Or.inr (by omega : (n:ℤ) < k))]
  ring

private theorem adjacent_tail (n k : ℕ) (t : ℝ) :
    tail n k t + tail n (k+1) t =
    (W n k t + W n (k+1:ℕ) t) + (tail n (k+1) t + tail n (k+2) t) := by
  rw [tail_next n k,tail_next n (k+1)]
  ring

theorem tail_terminal (hk : k ≤ n+1) :
    tail n k 0 + tail n (k+1) 0 = ((n+1-k:ℕ):ℝ) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [tail_zero (by omega : n < n+1),tail_zero (by omega : n < n+1+1)]
    simp
  | of_succ k hk ih =>
    have he := terminal n k
    rw [ite_eq_left (by omega)] at he
    rw [adjacent_tail,ih,Nat.cast_succ,he,
      show n+1-k = (n+1-(k+1))+1 by omega,Nat.cast_succ,add_comm]

theorem tail_derivative (hk : k ≤ n+1) (t : ℝ) :
    HasDerivAt (fun x => tail n k x + tail n (k+1) x) ((k:ℝ) * W n k t) t := by
  induction hk using Nat.decreasingInduction with
  | self =>
    simp only [tail_zero (by omega : n < n+1),tail_zero (by omega : n < n+1+1),
      support (Or.inr (by omega : (n:ℤ) < ((n+1:ℕ):ℤ))),mul_zero]
    exact hasDerivAt_const _ _
  | of_succ k _ ih =>
    have hd := derivative n k t
    rw [← Nat.cast_succ,Int.cast_natCast] at hd
    simp only [adjacent_tail n k]
    convert hd.add ih using 1
    push_cast
    ring

theorem tail_smooth (n k : ℕ) : ContDiff ℝ 1 (tail n k) := by
  unfold tail
  exact ContDiff.sum fun i _ => smooth n i

theorem tail_decay (n : ℕ) (hk : 0 < k) : Tendsto (tail n k) atBot (𝓝 0) := by
  have he (i : ℕ) (hi : i ∈ Ico k (n+1)) : Tendsto (W n i) atBot (𝓝 0) :=
    decay n (by have := mem_Ico.mp hi; omega)
  unfold tail
  simpa only [sum_const_zero] using tendsto_finsetSum _ he

theorem tail_nonneg (hw : Nonnegative) (ht : t ≤ 0) (n k : ℕ) :
    0 ≤ tail n k t := sum_nonneg fun i _ => hw n i t ht

def weights (a m : ℕ) (g : ℝ → ℝ) (t : ℝ) (j : ℕ) := g t * tail (a+m) (a+j) t

theorem ordered (hw : Nonnegative) (ht : t ≤ 0) {g : ℝ → ℝ} (hg : 0 ≤ g t)
    (a m : ℕ) : Weights (weights a m g t) m := by
  constructor
  · rw [weights,tail_zero (by omega : a+m < a+(m+1)),mul_zero]
  intro j _
  rw [weights,weights,← add_assoc a j,tail_next (a+m) (a+j) t]
  exact ⟨mul_nonneg hg (tail_nonneg hw ht _ _),
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hw _ _ t ht)) hg⟩

private theorem curve {a : ℕ} {D : Parameters} {g : ℝ → ℝ} {b : ℝ}
    (hw : Nonnegative) (ha : 0 < a) (hg : ContDiff ℝ 1 g)
    (hg' : ∀ x, HasDerivAt g (b*g x) x) (hg₀ : g 0 = 1)
    (hpos : ∀ x ≤ 0, 0 ≤ g x) {u : ℝ} (hu : Tendsto g atBot (𝓝 u))
    (hd : ∀ j, D.d j = a+(j:ℝ)+b) (he : ∀ j, D.e j = a+(j:ℝ)-b) (m : ℕ) :
    WeightCurve D m (weights a m g) := by
  constructor
  · intro j _ x _
    exact (hg.mul (tail_smooth (a+m) (a+j))).contDiffOn.absolutelyContinuousOnInterval
  · intro j _
    simpa only [weights,mul_zero] using hu.mul (tail_decay (a+m) (by omega : 0 < a+j))
  · intro j hj
    rw [weights,weights,hg₀,one_mul,one_mul,← add_assoc a j,
      tail_terminal (by omega : a+j ≤ a+m+1),show a+m+1-(a+j) = m-j+1 by omega,
      Nat.cast_succ]
  · refine Filter.Eventually.of_forall fun t ht => ⟨ordered hw ht (hpos t ht) a m,?_⟩
    intro j hj
    simp only [weights,← add_assoc a j,← mul_add]
    have h := (hg' t).mul (tail_derivative (by omega : a+j ≤ a+m+1) t)
    convert h using 1
    rw [hd,he,tail_next (a+m) (a+j) t]
    push_cast
    ring

/-- The b = 0 curve for all positive degrees. -/
theorem direct_curve (hw : Nonnegative) (hp : 0 < p) (m : ℕ) :
    WeightCurve (scaledData hp) m (weights p m (fun _ => 1)) := by
  refine curve (b := 0) hw hp contDiff_const (fun x => ?_) rfl
    (fun _ _ => zero_le_one) tendsto_const_nhds ?_ ?_ m
  · rw [zero_mul]
    exact hasDerivAt_const _ _
  · intro j
    rw [add_zero]
    rfl
  · intro j
    rw [sub_zero]
    rfl

/-- The b = 1 curve for every degree to which the allocation applies. -/
theorem removed_curve (hw : Nonnegative) (hp : 3 ≤ p) (m : ℕ) :
    WeightCurve (data hp) m (weights (p-1) m exp) := by
  refine curve (b := 1) hw (by omega) Real.contDiff_exp
    (fun x => by rw [one_mul]; exact Real.hasDerivAt_exp x)
    exp_zero (fun x _ => (exp_pos x).le) tendsto_exp_atBot ?_ ?_ m
  · intro j
    simp [data,Scalar.d,Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  · intro j
    simp [data,Scalar.e,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 2 ≤ p)]
    ring

open PowerSeries Radial MeasureTheory

/-- The weight hypotheses have been reduced to Weinstein nonnegativity. -/
theorem polynomial {P n : ℕ} {f : ℝ → Series} (hw : Nonnegative) (hf : LocallyAC f)
    (ha : ∀ t ≤ 0, ∃ G d, Approximates G d (f t))
    (hr : ∀ t ≤ 0, ∃ c e, c^2 = quotient (f t) ∧ Root.Hyp c e (coeff 2 (f t) / 2))
    (hpde : ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ l : ℂ, ‖l‖ = 1 ∧ evolve l t f = (1+C l*X)*f t)
    (ho : ∀ p j, 0 < p → Outer p j →
      ‖coeff j (row (f 0) (rev (f 0)) p)‖ ≤ coeff j (target p))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C (f 0))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (f 0))‖ :=
  hf.polynomial ha hr hpde (fun _ hp m => ⟨_,direct_curve hw hp m⟩)
    (fun _ hp m _ => ⟨_,removed_curve hw hp m⟩) ho q hq hn

end
end Grinshpan.Flow.Weinstein
