import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Independent cell sampling for correspondence packing

The finite product law gives the weighted loss estimate for each resource.
The empty rectangle estimate also holds after exposing any disjoint set of flags.
-/

namespace CliqueFreePacking.Sampling
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {p w : I → ℝ} {D c L : ℝ}

/-- Mass of an outcome of independent Bernoulli trials. -/
def law (p : I → ℝ) (ω : I → Bool) : ℝ :=
  ∏ i, if ω i then p i else 1 - p i

omit [DecidableEq I] in
theorem law_nonneg (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (ω : I → Bool) :
    0 ≤ law p ω := by
  apply prod_nonneg
  intro i _
  split
  · exact hp i
  · exact sub_nonneg.mpr (hp' i)

private theorem factor (g : I → Bool → ℝ) :
    (∑ ω : I → Bool, ∏ i, g i (ω i)) = ∏ i, (g i true + g i false) := by
  rw [← Fintype.prod_sum g]
  simp only [Fintype.sum_bool]

theorem law_sum (p : I → ℝ) : ∑ ω, law p ω = 1 := by
  simpa [law] using factor (fun i b => if b then p i else 1 - p i)

/-- Weighted sum of the sampled flags. -/
def loss (w : I → ℝ) (ω : I → Bool) : ℝ :=
  ∑ i, if ω i then w i else 0

private theorem exp_chord {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    exp x ≤ 1 + (exp 1 - 1) * x := by
  have he := convexOn_exp.2 (Set.mem_univ 1) (Set.mem_univ 0) h (sub_nonneg.mpr h')
    (show x + (1-x) = 1 by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, exp_zero] at he
  linarith

private theorem moment (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D) (hd : ∀ i, D * w i ≤ 1) :
    ∑ ω, law p ω * exp (D * loss w ω) ≤ exp ((exp 1 - 1) * D * ∑ i, w i * p i) := by
  let g (i : I) (b : Bool) :=
    (if b then p i else 1 - p i) * exp (D * if b then w i else 0)
  have he (ω : I → Bool) : law p ω * exp (D * loss w ω) = ∏ i, g i (ω i) := by
    rw [law, loss, mul_sum, exp_sum, ← prod_mul_distrib]
  simp_rw [he]
  rw [factor g, mul_sum, exp_sum]
  simp only [g, Bool.false_eq_true, ↓reduceIte, mul_zero, exp_zero, mul_one]
  apply prod_le_prod₀
  · exact fun i _ => add_nonneg (mul_nonneg (hp i) (exp_pos _).le) (sub_nonneg.mpr (hp' i))
  intro i _
  apply le_trans _ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left (exp_chord (mul_nonneg hD (hw i)) (hd i)) (hp i)]

/-- The exponential tail estimate before specializing the mean and threshold. -/
theorem loss_tail (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D) (hd : ∀ i, D * w i ≤ 1) (t : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => t < loss w ω), law p ω ≤
      exp (D * ((exp 1 - 1) * (∑ i, w i * p i) - t)) := by
  rw [mul_sub, exp_sub, le_div_iff₀ (exp_pos _), sum_mul]
  calc
    _ ≤ ∑ ω ∈ univ.filter (fun ω => t < loss w ω), law p ω * exp (D * loss w ω) := by
      refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
        (law_nonneg hp hp' ω)
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hω).2.le hD
    _ ≤ ∑ ω, law p ω * exp (D * loss w ω) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun ω _ _ => mul_nonneg (law_nonneg hp hp' ω) (exp_pos _).le)
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm D]
      exact moment hp hp' hw hD hd

/-- In the packing application, D is the reciprocal bound on a cell weight. -/
theorem loss_bound (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D) (hd : ∀ i, D * w i ≤ 1)
    (hm : ∑ i, w i * p i ≤ c / 4) :
    ∑ ω ∈ univ.filter (fun ω => c / 2 < loss w ω), law p ω ≤
      exp (-(3 - exp 1) * c * D / 4) := by
  refine (loss_tail hp hp' hw hD hd _).trans (exp_le_exp.mpr ?_)
  have he : 0 ≤ exp 1 - 1 := by linarith [add_one_le_exp 1]
  linarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hD he)]

/-- Events depending on disjoint sets of flags are independent. Swap the
coordinates outside S between two trials to split the joint event. -/
theorem law_independent (p : I → ℝ) (S : Finset I) (A B : Finset (I → Bool))
    (hA : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → ω ∈ A → ω' ∈ A)
    (hB : ∀ ω ω', (∀ i ∉ S, ω i = ω' i) → ω ∈ B → ω' ∈ B) :
    ∑ ω ∈ A ∩ B, law p ω = (∑ ω ∈ A, law p ω) * ∑ ω ∈ B, law p ω := by
  let swap (z : (I → Bool) × (I → Bool)) :=
    (fun i => if i ∈ S then z.1 i else z.2 i, fun i => if i ∈ S then z.2 i else z.1 i)
  have inv (z) : swap (swap z) = z := by
    ext i <;> by_cases hi : i ∈ S <;> simp [swap, hi]
  have hmul (U V : Finset (I → Bool)) :
      (∑ ω ∈ U, law p ω) * ∑ ω ∈ V, law p ω =
      ∑ z ∈ U ×ˢ V, law p z.1 * law p z.2 := by
    rw [sum_product, sum_mul_sum]
  rw [← mul_one (∑ ω ∈ A ∩ B, law p ω), ← law_sum p, hmul, hmul]
  refine sum_bij' (fun z _ => swap z) (fun z _ => swap z) ?_ ?_ (fun z _ => inv z)
    (fun z _ => inv z) ?_
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp (mem_product.mp hz).1
    exact mem_product.mpr ⟨hA _ _ (fun i hi => by simp [swap, hi]) ha,
      hB _ _ (fun i hi => by simp [swap, hi]) hb⟩
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_inter.mpr ⟨hA _ _ (fun i hi => by simp [swap, hi]) ha,
      hB _ _ (fun i hi => by simp [swap, hi]) hb⟩, mem_univ _⟩
  intro z _
  unfold law
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [swap, hi, mul_comm]

/-- Exact probability that none of the available cells is sampled. -/
theorem empty_exact (p : I → ℝ) (X : Finset I) :
    ∑ ω ∈ univ.filter (fun ω : I → Bool => ∀ i ∈ X, ω i = false), law p ω =
      ∏ i ∈ X, (1 - p i) := by
  let g (i : I) (b : Bool) := if b then (if i ∈ X then 0 else p i) else 1 - p i
  have he (ω : I → Bool) :
      (if ∀ i ∈ X, ω i = false then law p ω else 0) = ∏ i, g i (ω i) := by
    by_cases h : ∀ i ∈ X, ω i = false
    · rw [ite_eq_left h, law]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ X
      · simp [g, h i hi]
      · simp [g, hi]
    rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hb⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [g, hi, hb])).symm
  have hh (i) : g i true + g i false = if i ∈ X then 1 - p i else 1 := by
    by_cases hi : i ∈ X <;> simp [g, hi]
  rw [sum_filter]
  simp_rw [he]
  rw [factor g]
  simp_rw [hh]
  rw [← prod_filter, filter_mem_eq_of_subset (subset_univ X)]

theorem empty_bound (p : I → ℝ) (hp' : ∀ i, p i ≤ 1) (X : Finset I) :
    ∑ ω ∈ univ.filter (fun ω : I → Bool => ∀ i ∈ X, ω i = false), law p ω ≤
      exp (-(∑ i ∈ X, p i)) := by
  rw [empty_exact, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hp' i)) fun i _ => ?_
  linarith [add_one_le_exp (-p i)]

/-- For a fixed exposure of neighboring boards, X consists of the cells
still available in a rectangle with shorter side h. -/
theorem empty_rectangle (X : Finset I) (h : ℕ) (hL : 0 ≤ L)
    (hp' : ∀ i, L * w i ≤ 1) (hm : c * h / 2 ≤ ∑ i ∈ X, w i) :
    ∑ ω ∈ univ.filter (fun ω : I → Bool => ∀ i ∈ X, ω i = false), law (fun i => L * w i) ω ≤
      exp (-L * c * h / 2) := by
  refine (empty_bound _ hp' X).trans (exp_le_exp.mpr ?_)
  rw [← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hm hL]

/-- The joint form keeps the estimate valid for a prescribed exposure E
of probability zero. E may constrain any flags outside X. -/
theorem empty_rectangle_exposed (X : Finset I) (E : Finset (I → Bool))
    (hE : ∀ ω ω', (∀ i ∉ X, ω i = ω' i) → ω ∈ E → ω' ∈ E)
    (h : ℕ) (hL : 0 ≤ L) (hw : ∀ i, 0 ≤ w i)
    (hp' : ∀ i, L * w i ≤ 1) (hm : c * h / 2 ≤ ∑ i ∈ X, w i) :
    ∑ ω ∈ (univ.filter (fun ω : I → Bool => ∀ i ∈ X, ω i = false)) ∩ E, law (fun i => L * w i) ω ≤
      exp (-L * c * h / 2) * ∑ ω ∈ E, law (fun i => L * w i) ω := by
  rw [law_independent _ X _ E _ hE]
  · exact mul_le_mul_of_nonneg_right (empty_rectangle X h hL hp' hm)
      (sum_nonneg fun ω _ => law_nonneg (fun i => mul_nonneg hL (hw i)) hp' ω)
  intro ω ω' hω h
  exact mem_filter.mpr ⟨mem_univ _, fun i hi => (hω i hi).symm.trans ((mem_filter.mp h).2 i hi)⟩

section Resource
variable {A : Type*} (s : Finset A) (N : A → Finset I) (v : A → ℝ)

/-- Count the loss once per sampled neighbor, including repeats. -/
def neighborLoss (ω : I → Bool) : ℝ :=
  ∑ a ∈ s, v a * ∑ i ∈ N a, if ω i then (1 : ℝ) else 0

/-- Charge all loss from a given flag to its coefficient before applying
the tail estimate. The matching hypothesis will bound the coefficient. -/
private def coefficient (i : I) := ∑ a ∈ s.filter (fun a => i ∈ N a), v a

private theorem regroup (g : I → ℝ) :
    ∑ i, coefficient s N v i * g i = ∑ a ∈ s, v a * ∑ i ∈ N a, g i := by
  simp_rw [coefficient, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, filter_mem_eq_of_subset (subset_univ (N a)), mul_sum]

private theorem regroup_loss (ω : I → Bool) :
    loss (coefficient s N v) ω = neighborLoss s N v ω := by
  simpa [loss, neighborLoss, mul_ite] using regroup s N v (fun i => if ω i then 1 else 0)

/-- Each flag can occur for at most one cell of a resource, since
conflicts between any two boards form a matching. -/
theorem neighbor_loss_bound (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hv : ∀ a ∈ s, 0 ≤ v a) (hD : 0 ≤ D) (hd : ∀ a ∈ s, D * v a ≤ 1)
    (matching : ∀ a ∈ s, ∀ b ∈ s, ∀ i ∈ N a, i ∈ N b → a = b)
    (hm : ∑ a ∈ s, v a * ∑ i ∈ N a, p i ≤ c / 4) :
    ∑ ω ∈ univ.filter (fun ω => c / 2 < neighborLoss s N v ω), law p ω ≤
      exp (-(3 - exp 1) * c * D / 4) := by
  simp_rw [← regroup_loss]
  refine loss_bound hp hp' (fun i => sum_nonneg fun a ha => hv a (mem_filter.mp ha).1)
    hD ?_ ((regroup s N v p).trans_le hm)
  intro i
  unfold coefficient
  by_cases h : (s.filter fun a => i ∈ N a).Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨hs,hi⟩ := mem_filter.mp ha
    rw [sum_eq_single_of_mem a ha]
    · exact hd a hs
    intro b hb hne
    obtain ⟨hb',hi'⟩ := mem_filter.mp hb
    exact (hne (matching b hb' a hs i hi' hi)).elim
  simp [not_nonempty_iff_eq_empty.mp h]

/-- Total unavailable weight counts each lost cell only once. -/
def unavailable (ω : I → Bool) : ℝ :=
  ∑ a ∈ s.filter (fun a => ∃ i ∈ N a, ω i = true), v a

omit [Fintype I] [DecidableEq I] in
theorem unavailable_le (hv : ∀ a ∈ s, 0 ≤ v a) (ω : I → Bool) :
    unavailable s N v ω ≤ neighborLoss s N v ω := by
  rw [unavailable, sum_filter, neighborLoss]
  refine sum_le_sum fun a ha => ?_
  have h0 (i : I) (_ : i ∈ N a) : (0 : ℝ) ≤ if ω i then (1 : ℝ) else 0 := by
    split <;> norm_num
  split
  · rename_i h
    obtain ⟨i,hi,hb⟩ := h
    have hh := single_le_sum h0 hi
    rw [ite_eq_left hb] at hh
    exact le_mul_of_one_le_right (hv a ha) hh
  exact mul_nonneg (hv a ha) (sum_nonneg h0)

end Resource

/-- For the common sampling rate L, bound actual loss in a row or column
in terms of the weighted conflict sum in the completion hypothesis. -/
theorem resource_loss_bound (s : Finset I) (N : I → Finset I)
    (hw : ∀ i, 0 ≤ w i) (hL : 0 ≤ L) (hp' : ∀ i, L * w i ≤ 1)
    (hD : 0 ≤ D) (hd : ∀ a ∈ s, D * w a ≤ 1)
    (matching : ∀ a ∈ s, ∀ b ∈ s, ∀ i ∈ N a, i ∈ N b → a = b)
    (hm : L * ∑ a ∈ s, w a * ∑ i ∈ N a, w i ≤ c / 4) :
    ∑ ω ∈ univ.filter (fun ω => c / 2 < unavailable s N w ω), law (fun i => L * w i) ω ≤
      exp (-(3 - exp 1) * c * D / 4) := by
  have hp (i) := mul_nonneg hL (hw i)
  have hv (i) (_ : i ∈ s) := hw i
  have he : ∑ a ∈ s, w a * ∑ i ∈ N a, L * w i ≤ c / 4 := by
    refine le_trans (le_of_eq ?_) hm
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, mul_left_comm]
  refine le_trans ?_ (neighbor_loss_bound s N w hp hp' hv hD hd matching he)
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => law_nonneg hp hp' ω)
  exact monotone_filter_right _ (fun ω _ h => lt_of_lt_of_le h (unavailable_le s N w hv ω))

end
end CliqueFreePacking.Sampling
