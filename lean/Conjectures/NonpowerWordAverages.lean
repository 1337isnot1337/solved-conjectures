import Conjectures.NonpowerWordSwitch

/-! Uniform expectations and the laws of the two rows of cut colors.
One row of cuts comes from a single uniform vertex pulled back through all
the prefixes. The reference row uses independent vertices at all phases. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {X Y V C : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype C]

def uniformMean (f : X → ℝ) := (∑ x, f x) / Fintype.card X

theorem mean_const [Nonempty X] (r : ℝ) : uniformMean (fun _ : X => r) = r := by
  simp only [uniformMean, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem mean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem mean_add (f g : X → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  rw [uniformMean, sum_add_distrib, add_div]
  rfl

theorem mean_sub (f g : X → ℝ) :
    uniformMean (fun x => f x - g x) = uniformMean f - uniformMean g := by
  rw [uniformMean, sum_sub_distrib, sub_div]
  rfl

theorem mean_neg (f : X → ℝ) :
    uniformMean (fun x => - f x) = -uniformMean f := by
  simp only [uniformMean, sum_neg_distrib, neg_div]

theorem mean_smul (r : ℝ) (f : X → ℝ) :
    uniformMean (fun x => r * f x) = r * uniformMean f := by
  simp only [uniformMean, ← mul_sum, mul_div_assoc]

theorem mean_comm (f : X → Y → ℝ) :
    uniformMean (fun x => uniformMean (f x)) =
    uniformMean (fun y => uniformMean (fun x => f x y)) := by
  simp only [uniformMean, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

theorem mean_abs (f : X → ℝ) :
    |uniformMean f| ≤ uniformMean (fun x => |f x|) := by
  unfold uniformMean
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem mean_bound [Nonempty X] {f : X → ℝ} {K : ℝ} (h : ∀ x, |f x| ≤ K) :
    |uniformMean f| ≤ K :=
  (mean_abs f).trans ((mean_mono h).trans_eq (mean_const _))

theorem mean_diff [Nonempty X] {f g : X → ℝ} {K : ℝ} (h : ∀ x, |f x - g x| ≤ K) :
    |uniformMean f - uniformMean g| ≤ K := by
  rw [← mean_sub]
  exact mean_bound h

theorem mean_event (E : X → Prop) :
    uniformMean (fun x => if E x then 1 else 0) = fraction E := by
  simp [uniformMean, fraction, Fintype.card_subtype]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem row_mean [Nonempty V] (a : V → Fin n → C) (f : (Fin n → C) → ℝ) :
    uniformMean (fun v => f (a v)) = ∑ x, empirical a x * f x := by
  unfold uniformMean
  rw [← empirical_average a f, mul_div_cancel_left₀ _ (by positivity)]
  congr!

omit [Fintype C] [NeZero n] in
/-- Sampling independent vertices at the n phases gives the empirical product. -/
theorem independent_row (c : V → C) (z : Fin n → C) :
    empirical (fun x : Fin n → V => c ∘ x) z =
      ∏ i, ((∑ v, if c v = z i then (1 : ℝ) else 0) / Fintype.card V) := by
  unfold empirical
  rw [prod_div_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : c ∘ x = z
  · rw [ite_eq_left h]
    exact (prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

/-- A bounded test of one row costs at most twice its bound times the TV distance. -/
theorem phase_test [Nonempty V] (w : Fin n → Bool) (g : Bool → Equiv.Perm V) (c : V → C)
    (f : (Fin n → C) → ℝ) {M : ℝ} (hf : ∀ z, |f z| ≤ M) :
    |uniformMean (fun u => f (phaseArray w g c u)) -
      uniformMean (fun x : Fin n → V => f (c ∘ x))| ≤
      2 * M * phaseDistance (empirical (phaseArray w g c)) 0 := by
  rw [row_mean (phaseArray w g c), row_mean (fun x : Fin n → V => c ∘ x),
    ← sum_sub_distrib, phaseArray_distance]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show ∀ a : ℝ, 2 * M * (a / 2) = a * M by intro a; ring, sum_mul]
  apply sum_le_sum
  intro z _
  rw [← sub_mul, abs_mul, independent_row]
  exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)

/-- A two-sample comparison only needs a one-sample bound for arbitrary tests. -/
theorem double_test {T : Type*} [Nonempty X] [Nonempty Y]
    (a : X → T) (b : Y → T) (f : T → T → ℝ) {M D : ℝ}
    (hf : ∀ u v, |f u v| ≤ M)
    (h : ∀ φ : T → ℝ, (∀ t, |φ t| ≤ M) →
      |uniformMean (fun x => φ (a x)) - uniformMean (fun y => φ (b y))| ≤ D) :
    |uniformMean (fun x => uniformMean (fun z => f (a x) (a z))) -
      uniformMean (fun y => uniformMean (fun t => f (b y) (b t)))| ≤ D + D := by
  refine (abs_sub_le _ (uniformMean (fun x => uniformMean (fun t => f (a x) (b t)))) _).trans ?_
  apply add_le_add
  · exact mean_diff fun x => h (f (a x)) (hf (a x))
  · exact h (fun s => uniformMean (fun t => f s (b t)))
      (fun s => mean_bound (fun t => hf s (b t)))

theorem phase_pair_test [Nonempty V] (w : Fin n → Bool) (g : Bool → Equiv.Perm V) (c : V → C)
    (f : (Fin n → C) → (Fin n → C) → ℝ) {M : ℝ} (hf : ∀ x y, |f x y| ≤ M) :
    |uniformMean (fun u => uniformMean (fun v => f (phaseArray w g c u) (phaseArray w g c v))) -
      uniformMean (fun x : Fin n → V => uniformMean (fun y : Fin n → V => f (c ∘ x) (c ∘ y)))| ≤
      4 * M * phaseDistance (empirical (phaseArray w g c)) 0 := by
  refine (double_test (phaseArray w g c) (fun x : Fin n → V => c ∘ x) f hf
    (fun φ hφ => phase_test w g c φ hφ)).trans_eq ?_
  ring

end
end FerayNonpower
