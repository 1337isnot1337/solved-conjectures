import Conjectures.SudakovDegenerateRamsey.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Independent random labels

Every vertex gets a label, independently and with the same distribution `p`. The labellings form a
finite weighted space. We need the probability that distinct vertices get prescribed labels and
tail bounds for the number of vertices of a set with a given label.
-/

namespace SudakovDegenerateRamsey

open Finset

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V L : Type*} [Fintype V] [Fintype L]

/-- The probability of a labelling. -/
def lpr (p : L → ℝ) (l : V → L) : ℝ := ∏ v, p (l v)

variable {p : L → ℝ}

lemma lpr_nonneg (hp : ∀ a, 0 ≤ p a) (l : V → L) : 0 ≤ lpr p l := prod_nonneg fun v _ => hp (l v)

/-- The mean of a product of functions of the single labels. -/
lemma sum_lpr_mul_prod (g : V → L → ℝ) :
    ∑ l : V → L, lpr p l * ∏ v, g v (l v) = ∏ v, ∑ a, p a * g v a := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun l _ => by rw [lpr, ← prod_mul_distrib]

lemma sum_lpr (hp1 : ∑ a, p a = 1) : ∑ l : V → L, lpr p l = 1 := by
  have := sum_lpr_mul_prod (V := V) (p := p) fun _ _ => 1
  simpa [hp1] using this

/-- The entries of `y` have the labels `a`. -/
def Labelled {κ : Type*} (l : V → L) (y : κ → V) (a : κ → L) : Prop := ∀ k, l (y k) = a k

/-- The probability that distinct vertices get prescribed labels. -/
lemma sum_lpr_prescribed (hp1 : ∑ a, p a = 1) {κ : Type*} [Fintype κ] {y : κ → V}
    (hy : Function.Injective y) (a : κ → L) :
    ∑ l : V → L, (if Labelled l y a then lpr p l else 0) = ∏ k, p (a k) := by
  let g : V → L → ℝ := fun v b => if ∀ k, y k = v → b = a k then 1 else 0
  have h1 : ∀ l : V → L, (if Labelled l y a then lpr p l else 0) =
      lpr p l * ∏ v, g v (l v) := by
    intro l
    have h2 : ∏ v, g v (l v) = if Labelled l y a then 1 else 0 := by
      split_ifs with h
      · exact prod_eq_one fun v _ => ite_eq_left fun k hk => by rw [← hk]; exact h k
      · obtain ⟨k, hk⟩ := not_forall.mp h
        refine prod_eq_zero (mem_univ (y k)) (ite_eq_right fun h' => hk (h' k rfl))
    rw [h2]; split_ifs <;> simp
  rw [sum_congr rfl fun l _ => h1 l, sum_lpr_mul_prod]
  have h3 : ∀ v ∉ univ.image y, ∑ b, p b * g v b = 1 := by
    intro v hv
    rw [← hp1]
    refine sum_congr rfl fun b _ => ?_
    rw [show g v b = 1 from ite_eq_left fun k hk => absurd (mem_image.mpr ⟨k, mem_univ _, hk⟩) hv,
      mul_one]
  rw [← prod_subset (subset_univ (univ.image y)) fun v _ hv => h3 v hv,
    prod_image fun a _ b _ h => hy h]
  refine prod_congr rfl fun k _ => ?_
  rw [sum_eq_single (a k)]
  · rw [show g (y k) (a k) = 1 from ite_eq_left fun k' hk' => by rw [hy hk'], mul_one]
  · intro b _ hb
    rw [show g (y k) b = 0 from ite_eq_right fun h => hb (h k rfl), mul_zero]
  · simp

/-- The vertices of `B` with label `a`. -/
def cls (l : V → L) (a : L) (B : Finset V) : Finset V := {v ∈ B | l v = a}

lemma mem_cls {l : V → L} {a : L} {B : Finset V} {v : V} : v ∈ cls l a B ↔ v ∈ B ∧ l v = a := by
  simp [cls]

lemma cls_subset (l : V → L) (a : L) (B : Finset V) : cls l a B ⊆ B := filter_subset _ _

/-- The exponential moment of the number of labels `a`. -/
lemma sum_lpr_pow_card (hp1 : ∑ a, p a = 1) (B : Finset V) (a : L) (c : ℝ) :
    ∑ l : V → L, lpr p l * c ^ #(cls l a B) = (1 + p a * (c - 1)) ^ #B := by
  let g : V → L → ℝ := fun v b => if v ∈ B ∧ b = a then c else 1
  have h1 : ∀ l : V → L, c ^ #(cls l a B) = ∏ v, g v (l v) := by
    intro l
    have h2 : cls l a B = univ.filter fun v => v ∈ B ∧ l v = a := by ext v; simp [cls]
    rw [← prod_const, h2, prod_filter]
  simp only [h1]
  rw [sum_lpr_mul_prod, ← prod_subset (subset_univ B) fun v _ hv => ?_, ← prod_const]
  · refine prod_congr rfl fun v hv => ?_
    have h3 : ∀ b, p b * g v b = p b + if b = a then p a * (c - 1) else 0 := by
      intro b
      by_cases h : b = a
      · subst h; simp [g, hv]; ring
      · simp [g, h]
    simp only [h3, sum_add_distrib, hp1]; simp
  · simp [g, hv, hp1]

/-- The number of labels `a` in `B` is rarely below half of its mean. -/
lemma sum_lpr_lt_le (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (B : Finset V) (a : L) :
    ∑ l : V → L, (if (#(cls l a B) : ℝ) < p a / 2 * #B then lpr p l else 0) ≤
      Real.exp (-(p a * #B / 8)) := by
  have ha1 : p a ≤ 1 := hp1 ▸ single_le_sum (fun b _ => hp b) (mem_univ a)
  set x : ℝ := p a / 2 * #B with hx
  have hx0 : 0 ≤ x := mul_nonneg (div_nonneg (hp a) (by norm_num)) (by positivity)
  calc _ ≤ ∑ l : V → L, (2 : ℝ) ^ x * (lpr p l * (1 / 2) ^ #(cls l a B)) := by
        refine sum_le_sum fun l _ => ?_
        have h0 := lpr_nonneg hp l
        split_ifs with h
        · have h2 : (1 : ℝ) ≤ 2 ^ x * (1 / 2) ^ #(cls l a B) := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity), ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h.le
          calc lpr p l = lpr p l * 1 := (mul_one _).symm
            _ ≤ lpr p l * (2 ^ x * (1 / 2) ^ #(cls l a B)) := by gcongr
            _ = _ := by ring
        · positivity
    _ = 2 ^ x * (1 + p a * (1 / 2 - 1)) ^ #B := by rw [← mul_sum, sum_lpr_pow_card hp1]
    _ ≤ Real.exp (Real.log 2 * x) * Real.exp (-x) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        gcongr
        have h3 : 1 + p a * (1 / 2 - 1) ≤ Real.exp (-(p a / 2)) := by
          have := Real.add_one_le_exp (-(p a / 2)); linarith
        calc _ ≤ Real.exp (-(p a / 2)) ^ #B := by
              gcongr; linarith
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [hx]; ring
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h4 : Real.log 2 * x ≤ 3 / 4 * x := by
          gcongr; linarith [Real.log_two_lt_d9]
        have h5 : p a * #B / 8 = x / 4 := by rw [hx]; ring
        rw [h5]; linarith

/-- The number of labels `a` in `B` is rarely more than four times its mean. -/
lemma sum_lpr_gt_le (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (B : Finset V) (a : L) {y : ℝ}
    (hy : p a * #B ≤ y / 4) :
    ∑ l : V → L, (if y < (#(cls l a B) : ℝ) then lpr p l else 0) ≤ Real.exp (-(y / 4)) := by
  have hy0 : 0 ≤ y := by
    have : 0 ≤ p a * #B := mul_nonneg (hp a) (by positivity)
    linarith
  calc _ ≤ ∑ l : V → L, (2 : ℝ) ^ (-y) * (lpr p l * 2 ^ #(cls l a B)) := by
        refine sum_le_sum fun l _ => ?_
        have h0 := lpr_nonneg hp l
        split_ifs with h
        · have h2 : (1 : ℝ) ≤ 2 ^ (-y) * 2 ^ #(cls l a B) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
            exact Real.one_le_rpow (by norm_num) (by linarith)
          calc lpr p l = lpr p l * 1 := (mul_one _).symm
            _ ≤ lpr p l * (2 ^ (-y) * 2 ^ #(cls l a B)) := by gcongr
            _ = _ := by ring
        · positivity
    _ = 2 ^ (-y) * (1 + p a * (2 - 1)) ^ #B := by rw [← mul_sum, sum_lpr_pow_card hp1]
    _ ≤ Real.exp (Real.log 2 * (-y)) * Real.exp (y / 4) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        gcongr
        have h3 : 1 + p a * (2 - 1) ≤ Real.exp (p a) := by
          have := Real.add_one_le_exp (p a); linarith
        have h0 := hp a
        calc _ ≤ Real.exp (p a) ^ #B := by gcongr
          _ = Real.exp (p a * #B) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ _ := Real.exp_le_exp.mpr hy
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h4 : 1 / 2 * y ≤ Real.log 2 * y := by
          gcongr; linarith [Real.log_two_gt_d9]
        linarith

end

end SudakovDegenerateRamsey
