import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random subsets of a finite set

`Ex q f` is the expectation of `f F`, where the random set `F` contains each element of a finite
type independently with probability `q`.  It is a finite sum.  All distributional identities are
derived from the expectation of a product (`Ex_prod`).
-/

open Finset

namespace RandomGraphRigidity

/-- The indicator of a proposition, as a real number. -/
noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_true hP, ind_true (h hP)]
  · rw [ind_false hP]; exact ind_nonneg Q
theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]
theorem ind_not (P : Prop) : ind (¬ P) = 1 - ind P := by
  by_cases h : P <;> simp [ind, h]
theorem ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  by_cases h : P <;> by_cases h' : Q <;> simp [ind, h, h']

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The probability of the set `F`. -/
def wt (q : ℝ) (F : Finset α) : ℝ := ∏ e, if e ∈ F then q else 1 - q

/-- The expectation of `f` at a random set with density `q`. -/
def Ex (q : ℝ) (f : Finset α → ℝ) : ℝ := ∑ F, wt q F * f F

/-- The probability of an event. -/
noncomputable def Pr (q : ℝ) (A : Finset α → Prop) : ℝ := Ex q fun F => ind (A F)

theorem wt_eq (q : ℝ) (F : Finset α) : wt q F = q ^ #F * (1 - q) ^ (Fintype.card α - #F) := by
  rw [wt, Finset.prod_ite]
  simp only [prod_const, Finset.filter_mem_eq_inter, univ_inter]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, univ_inter, ← Finset.compl_eq_univ_sdiff,
    card_compl]

theorem wt_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (F : Finset α) : 0 ≤ wt q F :=
  Finset.prod_nonneg fun e _ => by split_ifs <;> linarith

/-- The expectation of a product over the elements. -/
theorem Ex_prod (q : ℝ) (a b : α → ℝ) :
    Ex q (fun F : Finset α => ∏ e, if e ∈ F then a e else b e) =
      ∏ e, (q * a e + (1 - q) * b e) := by
  rw [Finset.prod_add, Ex, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [wt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl F, Finset.compl_eq_univ_sdiff]
  congr 1
  · exact Finset.prod_congr rfl fun e he => by simp [he]
  · exact Finset.prod_congr rfl fun e he => by simp [(Finset.mem_sdiff.1 he).2]

theorem Ex_const (q c : ℝ) : Ex q (fun _ : Finset α => c) = c := by
  have h := Ex_prod q (fun _ : α => 1) (fun _ => 1)
  simp only [ite_self, prod_const_one, mul_one, add_sub_cancel] at h
  have : Ex q (fun _ : Finset α => c) = Ex q (fun _ : Finset α => 1) * c := by
    simp only [Ex, mul_one, Finset.sum_mul]
  rw [this, h, one_mul]

theorem Ex_add (q : ℝ) (f g : Finset α → ℝ) : Ex q (fun F => f F + g F) = Ex q f + Ex q g := by
  simp only [Ex, mul_add, Finset.sum_add_distrib]

theorem Ex_sub (q : ℝ) (f g : Finset α → ℝ) : Ex q (fun F => f F - g F) = Ex q f - Ex q g := by
  simp only [Ex, mul_sub, Finset.sum_sub_distrib]

theorem Ex_mul_left (q c : ℝ) (f : Finset α → ℝ) : Ex q (fun F => c * f F) = c * Ex q f := by
  simp only [Ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun F _ => by ring

theorem Ex_sum {ι : Type*} (q : ℝ) (s : Finset ι) (f : ι → Finset α → ℝ) :
    Ex q (fun F => ∑ i ∈ s, f i F) = ∑ i ∈ s, Ex q (f i) := by
  simp only [Ex, Finset.mul_sum]
  exact Finset.sum_comm

theorem Ex_mono {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {f g : Finset α → ℝ} (h : ∀ F, f F ≤ g F) :
    Ex q f ≤ Ex q g :=
  Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (h F) (wt_nonneg h0 h1 F)

theorem Ex_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {f : Finset α → ℝ} (h : ∀ F, 0 ≤ f F) :
    0 ≤ Ex q f :=
  Finset.sum_nonneg fun F _ => mul_nonneg (wt_nonneg h0 h1 F) (h F)

/-- The Cauchy–Schwarz inequality. -/
theorem Ex_mul_sq_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (f g : Finset α → ℝ) :
    Ex q (fun F => f F * g F) ^ 2 ≤ Ex q (fun F => f F ^ 2) * Ex q (fun F => g F ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun F : Finset α => √(wt q F) * f F)
    (fun F => √(wt q F) * g F)
  have e : ∀ F : Finset α, √(wt q F) * √(wt q F) = wt q F := fun F =>
    Real.mul_self_sqrt (wt_nonneg h0 h1 F)
  have h1 : Ex q (fun F => f F * g F) = ∑ F, √(wt q F) * f F * (√(wt q F) * g F) :=
    Finset.sum_congr rfl fun F _ => by linear_combination -(f F * g F) * e F
  have h2 : ∀ f : Finset α → ℝ, Ex q (fun F => f F ^ 2) = ∑ F, (√(wt q F) * f F) ^ 2 := fun f =>
    Finset.sum_congr rfl fun F _ => by linear_combination -(f F ^ 2) * e F
  rw [h1, h2, h2]
  exact h

/-! ## Distributions -/

theorem ind_eq_prod (F H : Finset α) :
    ind (F = H) = ∏ e, if e ∈ F then ind (e ∈ H) else ind (e ∉ H) := by
  by_cases h : F = H
  · subst h
    rw [ind_true rfl]
    exact (Finset.prod_eq_one fun e _ => by split_ifs with h <;> simp [ind, h]).symm
  · rw [ind_false h]
    have : ∃ e, ¬ (e ∈ F ↔ e ∈ H) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    obtain ⟨e, he⟩ := this
    refine (Finset.prod_eq_zero (Finset.mem_univ e) ?_).symm
    by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ H <;> simp_all [ind]

theorem wt_eq_ind (q : ℝ) (H : Finset α) :
    ∏ e, (q * ind (e ∈ H) + (1 - q) * ind (e ∉ H)) = wt q H :=
  Finset.prod_congr rfl fun e _ => by by_cases h : e ∈ H <;> simp [ind, h]

/-- A function of a random set, expanded over the values of a map. -/
theorem Ex_comp (q : ℝ) (T : Finset α → Finset β) (f : Finset β → ℝ) :
    Ex q (fun F => f (T F)) = ∑ H, Ex q (fun F => ind (T F = H)) * f H := by
  simp only [Ex, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.sum_eq_single (T F)]
  · rw [ind_true rfl]; ring
  · intro H _ hH
    rw [ind_false (Ne.symm hH)]; ring
  · simp

/-- The union of two independent random sets. -/
theorem Ex_union {p q r : ℝ} (h : 1 - r = (1 - p) * (1 - q)) (f : Finset α → ℝ) :
    Ex p (fun F => Ex q fun G => f (F ∪ G)) = Ex r f := by
  have h1 : ∀ F, Ex q (fun G => f (F ∪ G)) =
      ∑ H, (∏ e, if e ∈ F then ind (e ∈ H) else (q * ind (e ∈ H) + (1 - q) * ind (e ∉ H)))
        * f H := by
    intro F
    rw [Ex_comp q (fun G => F ∪ G) f]
    refine Finset.sum_congr rfl fun H _ => ?_
    congr 1
    have := Ex_prod q (fun e => ind (e ∈ H)) (fun e => if e ∈ F then ind (e ∈ H) else ind (e ∉ H))
    rw [show (fun G => ind (F ∪ G = H)) = fun G : Finset α => ∏ e, if e ∈ G then ind (e ∈ H) else
      (if e ∈ F then ind (e ∈ H) else ind (e ∉ H)) from ?_, this]
    · refine Finset.prod_congr rfl fun e _ => ?_
      split_ifs <;> ring
    · funext G
      rw [ind_eq_prod]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ G <;> simp [h1, h2]
  simp only [h1, Ex_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  have h2 := Ex_prod p (fun e => ind (e ∈ H)) (fun e => q * ind (e ∈ H) + (1 - q) * ind (e ∉ H))
  have h3 : Ex p (fun F => (∏ e, if e ∈ F then ind (e ∈ H) else
      (q * ind (e ∈ H) + (1 - q) * ind (e ∉ H))) * f H) = f H * Ex p (fun F => ∏ e,
      if e ∈ F then ind (e ∈ H) else (q * ind (e ∈ H) + (1 - q) * ind (e ∉ H))) := by
    rw [← Ex_mul_left]; congr 1; funext F; ring
  rw [h3, h2, ← wt_eq_ind, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have hr : r = 1 - (1 - p) * (1 - q) := by linarith
  subst hr
  ring

/-- The trace of a random set on a subset, seen through an injection. -/
theorem Ex_preimage (q : ℝ) {g : β → α} (hg : Function.Injective g) (f : Finset β → ℝ) :
    Ex q (fun F : Finset α => f (univ.filter fun b => g b ∈ F)) = Ex q f := by
  rw [Ex_comp q (fun F : Finset α => univ.filter fun b => g b ∈ F) f]
  refine Finset.sum_congr rfl fun H _ => ?_
  congr 1
  have h1 : ∀ F : Finset α, ind ((univ.filter fun b => g b ∈ F) = H) =
      ∏ e, if e ∈ F then (if e ∈ univ.image g then ind (e ∈ H.image g) else 1) else
        (if e ∈ univ.image g then ind (e ∉ H.image g) else 1) := by
    intro F
    rw [ind_eq_prod, ← Finset.prod_subset (Finset.subset_univ (univ.image g)),
      Finset.prod_image fun a _ b _ h => hg h]
    · refine Finset.prod_congr rfl fun b _ => ?_
      simp [hg.eq_iff]
    · intro e _ he
      simp only [he, ite_false, ite_self]
  simp only [h1]
  rw [Ex_prod, ← wt_eq_ind, ← Finset.prod_subset (Finset.subset_univ (univ.image g)),
      Finset.prod_image fun a _ b _ h => hg h]
  · refine Finset.prod_congr rfl fun b _ => ?_
    simp [hg.eq_iff]
  · intro e _ he
    simp only [he, ite_false]; ring

/-- Conditioning on the event that a set is avoided. -/
theorem Ex_avoid (q : ℝ) (A : Finset α) (f : Finset α → ℝ) :
    Ex q (fun F => f F * ind (Disjoint F A)) = (1 - q) ^ #A * Ex q fun F => f (F \ A) := by
  have h1 : ∀ F, f F * ind (Disjoint F A) = ∑ H, ind (F = H) * ind (Disjoint F A) * f H := by
    intro F
    rw [Finset.sum_eq_single F]
    · rw [ind_true rfl]; ring
    · intro H _ hH; rw [ind_false (Ne.symm hH)]; ring
    · simp
  simp only [h1, Ex_sum]
  rw [Ex_comp q (fun F => F \ A) f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hd : ∀ F : Finset α, ind (Disjoint F A) = ∏ e, if e ∈ F then ind (e ∉ A) else 1 := by
    intro F
    by_cases h : Disjoint F A
    · rw [ind_true h]
      refine (Finset.prod_eq_one fun e _ => ?_).symm
      split_ifs with he
      · exact ind_true (Finset.disjoint_left.1 h he)
      · rfl
    · rw [ind_false h]
      obtain ⟨e, he, he'⟩ := Finset.not_disjoint_iff.1 h
      exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, he', ind])).symm
  have h2 : Ex q (fun F => ind (F = H) * ind (Disjoint F A) * f H) =
      f H * Ex q fun F => ∏ e, if e ∈ F then ind (e ∈ H) * ind (e ∉ A) else ind (e ∉ H) := by
    rw [← Ex_mul_left]; congr 1; funext F
    rw [hd, ind_eq_prod, ← Finset.prod_mul_distrib, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun e _ => by split_ifs <;> ring
  have h3 : Ex q (fun F => ind (F \ A = H)) = Ex q fun F => ∏ e, if e ∈ F then
      (if e ∈ A then ind (e ∉ H) else ind (e ∈ H)) else ind (e ∉ H) := by
    congr 1; funext F
    rw [ind_eq_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ A <;> simp [h1, h2]
  rw [h2, h3, Ex_prod, Ex_prod, mul_comm (f H), ← mul_assoc]
  congr 1
  have h4 : (1 - q) ^ #A = ∏ e, if e ∈ A then 1 - q else 1 := by
    rw [Finset.prod_ite_mem, univ_inter, prod_const]
  rw [h4, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ H <;> simp [h1, h2, ind]

/-- An element is in the random set independently of the rest. -/
theorem Ex_mem (q : ℝ) (e : α) (f : Finset α → ℝ) :
    Ex q (fun F => ind (e ∈ F) * f (F \ {e})) = q * Ex q fun F => f (F \ {e}) := by
  have h := Ex_avoid q {e} fun F => f (F \ {e})
  simp only [sdiff_sdiff, sup_idem, card_singleton, pow_one, Finset.disjoint_singleton_right,
    ind_not] at h
  have h2 : Ex q (fun F => ind (e ∈ F) * f (F \ {e})) =
      Ex q (fun F => f (F \ {e})) - Ex q fun F => f (F \ {e}) * (1 - ind (e ∈ F)) := by
    rw [← Ex_sub]; congr 1; funext F; ring
  rw [h2, h]; ring

/-- The parts of a random set inside and outside of `A` are independent. -/
theorem Ex_split (q : ℝ) (A : Finset α) (f : Finset α → ℝ) :
    Ex q (fun F => Ex q fun G => f ((F ∩ A) ∪ (G \ A))) = Ex q f := by
  have h1 : ∀ F, Ex q (fun G => f ((F ∩ A) ∪ (G \ A))) =
      ∑ H, f H * ∏ e, if e ∈ F then (if e ∈ A then ind (e ∈ H) else
          (q * ind (e ∈ H) + (1 - q) * ind (e ∉ H))) else (if e ∈ A then ind (e ∉ H) else
          (q * ind (e ∈ H) + (1 - q) * ind (e ∉ H))) := by
    intro F
    rw [Ex_comp q (fun G => (F ∩ A) ∪ (G \ A)) f]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [mul_comm]
    congr 1
    have := Ex_prod q (fun e => if e ∈ A then (if e ∈ F then ind (e ∈ H) else ind (e ∉ H)) else
      ind (e ∈ H)) (fun e => if e ∈ A then (if e ∈ F then ind (e ∈ H) else ind (e ∉ H)) else
      ind (e ∉ H))
    rw [show (fun G => ind ((F ∩ A) ∪ (G \ A) = H)) = fun G : Finset α => ∏ e, if e ∈ G then
      (if e ∈ A then (if e ∈ F then ind (e ∈ H) else ind (e ∉ H)) else ind (e ∈ H)) else
      (if e ∈ A then (if e ∈ F then ind (e ∈ H) else ind (e ∉ H)) else ind (e ∉ H)) from ?_, this]
    · refine Finset.prod_congr rfl fun e _ => ?_
      split_ifs <;> ring
    · funext G
      rw [ind_eq_prod]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ G <;> by_cases h3 : e ∈ A <;> simp [h1, h2, h3]
  simp only [h1, Ex_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Ex_mul_left, Ex_prod, mul_comm, ← wt_eq_ind]
  congr 1
  exact Finset.prod_congr rfl fun e _ => by split_ifs <;> ring

/-- Expectations of increasing functions increase with the density. -/
theorem Ex_mono_param {p r : ℝ} (h0 : 0 ≤ p) (hpr : p ≤ r) (h1 : r ≤ 1) {f : Finset α → ℝ}
    (hf : ∀ F G, F ⊆ G → f F ≤ f G) : Ex p f ≤ Ex r f := by
  rcases eq_or_lt_of_le (hpr.trans h1) with hp | hp
  · have : p = r := le_antisymm hpr (by linarith)
    rw [this]
  have hp' : 0 < 1 - p := by linarith
  have hq : 1 - r = (1 - p) * (1 - (r - p) / (1 - p)) := by field_simp; ring
  have hq0 : 0 ≤ (r - p) / (1 - p) := div_nonneg (by linarith) hp'.le
  have hq1 : (r - p) / (1 - p) ≤ 1 := (div_le_one hp').2 (by linarith)
  rw [← Ex_union hq f]
  refine Ex_mono h0 hp.le fun F => ?_
  rw [← Ex_const (α := α) ((r - p) / (1 - p)) (f F)]
  exact Ex_mono hq0 hq1 fun G => hf _ _ Finset.subset_union_left

/-! ## Probabilities -/

section Events

variable {q : ℝ}

theorem Pr_le_one (h0 : 0 ≤ q) (h1 : q ≤ 1) (A : Finset α → Prop) : Pr q A ≤ 1 :=
  (Ex_mono h0 h1 fun F => ind_le_one (A F)).trans_eq (Ex_const q 1)

theorem Pr_mono (h0 : 0 ≤ q) (h1 : q ≤ 1) {A B : Finset α → Prop} (h : ∀ F, A F → B F) :
    Pr q A ≤ Pr q B := Ex_mono h0 h1 fun F => ind_mono (h F)

theorem Pr_not (A : Finset α → Prop) : Pr q (fun F => ¬ A F) = 1 - Pr q A := by
  simp only [Pr, ind_not]
  rw [Ex_sub, Ex_const]

theorem Pr_or_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B : Finset α → Prop) :
    Pr q (fun F => A F ∨ B F) ≤ Pr q A + Pr q B := by
  rw [Pr, Pr, Pr, ← Ex_add]
  exact Ex_mono h0 h1 fun F => ind_or_le _ _

theorem Pr_exists_le {ι : Type*} (h0 : 0 ≤ q) (h1 : q ≤ 1) (s : Finset ι)
    (A : ι → Finset α → Prop) : Pr q (fun F => ∃ i ∈ s, A i F) ≤ ∑ i ∈ s, Pr q (A i) := by
  unfold Pr
  rw [← Ex_sum]
  refine Ex_mono h0 h1 fun F => ?_
  by_cases h : ∃ i ∈ s, A i F
  · obtain ⟨i, hi, hA⟩ := h
    rw [ind_true ⟨i, hi, hA⟩, ← ind_true hA]
    exact Finset.single_le_sum (f := fun i => ind (A i F)) (fun j _ => ind_nonneg _) hi
  · rw [ind_false h]
    exact Finset.sum_nonneg fun j _ => ind_nonneg _

/-- Markov's inequality. -/
theorem Pr_markov (h0 : 0 ≤ q) (h1 : q ≤ 1) {f : Finset α → ℝ} (hf : ∀ F, 0 ≤ f F) {t : ℝ}
    (ht : 0 < t) : Pr q (fun F => t ≤ f F) ≤ Ex q f / t := by
  rw [le_div_iff₀ ht, mul_comm, Pr, ← Ex_mul_left]
  refine Ex_mono h0 h1 fun F => ?_
  by_cases h : t ≤ f F
  · rw [ind_true h, mul_one]; exact h
  · rw [ind_false h, mul_zero]; exact hf F

/-- The probability that `A` is contained in the random set and `B` is avoided. -/
theorem Pr_pattern (q : ℝ) {A B : Finset α} (hAB : Disjoint A B) :
    Pr q (fun F => A ⊆ F ∧ Disjoint F B) = q ^ #A * (1 - q) ^ #B := by
  have h1 : ∀ F, ind (A ⊆ F ∧ Disjoint F B) =
      ∏ e, if e ∈ F then ind (e ∉ B) else ind (e ∉ A) := by
    intro F
    by_cases h : A ⊆ F ∧ Disjoint F B
    · rw [ind_true h]
      refine (Finset.prod_eq_one fun e _ => ?_).symm
      split_ifs with he
      · exact ind_true (Finset.disjoint_left.1 h.2 he)
      · exact ind_true fun hA => he (h.1 hA)
    · rw [ind_false h]
      have : (∃ e ∈ A, e ∉ F) ∨ ∃ e ∈ F, e ∈ B := by
        by_contra hc
        push Not at hc
        exact h ⟨hc.1, Finset.disjoint_left.2 hc.2⟩
      obtain ⟨e, he, he'⟩ | ⟨e, he, he'⟩ := this
      · exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, he', ind])).symm
      · exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he, he', ind])).symm
  have h2 : ∀ (c : ℝ) (A : Finset α), c ^ #A = ∏ e, if e ∈ A then c else 1 := fun c A => by
    rw [Finset.prod_ite_mem, univ_inter, prod_const]
  simp only [Pr, h1]
  rw [Ex_prod, h2, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases hA : e ∈ A
  · simp [hA, Finset.disjoint_left.1 hAB hA, ind]
  · by_cases hB : e ∈ B <;> simp [hA, hB, ind]

/-- The exponential moment of the number of elements in `S`. -/
theorem Ex_exp_le (h0 : 0 ≤ q) (hq : q ≤ 1) (S : Finset α) (t : ℝ) :
    Ex q (fun F => Real.exp (t * #(F ∩ S))) ≤ Real.exp (q * (Real.exp t - 1) * #S) := by
  have h1 : ∀ F : Finset α, Real.exp (t * #(F ∩ S)) =
      ∏ e, if e ∈ F then (if e ∈ S then Real.exp t else 1) else 1 := by
    intro F
    rw [Finset.prod_ite_mem, univ_inter, Finset.prod_ite_mem, prod_const, ← Real.exp_nat_mul,
      mul_comm]
  simp only [h1]
  rw [Ex_prod]
  have h2 : Real.exp (q * (Real.exp t - 1) * #S) =
      ∏ e, if e ∈ S then Real.exp (q * (Real.exp t - 1)) else 1 := by
    rw [Finset.prod_ite_mem, univ_inter, prod_const, ← Real.exp_nat_mul, mul_comm]
  rw [h2]
  refine Finset.prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_
  · split_ifs
    · linarith [mul_nonneg h0 (Real.exp_pos t).le]
    · linarith
  · split_ifs
    · linarith [Real.add_one_le_exp (q * (Real.exp t - 1))]
    · linarith

/-- Chernoff bound for the lower tail. -/
theorem Pr_card_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (S : Finset α) {t m : ℝ} (ht : 0 ≤ t) :
    Pr q (fun F => (#(F ∩ S) : ℝ) ≤ m) ≤
      Real.exp (t * m - q * (1 - Real.exp (-t)) * #S) := by
  have h2 := Ex_exp_le h0 h1 S (-t)
  have h3 : Pr q (fun F => (#(F ∩ S) : ℝ) ≤ m) ≤
      Real.exp (t * m) * Ex q (fun F => Real.exp (-t * #(F ∩ S))) := by
    rw [Pr, ← Ex_mul_left]
    refine Ex_mono h0 h1 fun F => ?_
    rw [← Real.exp_add]
    by_cases h : (#(F ∩ S) : ℝ) ≤ m
    · rw [ind_true h]
      exact Real.one_le_exp (by nlinarith)
    · rw [ind_false h]; positivity
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

/-- Chernoff bound for the upper tail. -/
theorem Pr_le_card (h0 : 0 ≤ q) (h1 : q ≤ 1) (S : Finset α) {t m : ℝ} (ht : 0 ≤ t) :
    Pr q (fun F => m ≤ (#(F ∩ S) : ℝ)) ≤
      Real.exp (q * (Real.exp t - 1) * #S - t * m) := by
  have h2 := Ex_exp_le h0 h1 S t
  have h3 : Pr q (fun F => m ≤ (#(F ∩ S) : ℝ)) ≤
      Real.exp (-(t * m)) * Ex q (fun F => Real.exp (t * #(F ∩ S))) := by
    rw [Pr, ← Ex_mul_left]
    refine Ex_mono h0 h1 fun F => ?_
    rw [← Real.exp_add]
    by_cases h : m ≤ (#(F ∩ S) : ℝ)
    · rw [ind_true h]
      exact Real.one_le_exp (by nlinarith)
    · rw [ind_false h]; positivity
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]; congr 1; ring

/-- The union bound that replaces the exposure of random pairs one by one.  If the random set
contains a small set `X` and avoids the large set `Z X`, the event is unlikely. -/
theorem Pr_greedy (h0 : 0 ≤ q) (h1 : q ≤ 1) (S : Finset α) (Z : Finset α → Finset α)
    (hZ : ∀ X, Disjoint X (Z X)) (b : ℕ) (L : ℝ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Pr q (fun F => ∃ X, X ⊆ F ∧ X ⊆ S ∧ #X ≤ b ∧ Disjoint F (Z X) ∧ L ≤ #(Z X)) ≤
      Real.exp (b * Real.log (1 / x) + x * q * #S - q * L) := by
  classical
  have h2 : Pr q (fun F => ∃ X, X ⊆ F ∧ X ⊆ S ∧ #X ≤ b ∧ Disjoint F (Z X) ∧ L ≤ #(Z X)) ≤
      ∑ X ∈ S.powerset.filter (fun X => #X ≤ b ∧ L ≤ #(Z X)),
        Pr q (fun F => X ⊆ F ∧ Disjoint F (Z X)) := by
    refine (Pr_mono h0 h1 ?_).trans (Pr_exists_le h0 h1 _ _)
    rintro F ⟨X, a1, a2, a3, a4, a5⟩
    exact ⟨X, by simp [a2, a3, a5], a1, a4⟩
  refine h2.trans ?_
  have hb : Real.exp (b * Real.log (1 / x)) = (1 / x) ^ b := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have h3 : ∀ X ∈ S.powerset.filter (fun X => #X ≤ b ∧ L ≤ #(Z X)),
      Pr q (fun F => X ⊆ F ∧ Disjoint F (Z X)) ≤
        (1 / x) ^ b * Real.exp (-(q * L)) * (x * q) ^ #X := by
    intro X hX
    obtain ⟨-, hXb, hL⟩ := Finset.mem_filter.1 hX
    rw [Pr_pattern q (hZ X), mul_pow]
    have h4 : (1 - q) ^ #(Z X) ≤ Real.exp (-(q * L)) := by
      calc (1 - q) ^ #(Z X) ≤ Real.exp (-q) ^ #(Z X) :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) _
        _ = Real.exp (-(q * #(Z X))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    have h5 : 1 ≤ (1 / x) ^ b * x ^ #X := by
      rw [one_div, inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_of_le_one hx.le hx1 hXb
    have h6 : 0 ≤ (1 - q) ^ #(Z X) := pow_nonneg (by linarith) _
    calc q ^ #X * (1 - q) ^ #(Z X) ≤ q ^ #X * Real.exp (-(q * L)) := by gcongr
      _ ≤ q ^ #X * Real.exp (-(q * L)) * ((1 / x) ^ b * x ^ #X) :=
        le_mul_of_one_le_right (by positivity) h5
      _ = _ := by ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum]
  have h7 : ∑ X ∈ S.powerset.filter (fun X => #X ≤ b ∧ L ≤ #(Z X)), (x * q) ^ #X ≤
      Real.exp (x * q * #S) := by
    calc _ ≤ ∑ X ∈ S.powerset, (x * q) ^ #X :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = (x * q + 1) ^ #S := by
          rw [← Finset.sum_pow_mul_eq_add_pow]; simp
      _ ≤ Real.exp (x * q) ^ #S := by
          have := Real.add_one_le_exp (x * q)
          gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
  rw [← hb, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

end Events

end RandomGraphRigidity
