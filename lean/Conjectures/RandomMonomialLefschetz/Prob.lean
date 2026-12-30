import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Random subsets of a finite set

The expectation of a function of the random subset of `U` that contains each element independently
with probability `p`, written as a finite sum, and its relation to Mathlib's `setBernoulli`.
-/

set_option linter.unusedSectionVars false

namespace RandomMonomialLefschetz

open Finset

variable {α : Type*} [DecidableEq α]

/-- The expectation of `f B`, where `B` contains each element of `U` independently with
probability `p`. -/
def Ex (U : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ B ∈ U.powerset, p ^ #B * (1 - p) ^ (#U - #B) * f B

theorem Ex_empty (p : ℝ) (f : Finset α → ℝ) : Ex ∅ p f = f ∅ := by simp [Ex]

theorem Ex_insert {a : α} {U : Finset α} (ha : a ∉ U) (p : ℝ) (f : Finset α → ℝ) :
    Ex (insert a U) p f = p * Ex U p (fun B => f (insert a B)) + (1 - p) * Ex U p f := by
  rw [Ex, sum_powerset_insert ha, add_comm, Ex, Ex, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun B hB => ?_
  · have hB := mem_powerset.mp hB
    rw [card_insert_of_notMem ha, card_insert_of_notMem fun h => ha (hB h), Nat.add_sub_add_right,
      pow_succ]
    ring
  · have hB := card_le_card (mem_powerset.mp hB)
    rw [card_insert_of_notMem ha, Nat.sub_add_comm hB, pow_succ]
    ring

theorem Ex_congr {U : Finset α} {p : ℝ} {f g : Finset α → ℝ} (h : ∀ B ⊆ U, f B = g B) :
    Ex U p f = Ex U p g :=
  sum_congr rfl fun B hB => by rw [h B (mem_powerset.mp hB)]

theorem Ex_const (U : Finset α) (p c : ℝ) : Ex U p (fun _ => c) = c := by
  induction U using Finset.induction_on with
  | empty => rw [Ex_empty]
  | insert a U ha ih => rw [Ex_insert ha, ih]; ring

theorem Ex_add (U : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    Ex U p (fun B => f B + g B) = Ex U p f + Ex U p g := by
  simp only [Ex, mul_add, sum_add_distrib]

theorem Ex_mul_left (U : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    Ex U p (fun B => c * f B) = c * Ex U p f := by
  rw [Ex, Ex, mul_sum]; exact sum_congr rfl fun B _ => by ring

theorem Ex_sub (U : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    Ex U p (fun B => f B - g B) = Ex U p f - Ex U p g := by
  simp only [Ex, mul_sub, sum_sub_distrib]

theorem Ex_sum {ι : Type*} (U : Finset α) (p : ℝ) (s : Finset ι) (f : ι → Finset α → ℝ) :
    Ex U p (fun B => ∑ i ∈ s, f i B) = ∑ i ∈ s, Ex U p (f i) := by
  simp only [Ex, mul_sum]
  exact sum_comm

theorem Ex_mono {U : Finset α} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ B ⊆ U, f B ≤ g B) : Ex U p f ≤ Ex U p g :=
  sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (h B (mem_powerset.mp hB))
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))

/-- The value `f B` depends only on which elements of `S` belong to `B`. -/
def DependsOnlyOn {β : Type*} (f : Finset α → β) (S : Set α) : Prop :=
  ∀ A B : Finset α, (∀ x ∈ S, x ∈ A ↔ x ∈ B) → f A = f B

omit [DecidableEq α] in
theorem DependsOnlyOn.mono {β : Type*} {f : Finset α → β} {S T : Set α} (h : DependsOnlyOn f S)
    (hST : S ⊆ T) : DependsOnlyOn f T := fun A B hAB => h A B fun x hx => hAB x (hST hx)

theorem DependsOnlyOn.insert {β : Type*} {f : Finset α → β} {S : Set α} (h : DependsOnlyOn f S)
    (a : α) : DependsOnlyOn (fun B => f (insert a B)) S := fun A B hAB =>
  h _ _ fun x hx => by simp only [Finset.mem_insert, hAB x hx]

theorem DependsOnlyOn.insert_eq {β : Type*} {f : Finset α → β} {S : Set α}
    (h : DependsOnlyOn f S) {a : α} (ha : a ∉ S) : (fun B => f (Insert.insert a B)) = f :=
  funext fun B => h _ _ fun x hx => by
    have : x ≠ a := fun e => ha (e ▸ hx)
    simp [this]

/-- Functions of disjoint parts of the random set are independent. -/
theorem Ex_mul_of_disjoint (p : ℝ) (U : Finset α) : ∀ {f g : Finset α → ℝ} {S T : Set α},
    DependsOnlyOn f S → DependsOnlyOn g T → Disjoint S T →
      Ex U p (fun B => f B * g B) = Ex U p f * Ex U p g := by
  induction U using Finset.induction_on with
  | empty => intros; simp only [Ex_empty]
  | insert a U ha ih =>
    intro f g S T hf hg hST
    rw [Ex_insert ha, Ex_insert ha, Ex_insert ha, ih (hf.insert a) (hg.insert a) hST,
      ih hf hg hST]
    by_cases haS : a ∈ S
    · rw [hg.insert_eq (Set.disjoint_left.mp hST haS)]; ring
    · rw [hf.insert_eq haS]; ring

/-- Harris's inequality: increasing functions are positively correlated. -/
theorem Ex_harris {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (U : Finset α) : ∀ {f g : Finset α → ℝ},
    Monotone f → Monotone g → Ex U p f * Ex U p g ≤ Ex U p (fun B => f B * g B) := by
  induction U using Finset.induction_on with
  | empty => intros; simp only [Ex_empty]; exact le_rfl
  | insert a U ha ih =>
    intro f g hf hg
    have hi : ∀ {f : Finset α → ℝ}, Monotone f → Monotone fun B => f (insert a B) :=
      fun hf A B hAB => hf (insert_subset_insert a hAB)
    have hle : ∀ {f : Finset α → ℝ}, Monotone f → Ex U p f ≤ Ex U p fun B => f (insert a B) :=
      fun hf => Ex_mono h0 h1 fun B _ => hf (subset_insert a B)
    rw [Ex_insert ha, Ex_insert ha, Ex_insert ha]
    have h3 := ih (hi hf) (hi hg)
    have h4 := ih hf hg
    have h5 := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
      (mul_nonneg (sub_nonneg.mpr (hle hf)) (sub_nonneg.mpr (hle hg)))
    have h6 := mul_le_mul_of_nonneg_left h3 h0
    have h7 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h1)
    nlinarith

open scoped Classical in
/-- The probability that the random subset `B` of `U` satisfies `E`. -/
noncomputable def Pr (U : Finset α) (p : ℝ) (E : Finset α → Prop) : ℝ :=
  Ex U p fun B => if E B then 1 else 0

variable {U : Finset α} {p : ℝ} {E F : Finset α → Prop}

omit [DecidableEq α] in
theorem DependsOnlyOn.ite {S : Set α} (h : DependsOnlyOn E S) [DecidablePred E] :
    DependsOnlyOn (fun B => if E B then (1 : ℝ) else 0) S := fun A B hAB => by
  have := h A B hAB
  beta_reduce
  by_cases hA : E A
  · rw [ite_eq_left hA, ite_eq_left (this ▸ hA)]
  · rw [ite_eq_right hA, ite_eq_right (this ▸ hA)]

theorem Pr_congr (h : ∀ B ⊆ U, E B ↔ F B) : Pr U p E = Pr U p F :=
  Ex_congr fun B hB => by
    by_cases hE : E B
    · simp [hE, (h B hB).mp hE]
    · simp [hE, mt (h B hB).mpr hE]

theorem Pr_true (U : Finset α) (p : ℝ) : Pr U p (fun _ => True) = 1 := by
  rw [← Ex_const U p 1, Pr]; exact Ex_congr fun B _ => ite_eq_left trivial

theorem Pr_not (U : Finset α) (p : ℝ) (E : Finset α → Prop) :
    Pr U p (fun B => ¬ E B) = 1 - Pr U p E := by
  rw [← Pr_true U p, Pr, Pr, Pr, ← Ex_sub]
  exact Ex_congr fun B _ => by by_cases h : E B <;> simp [h]

theorem Pr_and_of_disjoint {S T : Set α} (hE : DependsOnlyOn E S) (hF : DependsOnlyOn F T)
    (h : Disjoint S T) : Pr U p (fun B => E B ∧ F B) = Pr U p E * Pr U p F := by
  classical
  rw [Pr, Pr, Pr, ← Ex_mul_of_disjoint p U hE.ite hF.ite h]
  exact Ex_congr fun B _ => by by_cases h : E B <;> by_cases h' : F B <;> simp [h, h']

section Bounds

variable (h0 : 0 ≤ p) (h1 : p ≤ 1)

include h0 h1

theorem Pr_mono (h : ∀ B ⊆ U, E B → F B) : Pr U p E ≤ Pr U p F :=
  Ex_mono h0 h1 fun B hB => by
    by_cases hE : E B
    · simp [hE, h B hB hE]
    · by_cases hF : F B <;> simp [hE, hF]

theorem Pr_nonneg : 0 ≤ Pr U p E := by
  rw [← Ex_const U p 0]
  exact Ex_mono h0 h1 fun B _ => by positivity

theorem Pr_le_one : Pr U p E ≤ 1 := by
  rw [← Pr_true U p]; exact Pr_mono h0 h1 fun _ _ _ => trivial

theorem Pr_or_le : Pr U p (fun B => E B ∨ F B) ≤ Pr U p E + Pr U p F := by
  rw [Pr, Pr, Pr, ← Ex_add]
  exact Ex_mono h0 h1 fun B _ => by by_cases h : E B <;> by_cases h' : F B <;> simp [h, h']

theorem Pr_exists_le {ι : Type*} (s : Finset ι) (E : ι → Finset α → Prop) :
    Pr U p (fun B => ∃ i ∈ s, E i B) ≤ ∑ i ∈ s, Pr U p (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pr, Ex_const]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans (Pr_mono h0 h1 fun B _ => ?_) ((Pr_or_le h0 h1).trans (add_le_add_right ih _))
    simp

/-- The probability of an intersection is at least one minus the sum of the failures. -/
theorem Pr_and_ge : Pr U p E - Pr U p (fun B => ¬ F B) ≤ Pr U p (fun B => E B ∧ F B) := by
  have := Pr_or_le (U := U) (E := fun B => E B ∧ F B) (F := fun B => ¬ F B) h0 h1
  have h2 : Pr U p E ≤ Pr U p (fun B => (E B ∧ F B) ∨ ¬ F B) :=
    Pr_mono h0 h1 fun B _ h => by tauto
  linarith

/-- Markov's inequality. -/
theorem Pr_markov {f : Finset α → ℝ} (hf : ∀ B ⊆ U, 0 ≤ f B) {a : ℝ} (ha : 0 < a) :
    Pr U p (fun B => a ≤ f B) ≤ Ex U p f / a := by
  rw [le_div_iff₀ ha, mul_comm, Pr, ← Ex_mul_left]
  refine Ex_mono h0 h1 fun B hB => ?_
  by_cases h : a ≤ f B
  · simp [h]
  · simpa [h] using hf B hB

theorem Pr_harris (hE : Monotone E) (hF : Monotone F) :
    Pr U p E * Pr U p F ≤ Pr U p (fun B => E B ∧ F B) := by
  classical
  have hm : ∀ {E : Finset α → Prop}, Monotone E →
      Monotone fun B => if E B then (1 : ℝ) else 0 := fun {E} hE A B hAB => by
    by_cases h : E A
    · simp [h, hE hAB h]
    · by_cases h' : E B <;> simp [h, h']
  refine (Ex_harris h0 h1 U (hm hE) (hm hF)).trans (le_of_eq (Ex_congr fun B _ => ?_))
  by_cases h : E B <;> by_cases h' : F B <;> simp [h, h']

theorem Pr_harris_forall {ι : Type*} (s : Finset ι) (E : ι → Finset α → Prop)
    (hE : ∀ i ∈ s, Monotone (E i)) :
    ∏ i ∈ s, Pr U p (E i) ≤ Pr U p (fun B => ∀ i ∈ s, E i B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pr, Ex_const]
  | insert a s ha ih =>
    rw [prod_insert ha]
    refine (mul_le_mul_of_nonneg_left (ih fun i hi => hE i (mem_insert_of_mem hi))
      (Pr_nonneg h0 h1)).trans ?_
    refine (Pr_harris h0 h1 (hE a (mem_insert_self a s))
      (F := fun B => ∀ i ∈ s, E i B) ?_).trans (le_of_eq (Pr_congr fun B _ => ?_))
    · intro A B hAB h i hi
      exact hE i (mem_insert_of_mem hi) hAB (h i hi)
    · simp

end Bounds

theorem Pr_insert {a : α} (ha : a ∉ U) (p : ℝ) (E : Finset α → Prop) :
    Pr (insert a U) p E = p * Pr U p (fun B => E (insert a B)) + (1 - p) * Pr U p E :=
  Ex_insert ha p _

theorem Pr_empty (p : ℝ) (h : E ∅) : Pr ∅ p E = 1 := by rw [Pr, Ex_empty, ite_eq_left h]

theorem Pr_false (h : ∀ B ⊆ U, ¬ E B) : Pr U p E = 0 := by
  rw [← Ex_const U p 0]
  exact Ex_congr fun B hB => ite_eq_right (h B hB)

/-- The probability that no element of `Q` is chosen. -/
theorem Pr_avoid (U : Finset α) (p : ℝ) (Q : Finset α) :
    Pr U p (fun B => ∀ x ∈ Q, x ∉ B) = (1 - p) ^ #(Q ∩ U) := by
  induction U using Finset.induction_on with
  | empty => rw [Pr_empty _ (by simp)]; simp
  | insert a U ha ih =>
    rw [Pr_insert ha, ih]
    by_cases haQ : a ∈ Q
    · rw [Pr_false fun B _ h => h a haQ (mem_insert_self a B), inter_insert_of_mem haQ,
        card_insert_of_notMem fun h => ha (mem_inter.mp h).2, pow_succ]
      ring
    · have h : ∀ B ⊆ U, (∀ x ∈ Q, x ∉ insert a B) ↔ ∀ x ∈ Q, x ∉ B := fun B _ =>
        forall₂_congr fun x hx => by
          have : x ≠ a := fun e => haQ (e ▸ hx)
          simp [this]
      rw [Pr_congr h, ih, inter_insert_of_notMem haQ]
      ring

/-- The probability that all elements of `S ⊆ U` are chosen. -/
theorem Pr_contain {S : Finset α} (hS : S ⊆ U) (p : ℝ) :
    Pr U p (fun B => S ⊆ B) = p ^ #S := by
  induction U using Finset.induction_on generalizing S with
  | empty => rw [subset_empty.mp hS, Pr_empty _ (by simp)]; simp
  | insert a U ha ih =>
    rw [Pr_insert ha]
    by_cases haS : a ∈ S
    · rw [Pr_congr (F := fun B => S.erase a ⊆ B) fun B _ => subset_insert_iff,
        Pr_false (E := fun B => S ⊆ B) fun B hB h => ha (hB (h haS)), ih (subset_insert_iff.mp hS),
        ← card_erase_add_one haS, pow_succ]
      ring
    · rw [Pr_congr (F := fun B => S ⊆ B) fun B _ => subset_insert_iff_of_notMem haS,
        ih ((subset_insert_iff_of_notMem haS).mp hS)]
      ring

theorem dependsOnlyOn_avoid (Q : Finset α) :
    DependsOnlyOn (fun B : Finset α => ∀ x ∈ Q, x ∉ B) (Q : Set α) := fun _ _ h =>
  propext (forall₂_congr fun x hx => not_congr (h x hx))

theorem dependsOnlyOn_contain (S : Finset α) :
    DependsOnlyOn (fun B : Finset α => S ⊆ B) (S : Set α) := fun _ _ h =>
  propext (forall₂_congr fun x hx => h x hx)

/-- The probability of a pattern: `S` is chosen and `Q` is avoided. -/
theorem Pr_pattern {S : Finset α} (hS : S ⊆ U) (Q : Finset α) (h : Disjoint S Q) (p : ℝ) :
    Pr U p (fun B => S ⊆ B ∧ ∀ x ∈ Q, x ∉ B) = p ^ #S * (1 - p) ^ #(Q ∩ U) := by
  rw [Pr_and_of_disjoint (dependsOnlyOn_contain S) (dependsOnlyOn_avoid Q)
    (disjoint_coe.mpr h), Pr_contain hS, Pr_avoid]

/-- The union bound for the event that some element of `Q` is chosen. -/
theorem Pr_hit_le (h1 : p ≤ 1) (U Q : Finset α) (h0 : 0 ≤ p) :
    Pr U p (fun B => ∃ x ∈ Q, x ∈ B) ≤ p * #Q := by
  have h2 : Pr U p (fun B => ∃ x ∈ Q, x ∈ B) = 1 - (1 - p) ^ #(Q ∩ U) := by
    rw [← Pr_avoid, ← Pr_not]
    exact Pr_congr fun B _ => by push Not; rfl
  have h3 := one_add_mul_le_pow (a := -p) (by linarith) #(Q ∩ U)
  have h4 : (#(Q ∩ U) : ℝ) ≤ #Q := by exact_mod_cast card_le_card inter_subset_left
  rw [h2]
  have : (1 + -p) = 1 - p := by ring
  rw [this] at h3
  nlinarith

/-- Avoiding a large set is unlikely. -/
theorem Pr_avoid_le_exp (h1 : p ≤ 1) {Q : Finset α} (hQ : Q ⊆ U) {t : ℝ}
    (ht : t ≤ p * #Q) : Pr U p (fun B => ∀ x ∈ Q, x ∉ B) ≤ Real.exp (-t) := by
  rw [Pr_avoid, inter_eq_left.mpr hQ]
  calc (1 - p) ^ #Q ≤ Real.exp (-p) ^ #Q :=
        pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-p); linarith) _
    _ = Real.exp (-(p * #Q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem one_sub_ge_exp (h0 : 0 ≤ p) (h2 : p ≤ 1 / 2) : Real.exp (-(2 * p)) ≤ 1 - p := by
  have h3 : 0 < 1 - p := by linarith
  have h4 := Real.add_one_le_exp (2 * p)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h3]
  refine le_trans ?_ h4
  rw [inv_eq_one_div, div_le_iff₀ h3]
  nlinarith

/-- Avoiding a set of size at most `t / p` has probability bounded below. -/
theorem Pr_avoid_ge_exp (h0 : 0 ≤ p) (h2 : p ≤ 1 / 2) (U : Finset α) {Q : Finset α} {t : ℝ}
    (ht : p * #Q ≤ t) : Real.exp (-(2 * t)) ≤ Pr U p (fun B => ∀ x ∈ Q, x ∉ B) := by
  rw [Pr_avoid]
  calc Real.exp (-(2 * t)) ≤ Real.exp (-(2 * p) * #Q) := Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp (-(2 * p)) ^ #Q := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 - p) ^ #Q := pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp h0 h2) _
    _ ≤ (1 - p) ^ #(Q ∩ U) := pow_le_pow_of_le_one (by linarith) (by linarith)
        (card_le_card inter_subset_left)

/-! ### The Bernoulli measure -/

open ProbabilityTheory in
/-- Mathlib's measure `setBernoulli` on a finite set, as a finite sum. -/
theorem setBernoulli_real_eq [Countable α] (U : Finset α) (p : unitInterval) (S : Set (Set α)) :
    (setBernoulli (U : Set α) p).real S = Pr U p fun B => (B : Set α) ∈ S := by
  classical
  have h : {s ∈ S | s ⊆ (U : Set α)} =
      ⋃ B ∈ U.powerset.filter (fun B : Finset α => (B : Set α) ∈ S), {(B : Set α)} := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_filter, mem_powerset, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · rintro ⟨hs, hU⟩
      have hf := U.finite_toSet.subset hU
      exact ⟨hf.toFinset, ⟨by rwa [Set.Finite.toFinset_subset], by simpa using hs⟩, by simp⟩
    · rintro ⟨B, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, by exact_mod_cast h1⟩
  rw [MeasureTheory.measureReal_def, setBernoulli_apply_eq_apply_subsets,
    ← MeasureTheory.measureReal_def, h, MeasureTheory.measureReal_biUnion_finset
      (fun A _ B _ hAB => Set.disjoint_singleton.mpr fun e => hAB (coe_injective e))
      (fun B _ => MeasurableSet.singleton _), sum_filter, Pr, Ex]
  refine sum_congr rfl fun B hB => ?_
  have hB := mem_powerset.mp hB
  split_ifs
  · rw [setBernoulli_real_singleton p (by exact_mod_cast hB) U.finite_toSet, ← coe_sdiff,
      Set.ncard_coe_finset, Set.ncard_coe_finset, card_sdiff_of_subset hB, mul_one]
  · rw [mul_zero]

end RandomMonomialLefschetz
