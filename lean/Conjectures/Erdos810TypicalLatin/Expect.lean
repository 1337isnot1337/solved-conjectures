import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform averages over finite types

`ex f` is the average of a real function over a finite type, that is, its expectation for the
uniform distribution.  The lemmas below are the facts about independent uniform variables used
in the note: product spaces average coordinatewise, and the values of a uniform random function at
distinct points are independent and uniform (`ex_update`).
-/

namespace Erdos810TypicalLatin

open Finset

/-- The uniform average (expectation) of `f` over the finite type `Ω`. -/
noncomputable def ex {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / (Fintype.card Ω : ℝ)

section

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

lemma ex_congr {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) : ex f = ex g := by
  simp only [ex, h]

lemma ex_const [Nonempty Ω] (c : ℝ) : ex (fun _ : Ω => c) = c := by
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [ex, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma ex_add (f g : Ω → ℝ) : ex (fun ω => f ω + g ω) = ex f + ex g := by
  simp only [ex, sum_add_distrib, add_div]

lemma ex_sub (f g : Ω → ℝ) : ex (fun ω => f ω - g ω) = ex f - ex g := by
  simp only [ex, sum_sub_distrib, sub_div]

lemma ex_mul_left (c : ℝ) (f : Ω → ℝ) : ex (fun ω => c * f ω) = c * ex f := by
  simp only [ex, ← mul_sum, mul_div_assoc]

lemma ex_mul_right (c : ℝ) (f : Ω → ℝ) : ex (fun ω => f ω * c) = ex f * c := by
  simp only [ex, ← sum_mul, div_mul_eq_mul_div]

lemma ex_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    ex (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, ex (f i) := by
  simp only [ex]
  rw [sum_comm, sum_div]

lemma ex_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : ex f ≤ ex g := by
  unfold ex
  gcongr with ω
  exact h ω

lemma ex_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ ex f := by
  unfold ex
  exact div_nonneg (sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

lemma ex_le_const [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ ω, f ω ≤ c) : ex f ≤ c :=
  (ex_mono h).trans (ex_const c).le

/-- Some outcome is at least the average. -/
lemma exists_ge_ex [Nonempty Ω] (f : Ω → ℝ) : ∃ ω, ex f ≤ f ω := by
  by_contra h
  push Not at h
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  have hlt : ex f < ex (fun _ : Ω => ex f) := by
    unfold ex
    have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    apply div_lt_div_of_pos_right _ this
    exact sum_lt_sum_of_nonempty univ_nonempty fun ω _ => h ω
  rw [ex_const] at hlt
  exact lt_irrefl _ hlt

lemma ex_prod (f : Ω × Ω' → ℝ) : ex f = ex (fun a => ex (fun b => f (a, b))) := by
  simp only [ex, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_div, mul_comm]

lemma ex_comm (f : Ω → Ω' → ℝ) :
    ex (fun a => ex (fun b => f a b)) = ex (fun b => ex (fun a => f a b)) := by
  simp only [ex, ← sum_div]
  rw [sum_comm, div_div, div_div, mul_comm]

lemma ex_equiv (e : Ω ≃ Ω') (f : Ω' → ℝ) : ex (fun ω => f (e ω)) = ex f := by
  simp only [ex, Fintype.card_congr e]
  rw [e.sum_comp f]

lemma ex_indep (f : Ω → ℝ) (g : Ω' → ℝ) :
    ex (fun p : Ω × Ω' => f p.1 * g p.2) = ex f * ex g := by
  rw [ex_prod]
  simp only [ex_mul_left]
  rw [ex_mul_right]

end

section update

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]

/-- Resampling one value of a uniform random function: the value at `a` is uniform and
independent of the others. -/
lemma ex_update (a : ι) (g : (ι → T) → ℝ) :
    ex g = ex (fun t : T => ex (fun f : ι → T => g (Function.update f a t))) := by
  let e := Equiv.funSplitAt a T
  have key : ∀ t : T, ∀ f : ι → T, Function.update f a t = e.symm (t, (e f).2) := by
    intro t f
    funext j
    by_cases hj : j = a
    · subst hj; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have h1 : ex g = ex (fun p : T × ({ j // j ≠ a } → T) => g (e.symm p)) := by
    rw [ex_equiv e.symm g]
  rw [h1, ex_prod]
  refine ex_congr fun t => ?_
  have h3 : ex (fun f : ι → T => g (Function.update f a t)) =
      ex (fun f : ι → T => (fun p : T × ({ j // j ≠ a } → T) => g (e.symm (t, p.2))) (e f)) :=
    ex_congr fun f => by rw [key]
  rw [h3, ex_equiv e (fun p : T × ({ j // j ≠ a } → T) => g (e.symm (t, p.2))), ex_prod]
  have : Nonempty T := ⟨t⟩
  simp only [ex_const]

/-- The value of a uniform random function at one point is uniform. -/
lemma ex_apply (a : ι) (φ : T → ℝ) : ex (fun f : ι → T => φ (f a)) = ex φ := by
  rw [ex_update a]
  refine ex_congr fun t => ?_
  simp only [Function.update_self]
  rcases isEmpty_or_nonempty (ι → T) with h | h
  · exact (IsEmpty.false (Function.const ι t)).elim
  · exact ex_const _

/-- Values of a uniform random function at two distinct points are independent. -/
lemma ex_apply₂ {a b : ι} (hab : a ≠ b) (φ : T → T → ℝ) :
    ex (fun f : ι → T => φ (f a) (f b)) = ex (fun x => ex (fun y => φ x y)) := by
  rw [ex_update a]
  refine ex_congr fun x => ?_
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  exact ex_apply b (φ x)

/-- Values of a uniform random function at three distinct points are independent. -/
lemma ex_apply₃ {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (φ : T → T → T → ℝ) :
    ex (fun f : ι → T => φ (f a) (f b) (f c)) =
      ex (fun x => ex (fun y => ex (fun z => φ x y z))) := by
  rw [ex_update a]
  refine ex_congr fun x => ?_
  simp only [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm]
  exact ex_apply₂ hbc (φ x)

/-- Values of a uniform random function at four distinct points are independent. -/
lemma ex_apply₄ {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (φ : T → T → T → T → ℝ) :
    ex (fun f : ι → T => φ (f a) (f b) (f c) (f d)) =
      ex (fun x => ex (fun y => ex (fun z => ex (fun w => φ x y z w)))) := by
  rw [ex_update a]
  refine ex_congr fun x => ?_
  simp only [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hac.symm,
    Function.update_of_ne had.symm]
  exact ex_apply₃ hbc hbd hcd (φ x)

end update

/-- Averages of products over a power of a type. -/
lemma ex_pi_prod {T : Type*} [Fintype T] (k : ℕ) (φ : T → ℝ) :
    ex (fun f : Fin k → T => ∏ i, φ (f i)) = ex φ ^ k := by
  simp only [ex]
  rw [← Fintype.prod_sum (fun (_ : Fin k) t => φ t)]
  simp [div_pow, prod_const]

end Erdos810TypicalLatin
