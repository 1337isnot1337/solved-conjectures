import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq

/-!
# Integer sign test for a symmetric polynomial

A pass is specified by congruences through the last index of interest.
Intermediate coefficients need not fit into the chosen signed range.
The hook formula and the bound on the sum of coefficients are hypotheses.
-/

namespace HookAudit
open Finset

abbrev Seq := ℕ → ℤ

/-- Multiply by 1 - q^h. -/
def diff (h : ℕ) (a : Seq) (k : ℕ) : ℤ :=
  a k - if h ≤ k then a (k - h) else 0

def factors : List ℕ → Seq → Seq
  | [], a => a
  | h :: t, a => factors t (diff h a)

theorem diff_comm (i j : ℕ) (a : Seq) :
    diff i (diff j a) = diff j (diff i a) := by
  funext k
  have he : k - i - j = k - j - i := by omega
  simp only [diff, he]
  split_ifs <;> omega

theorem factors_comm (h : ℕ) (ls : List ℕ) (a : Seq) :
    diff h (factors ls a) = factors ls (diff h a) := by
  induction ls generalizing a with
  | nil => rfl
  | cons i t ih => rw [factors, ih, diff_comm h i, factors]

def Agree (m : ℤ) (K : ℕ) (a b : Seq) : Prop := ∀ k ≤ K, a k ≡ b k [ZMOD m]

variable {m : ℤ} {K : ℕ} {a b c : Seq}

theorem Agree.symm (h : Agree m K a b) : Agree m K b a :=
  fun k hk => (h k hk).symm

theorem Agree.trans (h : Agree m K a b) (g : Agree m K b c) : Agree m K a c :=
  fun k hk => (h k hk).trans (g k hk)

theorem Agree.mul (h : Agree m K a b) (i : ℕ) :
    Agree m K (diff i a) (diff i b) := by
  intro k hk
  unfold diff
  apply (h k hk).sub
  split
  · exact h _ (by omega)
  · exact Int.ModEq.rfl

theorem Agree.prod (h : Agree m K a b) (ls : List ℕ) :
    Agree m K (factors ls a) (factors ls b) := by
  induction ls generalizing a b with
  | nil => exact h
  | cons i t ih => exact ih (h.mul i)

/-- Division is unique on the prefix, including for composite moduli. -/
theorem cancel {i : ℕ} (hi : 0 < i) (h : Agree m K (diff i a) (diff i b)) :
    Agree m K a b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hm := h k hk
    simp only [diff] at hm
    by_cases le : i ≤ k
    · rw [ite_eq_left le, ite_eq_left le] at hm
      simpa only [sub_add_cancel] using hm.add (ih (k - i) (by omega) (by omega))
    · simpa only [ite_eq_right le, sub_zero] using hm

/-- Numerator and denominator passes can be interleaved in any order.
Multiplication uses the preceding array, division uses the new array at k-i. -/
inductive Passes (m : ℤ) (K : ℕ) : List ℕ → List ℕ → Seq → Seq → Prop where
  | done (x) : Passes m K [] [] x x
  | mul {i ns ds x y z} (step : Agree m K (diff i x) y) (rest : Passes m K ns ds y z) :
      Passes m K (i :: ns) ds x z
  | divide {i ns ds x y z} (pos : 0 < i) (step : Agree m K x (diff i y))
      (rest : Passes m K ns ds y z) : Passes m K ns (i :: ds) x z

theorem Passes.correct {ns ds : List ℕ} (run : Passes m K ns ds a b)
    (eqn : Agree m K (factors ds c) (factors ns a)) : Agree m K c b := by
  induction run with
  | done => exact eqn
  | @mul i ns ds x y z step _ ih =>
    exact ih (eqn.trans (step.prod ns))
  | @divide i ns ds x y z pos step _ ih =>
    apply ih
    apply cancel pos
    rw [factors_comm, factors_comm]
    exact eqn.trans (step.prod ns)

def High (B x : ℤ) : Prop := B ≤ x % (2 * B)

theorem high_iff {B x y : ℤ} (lo : -B < x) (hi : x < B)
    (congr : x ≡ y [ZMOD 2 * B]) : High B y ↔ x < 0 := by
  unfold High
  rw [← congr.eq]
  by_cases hn : x < 0
  · have e : x + 2 * B ≡ x [ZMOD 2 * B] := Int.add_modEq_right
    rw [← e.eq, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

def Unimodal (D : ℕ) (f : Seq) : Prop :=
  ∃ t ≤ D, (∀ k, 1 ≤ k → k ≤ t → f (k - 1) ≤ f k) ∧
    ∀ k, t < k → k ≤ D → f k ≤ f (k - 1)

theorem symmetric_test {D : ℕ} {f : Seq} (sym : ∀ k ≤ D, f k = f (D-k)) :
    Unimodal D f ↔ ∀ k, 1 ≤ k → k ≤ D/2 → f (k-1) ≤ f k := by
  constructor
  · rintro ⟨t, _, inc, dec⟩ k hk hm
    by_cases le : k ≤ t
    · exact inc k hk le
    · rw [sym (k-1) (by omega), sym k (by omega)]
      have h := dec (D-(k-1)) (by omega) (by omega)
      rwa [show D-(k-1)-1 = D-k by omega] at h
  · intro inc
    refine ⟨D/2, by omega, inc, ?_⟩
    intro k hk hd
    by_cases middle : D - k = k - 1
    · exact le_of_eq ((sym k hd).trans (congrArg f middle))
    rw [sym k hd, sym (k-1) (by omega)]
    have h := inc (D-(k-1)) (by omega) (by omega)
    rwa [show D-(k-1)-1 = D-k by omega] at h

/-- End-to-end statement for the mathematical recurrence, including truncation
and the sign bit. The input a is usually the coefficient list of the constant 1. -/
theorem sign_test_mod {ns ds : List ℕ} {D : ℕ} {B : ℤ} {f : Seq}
    (run : Passes (2*B) (D/2) ns ds a b)
    (formula : Agree (2*B) (D/2) (factors ds (diff 1 f)) (factors ns a))
    (sym : ∀ k ≤ D, f k = f (D-k)) (nonneg : ∀ k ≤ D, 0 ≤ f k)
    (bound : ∑ k ∈ range (D+1), f k < B) :
    Unimodal D f ↔ ∀ k, 1 ≤ k → k ≤ D/2 → ¬High B (b k) := by
  have agree : Agree (2*B) (D/2) (diff 1 f) b :=
    run.correct formula
  have lt : ∀ i ≤ D, f i < B := by
    intro i hi
    refine lt_of_le_of_lt ?_ bound
    exact single_le_sum (f := f) (fun j hj => nonneg j (by have := mem_range.mp hj; omega))
      (mem_range.mpr (by omega : i < D+1))
  rw [symmetric_test sym]
  have sign (k : ℕ) (hk : 1 ≤ k) (hm : k ≤ D/2) : High B (b k) ↔ f k < f (k-1) := by
    have he := agree k hm
    rw [diff, ite_eq_left hk] at he
    have := nonneg k (by omega)
    have := nonneg (k-1) (by omega)
    have := lt k (by omega)
    have := lt (k-1) (by omega)
    rw [high_iff (by omega) (by omega) he]
    omega
  constructor
  · exact fun inc k hk hm neg => (not_lt.mpr (inc k hk hm)) ((sign k hk hm).mp neg)
  · exact fun ok k hk hm => le_of_not_gt (fun neg => ok k hk hm ((sign k hk hm).mpr neg))

theorem sign_test {ns ds : List ℕ} {D : ℕ} {B : ℤ} {f : Seq}
    (run : Passes (2*B) (D/2) ns ds a b)
    (formula : factors ds (diff 1 f) = factors ns a)
    (sym : ∀ k ≤ D, f k = f (D-k)) (nonneg : ∀ k ≤ D, 0 ≤ f k)
    (bound : ∑ k ∈ range (D+1), f k < B) :
    Unimodal D f ↔ ∀ k, 1 ≤ k → k ≤ D/2 → ¬High B (b k) := by
  apply sign_test_mod run _ sym nonneg bound
  rw [formula]
  exact fun _ _ => Int.ModEq.rfl


/-! An executable specification. Index zero is unused for the divisions.
Writing the argument as j + 1 makes the required positivity explicit. -/

def quotient (m : ℤ) (j : ℕ) (a : Seq) (k : ℕ) : ℤ :=
  if _h : j + 1 ≤ k then (a k + quotient m j a (k - (j + 1))) % m else a k % m
termination_by k
decreasing_by omega

theorem quotient_step (j : ℕ) : Agree m K a (diff (j + 1) (quotient m j a)) := by
  intro k _
  unfold diff
  rw [quotient]
  by_cases h : j + 1 ≤ k
  · rw [dite_eq_left h, ite_eq_left h]
    let v := quotient m j a (k - (j + 1))
    have e (y : ℤ) : a k ≡ (a k + y) % m - y [ZMOD m] := by
      simpa only [add_sub_cancel_right] using
        ((Int.mod_modEq (a k + y) m).sub (Int.ModEq.refl y)).symm
    exact e v
  · rw [dite_eq_right h, ite_eq_right h, sub_zero]
    exact (Int.mod_modEq _ _).symm

inductive Step where
  | multiply (i : ℕ)
  | divide (j : ℕ) -- factor of degree j+1

def numerator : List Step → List ℕ
  | [] => []
  | .multiply i :: s => i :: numerator s
  | .divide _ :: s => numerator s

def denominator : List Step → List ℕ
  | [] => []
  | .multiply _ :: s => denominator s
  | .divide j :: s => (j + 1) :: denominator s

def compute (m : ℤ) : List Step → Seq → Seq
  | [], x => x
  | .multiply i :: s, x => compute m s (fun k => diff i x k % m)
  | .divide j :: s, x => compute m s (quotient m j x)

theorem compute_passes (s : List Step) :
    Passes m K (numerator s) (denominator s) a (compute m s a) := by
  induction s generalizing a with
  | nil => exact .done a
  | cons op s ih =>
    cases op with
    | multiply i =>
      exact .mul (fun _ _ => (Int.mod_modEq _ _).symm) ih
    | divide j => exact .divide (Nat.succ_pos j) (quotient_step j) ih

def start : Seq := fun k => if k = 0 then 1 else 0

def dips (B : ℤ) (D : ℕ) (s : List Step) :=
  ((List.range (D/2 + 1)).filter fun k =>
    decide (1 ≤ k ∧ B ≤ compute (2*B) s start k % (2*B)))

/-! The input to the sign test can be the full hook identity. Cancellation
and dropping degrees above the midpoint only have to preserve net counts
up to the midpoint. -/

theorem factors_append (l r : List ℕ) (x : Seq) :
    factors (l ++ r) x = factors r (factors l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (diff i x)

theorem factors_perm {l r : List ℕ} (e : l.Perm r) (x : Seq) :
    factors l x = factors r x := by
  induction e generalizing x with
  | nil => rfl
  | cons i _ ih => exact ih (diff i x)
  | swap i j t => simp only [factors, diff_comm i j]
  | trans _ _ ih jh => exact (ih x).trans (jh x)

theorem truncate (l : List ℕ) (x : Seq) :
    Agree m K (factors l x) (factors (l.filter (· ≤ K)) x) := by
  induction l generalizing x with
  | nil => exact fun _ _ => Int.ModEq.rfl
  | cons i l ih =>
    by_cases hi : i ≤ K
    · simpa only [List.filter_cons, decide_eq_true hi, ite_true, factors] using ih (diff i x)
    · simp only [List.filter_cons, decide_eq_false hi, Bool.false_eq_true, ite_false, factors]
      apply Agree.trans _ (ih x)
      apply Agree.prod
      intro k hk
      rw [diff, ite_eq_right (by omega : ¬i ≤ k), sub_zero]

theorem cancel_all {l : List ℕ} (pos : ∀ i ∈ l, 0 < i)
    (h : Agree m K (factors l a) (factors l b)) : Agree m K a b := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    apply ih (fun j hj => pos j (List.mem_cons_of_mem _ hj))
    apply cancel (pos i List.mem_cons_self)
    rw [factors_comm, factors_comm]
    exact h

/-- The signed exponents used by a sequence of passes. The list N is
the numerator for the polynomial, before taking first differences. -/
def Matches (K : ℕ) (N H : List ℕ) (s : List Step) : Prop :=
  ∀ i ≤ K, (1 :: N).count i + (denominator s).count i =
    (numerator s).count i + H.count i

theorem from_hooks {N H : List ℕ} {s : List Step} {f : Seq}
    (formula : factors H f = factors N start)
    (pos : ∀ i ∈ H, 0 < i) (book : Matches K N H s) :
    Agree m K (factors (denominator s) (diff 1 f)) (factors (numerator s) start) := by
  let l := (1 :: N) ++ denominator s
  let r := numerator s ++ H
  have eq : (l.filter (· ≤ K)).Perm (r.filter (· ≤ K)) := by
    apply List.perm_iff_count.mpr
    intro i
    have cnt (u : List ℕ) : (u.filter (· ≤ K)).count i = if i ≤ K then u.count i else 0 := by
      induction u with
      | nil => simp
      | cons j u ih =>
        by_cases he : j = i
        · subst j
          by_cases hi : i ≤ K <;> simp [hi, ih]
        · by_cases hj : j ≤ K <;> simp [hj, ih, he]
    rw [cnt, cnt]
    split
    · simpa only [l, r, List.count_append] using book i ‹i ≤ K›
    · rfl
  have agree : Agree m K (factors l start) (factors r start) := by
    apply (truncate l start).trans
    rw [factors_perm eq]
    exact (truncate r start).symm
  apply cancel_all pos
  have swap := factors_perm (List.perm_append_comm (l₁ := denominator s) (l₂ := H)) (diff 1 f)
  rw [factors_append, factors_append] at swap
  rw [swap, ← factors_comm, formula, factors_comm]
  simpa only [l, r, factors_append, factors] using agree

theorem dips_empty (s : List Step) {D : ℕ} {B : ℤ} {f : Seq}
    {N H : List ℕ} (formula : factors H f = factors N start)
    (pos : ∀ i ∈ H, 0 < i) (book : Matches (D/2) N H s)
    (sym : ∀ k ≤ D, f k = f (D-k)) (nonneg : ∀ k ≤ D, 0 ≤ f k)
    (bound : ∑ k ∈ range (D+1), f k < B) :
    Unimodal D f ↔ dips B D s = [] := by
  rw [sign_test_mod (compute_passes s) (from_hooks formula pos book) sym nonneg bound]
  have mem (k : ℕ) : k ∈ dips B D s ↔
      (k ≤ D / 2 ∧ 1 ≤ k ∧ High B (compute (2*B) s start k)) := by
    simp [dips, List.mem_filter, Nat.lt_succ_iff, High]
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hm
    obtain ⟨hk, hp, he⟩ := (mem k).mp hm
    exact h k hp hk he
  · intro h k hk hm he
    have v := (mem k).mpr ⟨hm, hk, he⟩
    simp [h] at v

/-- The full hook multiset for (4,4) gives these passes through the midpoint. -/
theorem four_by_two_counts :
    Matches 6 [1,2,3,4,5,6,7,8] [5,4,3,2,4,3,2,1]
      [.multiply 1, .divide 1, .divide 2, .divide 3, .multiply 6, .multiply 7, .multiply 8] := by
  have h : ∀ i : Fin 7,
      ([1,1,2,3,4,5,6,7,8] : List ℕ).count i.val + ([2,3,4] : List ℕ).count i.val =
      ([1,6,7,8] : List ℕ).count i.val + ([5,4,3,2,4,3,2,1] : List ℕ).count i.val := by decide +kernel
  exact fun i hi => h ⟨i, by omega⟩

/-- For (4,4), after cancellation the denominator degrees are 2,3,4
and the numerator degrees are 1,6,7,8, including the extra factor 1-q. -/
theorem four_by_two :
    dips (2^255) 12 [.multiply 1, .divide 1, .divide 2, .divide 3,
      .multiply 6, .multiply 7, .multiply 8] = [1, 5] := by
  decide +kernel

end HookAudit
