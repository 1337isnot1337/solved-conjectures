import GrekosFourCarries
import Mathlib.Data.Set.Basic

/-!
# Independent carry tests between simultaneous resets

At a reset both slot digits are zero. The incoming and outgoing carries
are then uniquely determined whenever they exist. The independent tests
below use arbitrary sets of signed digit sums and include intervals of
length zero, so that adjoining resets must agree even at the two ends.
-/

namespace GrekosFour

/-- Uniqueness across one zero digit. Only the incoming carries need a bound. -/
theorem reset_unique {Q t a b u v : ℤ} (large : 100 < Q)
    (ha : |a| ≤ 50) (hb : |b| ≤ 50)
    (left : a - t = Q * u) (right : b - t = Q * v) :
    a = b ∧ u = v := by
  obtain ⟨_, _⟩ := abs_le.mp ha
  obtain ⟨_, _⟩ := abs_le.mp hb
  have gap (m n : ℤ) (h : m < n) : 100 < Q * n - Q * m := by
    rw [← Int.mul_sub]
    have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ n - m by omega) (show 0 ≤ Q by omega)
    rw [Int.mul_one] at h₁
    omega
  rcases lt_trichotomy u v with h | rfl | h
  · have := gap u v h
    omega
  · omega
  · have := gap v u h
    omega

/-- The digits from i through k-1 form a maximal interval between resets.
The endpoints i and k name carry positions. -/
structure ResetInterval (R : ℕ → Prop) (L i k : ℕ) : Prop where
  ordered : i ≤ k
  within : k ≤ L
  start : i = 0 ∨ R (i - 1)
  stop : k = L ∨ R k
  inside : ∀ j, i ≤ j → j < k → ¬ R j

/-- Feasibility of one interval. At each neighbouring reset we ask only
for a possible bounded carry on its far side. The first and last carries
are the same variable when i = k. -/
def ResetCheck (Q : ℤ) (Digit : ℕ → Set ℤ) (e : ℕ → ℤ) (x y : ℤ) (L i k : ℕ) : Prop :=
  ∃ c : ℕ → ℤ,
    (∀ j, i ≤ j → j ≤ k → |c j| ≤ 50) ∧
    (∀ j, i ≤ j → j < k → Q * c (j+1) - c j + e j ∈ Digit j) ∧
    (i = 0 → c i = x) ∧
    (0 < i → ∃ a : ℤ, |a| ≤ 50 ∧ a - e (i-1) = Q * c i) ∧
    (k = L → c k = y) ∧
    (k < L → ∃ b : ℤ, |b| ≤ 50 ∧ c k - e k = Q * b)

private theorem last_interval (R : ℕ → Prop) (k : ℕ) :
    ∃ i ≤ k, (i = 0 ∨ R (i - 1)) ∧ ∀ j, i ≤ j → j < k → ¬ R j := by
  induction k with
  | zero => exact ⟨0, le_rfl, Or.inl rfl, fun _ _ h => by omega⟩
  | succ k ih =>
    by_cases hk : R k
    · exact ⟨k + 1, le_rfl, Or.inr hk, fun _ _ h => by omega⟩
    obtain ⟨i, le, start, inside⟩ := ih
    refine ⟨i, by omega, start, fun j hj hj' => ?_⟩
    by_cases h : j = k
    · exact h.symm ▸ hk
    exact inside j hj (by omega)

variable {Q x y : ℤ} {L : ℕ} {Digit : ℕ → Set ℤ} {e : ℕ → ℤ} {R : ℕ → Prop}

/-- Concatenate through the reset at j. Either adjacent interval may be empty. -/
theorem reset_glue {j k : ℕ} (large : 100 < Q)
    (zero : Digit j = {0}) (lt : j < k) (le : k ≤ L)
    (left : ResetCheck Q Digit e x y L 0 j)
    (right : ResetCheck Q Digit e x y L (j+1) k) :
    ResetCheck Q Digit e x y L 0 k := by
  obtain ⟨c, bd, digit, start, _, _, out⟩ := left
  obtain ⟨c', bd', digit', _, inn, stop, last⟩ := right
  obtain ⟨b, _, eqb⟩ := out (by omega)
  obtain ⟨a, ha, eqa⟩ := inn (by omega)
  have h := reset_unique large (bd j (by omega) le_rfl) ha eqb eqa
  have join : Q * c' (j+1) - c j + e j = 0 := by
    rw [← h.2]
    omega
  refine ⟨fun n => if n ≤ j then c n else c' n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ bound
    dsimp only
    split
    · exact bd n (by omega) (by omega)
    · exact bd' n (by omega) bound
  · intro n _ bound
    rcases lt_trichotomy n j with h | rfl | h
    · simpa only [ite_eq_left (show n ≤ j by omega), ite_eq_left (show n+1 ≤ j by omega)]
        using digit n (by omega) h
    · simp only [ite_eq_right (show ¬n+1 ≤ n by omega), ite_eq_left le_rfl, zero, Set.mem_singleton_iff]
      exact join
    · simpa only [ite_eq_right (show ¬n ≤ j by omega), ite_eq_right (show ¬n+1 ≤ j by omega)]
        using digit' n (by omega) bound
  · intro _
    simpa only [ite_eq_left (Nat.zero_le j)] using start rfl
  · omega
  · intro h
    simpa only [ite_eq_right (not_le.mpr lt)] using stop h
  · intro h
    simpa only [ite_eq_right (not_le.mpr lt)] using last h

private theorem reset_prefix (large : 100 < Q)
    (zero : ∀ j < L, R j → Digit j = {0})
    (tests : ∀ i k, ResetInterval R L i k → ResetCheck Q Digit e x y L i k)
    (k : ℕ) (le : k ≤ L) (stop : k = L ∨ R k) :
    ResetCheck Q Digit e x y L 0 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨i, hik, start, inside⟩ := last_interval R k
    have right := tests i k ⟨hik, le, start, stop, inside⟩
    cases i with
    | zero => exact right
    | succ j =>
      have reset : R j := start.resolve_left (by omega)
      have left := ih j (by omega) (by omega) (.inr reset)
      exact reset_glue large (zero j (by omega) reset) hik le left right

/-- A digit sequence with bounded carries exists exactly when every
interval passes its own carry test. The partition needs no spacing
assumption. In particular the equivalence includes L = 0. -/
theorem reset_intervals_iff (large : 100 < Q) (zero : ∀ j < L, R j → Digit j = {0}) :
    (∃ d c : ℕ → ℤ, c 0 = x ∧ c L = y ∧ (∀ j ≤ L, |c j| ≤ 50) ∧
      ∀ j < L, d j ∈ Digit j ∧ c j + d j - e j = Q * c (j+1)) ↔
    ∀ i k, ResetInterval R L i k → ResetCheck Q Digit e x y L i k := by
  constructor
  · rintro ⟨d, c, first, last, bd, step⟩ i k ⟨ik, kl, start, stop, _⟩
    have pin (j : ℕ) (hj : j < L) (rj : R j) : c j - e j = Q * c (j+1) := by
      obtain ⟨mem, eq⟩ := step j hj
      rw [zero j hj rj, Set.mem_singleton_iff] at mem
      omega
    refine ⟨c, fun j _ hj => bd j (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · intro j _ hj
      obtain ⟨mem, eq⟩ := step j (by omega)
      rwa [show Q * c (j+1) - c j + e j = d j by omega]
    · rintro rfl
      exact first
    · intro h
      refine ⟨c (i-1), bd _ (by omega), ?_⟩
      simpa only [Nat.sub_add_cancel h] using pin (i-1) (by omega) (start.resolve_left (by omega))
    · rintro rfl
      exact last
    · intro h
      exact ⟨c (k+1), bd _ h, pin k h (stop.resolve_left h.ne)⟩
  · intro tests
    obtain ⟨c, bd, step, first, _, last, _⟩ :=
      reset_prefix large zero tests L le_rfl (.inl rfl)
    refine ⟨fun j => Q * c (j+1) - c j + e j, c, first rfl, last rfl,
      fun j => bd j (by omega), fun j hj => ⟨step j (by omega) hj, ?_⟩⟩
    dsimp only
    omega

/-- When every four consecutive positions contain a reset, testing only
intervals with at most three internal digits suffices. -/
theorem reset_short_iff (large : 100 < Q) (zero : ∀ j < L, R j → Digit j = {0})
    (often : ∀ i, i + 4 ≤ L → ∃ j, i ≤ j ∧ j < i + 4 ∧ R j) :
    (∃ d c : ℕ → ℤ, c 0 = x ∧ c L = y ∧ (∀ j ≤ L, |c j| ≤ 50) ∧
      ∀ j < L, d j ∈ Digit j ∧ c j + d j - e j = Q * c (j+1)) ↔
    ∀ i k, ResetInterval R L i k → k ≤ i + 3 → ResetCheck Q Digit e x y L i k := by
  rw [reset_intervals_iff large zero]
  refine ⟨fun all i k h _ => all i k h, fun short i k h => short i k h ?_⟩
  by_contra too_long
  have := h.within
  obtain ⟨j, low, high, rj⟩ := often i (by omega)
  exact h.inside j low (by omega) rj

/-- Skip the thirteenth position of each block. On the first twelve,
the two slots are free at the indicated ranks in their respective cycles.
A rank outside the cycle represents a permanently fixed slot. -/
def Period13Reset (p q r s j : ℕ) : Prop :=
  j % 13 < 12 ∧ j % 13 % p ≠ r ∧ j % 13 % q ≠ s

private theorem free_rank_avoid {p q : ℕ} (hp : p = 3 ∨ p = 4) (hq : q = 3 ∨ q = 4)
    (r s n : ℕ) : ∃ t < 3, (n + t) % p ≠ r ∧ (n + t) % q ≠ s := by
  by_contra! h
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

/-- Every four consecutive positions contain a simultaneous reset, even
across a block boundary. The compressed index j - j / 13 counts only
reset positions before j. Both cycle lengths divide twelve. -/
theorem period13_often {p q : ℕ} (hp : p = 3 ∨ p = 4) (hq : q = 3 ∨ q = 4)
    (r s i : ℕ) : ∃ j, i ≤ j ∧ j < i + 4 ∧ Period13Reset p q r s j := by
  obtain ⟨t, ht, hr, hs⟩ := free_rank_avoid hp hq r s (i - i / 13)
  have place : ∃ j, i ≤ j ∧ j < i + 4 ∧ j % 13 < 12 ∧ j - j / 13 = i - i / 13 + t := by
    by_cases h : i % 13 + t < 12
    · exact ⟨i + t, by omega⟩
    · exact ⟨i + t + 1, by omega⟩
  obtain ⟨j, lo, hi, reset, count⟩ := place
  refine ⟨j, lo, hi, reset, ?_, ?_⟩
  · rcases hp with rfl | rfl <;> omega
  · rcases hq with rfl | rfl <;> omega

/-- A signed digit-sum equality under the period-thirteen schedule is
equivalent to independent tests of at most three internal digits each. -/
theorem period13_digits_iff {p q r s : ℕ} {a : ℤ}
    (hp : p = 3 ∨ p = 4) (hq : q = 3 ∨ q = 4)
    (large : 100 < Q) (bounds : ∀ j < L, ∀ t ∈ Digit j, |t - e j| ≤ 30 * Q)
    (zero : ∀ j < L, Period13Reset p q r s j → Digit j = {0}) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ Digit j) ∧
      (∑ j ∈ Finset.range L, (d j - e j) * Q^j) = a * Q^L) ↔
    ∀ i k, ResetInterval (Period13Reset p q r s) L i k → k ≤ i + 3 →
      ResetCheck Q Digit e 0 a L i k :=
  (digit_carries_iff large bounds).trans
    (reset_short_iff large zero fun i _ => period13_often hp hq r s i)

end GrekosFour
