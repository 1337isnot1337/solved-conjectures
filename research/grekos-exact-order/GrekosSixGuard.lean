import GrekosFourCarries
import GrekosSixSample
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The upper guard in the balanced order-six extension

A lifted term is v + aP. Its upper coefficient a starts at either endpoint
of the slot, moves by a signed multiple of H and takes a signed digit
displacement. A positive position where all displacements vanish excludes
the gap. The estimates hold for any radix at least 6000, in particular
the construction's radix 1048576.
-/

namespace GrekosSix.Guard
open Finset

variable {B a b : ℤ} {d : ℕ} {c u v : ℕ → ℤ}

/-- Absorb the initial carry into digit zero to use the order-four carry
criterion. Both the offsets and the digits may be negative. -/
theorem carries_of_offset
    (eq : b + (∑ k ∈ range (d+1), (u k - v k) * B^k) = a * B^(d+1)) :
    ∃ c : ℕ → ℤ, c 0 = b ∧ c (d+1) = a ∧
      ∀ k < d+1, c k + u k - v k = B * c (k+1) := by
  let t (k : ℕ) := if k = 0 then b + u k else u k
  have zero : (∑ k ∈ range (d+1), (t k - v k) * B^k) = a * B^(d+1) := by
    rw [← eq, sum_range_succ', sum_range_succ']
    simp only [t, Nat.succ_ne_zero, ↓reduceIte, pow_zero, mul_one]
    ring
  obtain ⟨r, start, last, step⟩ := GrekosFour.carries_iff.mp zero
  refine ⟨fun k => if k = 0 then b else r k, rfl, by simpa using last, ?_⟩
  intro k hk
  cases k with
  | zero => simpa [t, start] using step 0 hk
  | succ k => simpa [t] using step (k+1) hk

/-- Ten digits of magnitude at most B + 501, compared with a target of
magnitude at most 5500, never produce a carry of magnitude above twelve. -/
theorem carry_bound (large : 6000 ≤ B)
    (bounds : ∀ k < d+1, |u k - v k| ≤ 10 * (B + 501) + 5500)
    (start : |c 0| < 10) (step : ∀ k < d+1, c k + u k - v k = B * c (k+1)) :
    ∀ k ≤ d+1, |c k| ≤ 12 := by
  have pos : 0 < B := by omega
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    have prior := abs_le.mp (ih (Nat.le_of_lt hk))
    have digit := abs_le.mp (bounds k hk)
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [← abs_of_pos pos, ← abs_mul, ← step k hk, abs_of_pos pos]
    exact abs_le.mpr (by omega)

/-- At the guard the discrepancy plus the incoming carry is strictly
between zero and the radix. The final carry a is arbitrary. -/
theorem guard_discrepancy (large : 6000 ≤ B) (small : |b| < 10)
    (bounds : ∀ k < d+1, |u k - v k| ≤ 10 * (B + 501) + 5500)
    {j : ℕ} (hj : j ≤ d) (lo : 500 ≤ u j - v j) (hi : u j - v j ≤ 5500) :
    b + (∑ k ∈ range (d+1), (u k - v k) * B^k) ≠ a * B^(d+1) := by
  intro eq
  obtain ⟨r, start, _, step⟩ := carries_of_offset eq
  have bound := abs_le.mp (carry_bound large bounds (by rwa [start]) step j (by omega))
  have here := step j (by omega)
  have pos : 0 < B := by omega
  have lower : 0 < r (j+1) := (mul_pos_iff_of_pos_left pos).mp (by omega)
  have upper : r (j+1) < 1 := (mul_lt_mul_iff_right₀ pos).mp (by rw [mul_one]; omega)
  omega


def H (B : ℤ) (d : ℕ) := B ^ (d+1)
def G (B : ℤ) (d : ℕ) := 1000000 * H B d
def L (B : ℤ) (d : ℕ) := 100 * G B d
def delta (B : ℤ) (d : ℕ) := 100 * ∑ k ∈ range d, B ^ (k+1)
def K (B : ℤ) (d : ℕ) := 5 * L B d - 55 * delta B d

/-- Use signed displacements t and r for the two endpoints. Grid choices
take r identically zero. -/
def coefficient (B : ℤ) (d : ℕ) (j μ e t : ℤ) (r : ℕ → ℤ) :=
  j * G B d - μ * delta B d + e + t * H B d + ∑ k ∈ range (d+1), r k * B^k

def digit (μ e : ℤ) (r : ℕ → ℤ) (k : ℕ) :=
  (if k = 0 then e else -(100 * μ)) + r k

theorem expansion (B : ℤ) (d : ℕ) (j μ e t : ℤ) (r : ℕ → ℤ) :
    coefficient B d j μ e t r = (j * 1000000 + t) * H B d +
      ∑ k ∈ range (d+1), digit μ e r k * B^k := by
  have lower : (∑ k ∈ range (d+1), (if k = 0 then e else -(100 * μ)) * B^k)
      = e - μ * delta B d := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_zero, mul_one, ← mul_sum, delta]
    ring
  simp only [coefficient, digit, add_mul, sum_add_distrib, lower, G]
  ring

theorem target_expansion (B : ℤ) (d : ℕ) :
    K B d = 500 * 1000000 * H B d +
      ∑ k ∈ range (d+1), digit 55 0 (fun _ => 0) k * B^k := by
  have eq := expansion B d 500 55 0 0 (fun _ => 0)
  simp only [coefficient, zero_mul, add_zero, sum_const_zero] at eq
  rw [← eq]
  unfold K L
  ring

variable {ι : Type*} {s : Finset ι} {P N : ℤ} {μ e low : ι → ℤ}
  {r : ι → ℕ → ℤ}

private theorem sum_bound (size : s.card ≤ 10) (f : ι → ℤ) {M : ℤ}
    (hM : 0 ≤ M) (u : ∀ i ∈ s, f i ≤ M) : (∑ i ∈ s, f i) ≤ 10 * M := by
  refine (sum_le_sum u).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by omega) hM

/-- A putative representation forces the initial carry to be the exact
quotient from the middle layer, between zero and nine. -/
theorem initial_carry {w : ι → ℤ} {k : ℤ} (size : s.card ≤ 10)
    (pos : 0 < P) (rep : ∀ i ∈ s, 0 ≤ low i ∧ low i < P)
    (target : 0 ≤ N ∧ N < P)
    (eq : (∑ i ∈ s, (low i + w i * P)) = N + k * P) :
    let b := ((∑ i ∈ s, low i) - N) / P
    b + (∑ i ∈ s, w i) = k ∧ 0 ≤ b ∧ b < 10 := by
  rw [sum_add_distrib, ← sum_mul] at eq
  have mul : (∑ i ∈ s, low i) - N = (k - ∑ i ∈ s, w i) * P := by
    rw [sub_mul]
    omega
  dsimp only
  rw [Int.ediv_eq_of_eq_mul_left pos.ne' mul]
  have lo := sum_nonneg (s := s) (f := low) fun i hi => (rep i hi).1
  have hi := sum_bound size low (M := P - 1) (by omega)
    (fun i hi => by have := (rep i hi).2; omega)
  refine ⟨by omega, ?_, (mul_lt_mul_iff_left₀ pos).mp (by omega)⟩
  by_contra! neg
  have h : k - (∑ i ∈ s, w i) ≤ -1 := by omega
  have := mul_le_mul_of_nonneg_right h pos.le
  omega

private theorem digit_bounds (large : 6000 ≤ B) (size : s.card ≤ 10)
    (lam : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) (err : ∀ i ∈ s, |e i| ≤ 1)
    (rad : ∀ i ∈ s, ∀ k ≤ d, |r i k| < B) (k : ℕ) (hk : k < d+1) :
    |(∑ i ∈ s, digit (μ i) (e i) (r i) k) - digit 55 0 (fun _ => 0) k| ≤
      10 * (B + 501) + 5500 := by
  have sm := (abs_sum_le_sum_abs (fun i => digit (μ i) (e i) (r i) k) s).trans
    (sum_bound size _ (M := B+501) (by omega) (by
      intro i hi
      have m := lam i hi
      have x := abs_le.mp (err i hi)
      have y := abs_lt.mp (rad i hi k (by omega))
      unfold digit
      split <;> apply abs_le.mpr <;> omega))
  have tar : |digit 55 0 (fun _ => 0) k| ≤ 5500 := by
    unfold digit
    split <;> dsimp only <;> decide
  exact (abs_sub _ _).trans (add_le_add sm tar)

private theorem guard_bounds (size : s.card ≤ 10)
    (lam : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) (e : ι → ℤ)
    {k : ℕ} (hk : 0 < k) (skip : ∀ i ∈ s, r i k = 0) :
    let diff := (∑ i ∈ s, digit (μ i) (e i) (r i) k) - digit 55 0 (fun _ => 0) k
    500 ≤ diff ∧ diff ≤ 5500 := by
  have lower := sum_bound size (fun i => -digit (μ i) (e i) (r i) k)
    (M := 500) (by decide) (by
      intro i hi
      rw [digit, ite_eq_right hk.ne', skip i hi]
      have := lam i hi
      omega)
  rw [sum_neg_distrib] at lower
  have upper : (∑ i ∈ s, digit (μ i) (e i) (r i) k) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    rw [digit, ite_eq_right hk.ne', skip i hi]
    have := lam i hi
    omega
  have tar : digit 55 0 (fun _ => 0) k = -5500 := by
    rw [digit, ite_eq_right hk.ne']
    rfl
  dsimp only
  rw [tar]
  omega

private theorem sum_expansion (B : ℤ) (d : ℕ) (s : Finset ι)
    (j μ e t : ι → ℤ) (r : ι → ℕ → ℤ) :
    (∑ i ∈ s, coefficient B d (j i) (μ i) (e i) (t i) (r i)) =
      (∑ i ∈ s, (j i * 1000000 + t i)) * H B d +
        ∑ k ∈ range (d+1), (∑ i ∈ s, digit (μ i) (e i) (r i) k) * B^k := by
  simp_rw [expansion]
  rw [sum_add_distrib, sum_comm (s := s) (t := range (d+1))]
  simp only [sum_mul]

/-- One positive digit with zero displacements rules out the upper
equality with any initial offset of magnitude below ten, regardless of
the endpoint index j or the signed grid shift t. -/
theorem coefficient_exclusion (large : 6000 ≤ B) (size : s.card ≤ 10)
    (lam : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) (err : ∀ i ∈ s, |e i| ≤ 1)
    (rad : ∀ i ∈ s, ∀ k ≤ d, |r i k| < B)
    (skip : ∃ k, 0 < k ∧ k ≤ d ∧ ∀ i ∈ s, r i k = 0)
    (small : |b| < 10) (j t : ι → ℤ) :
    b + (∑ i ∈ s, coefficient B d (j i) (μ i) (e i) (t i) (r i)) ≠ K B d := by
  intro eq
  obtain ⟨k, pos, hk, zero⟩ := skip
  obtain ⟨lo, hi⟩ := guard_bounds size lam e pos zero
  refine guard_discrepancy
    (u := fun m => ∑ i ∈ s, digit (μ i) (e i) (r i) m)
    (v := digit 55 0 (fun _ => 0))
    (a := 500 * 1000000 - ∑ i ∈ s, (j i * 1000000 + t i))
    large small (digit_bounds large size lam err rad) hk lo hi ?_
  rw [sum_expansion, target_expansion] at eq
  rw [← show H B d = B ^ (d+1) from rfl]
  simp only [sub_mul, sum_sub_distrib]
  omega

/-- Exclude the integer gap for guarded lifts of middle representatives. -/
theorem gap_exclusion (large : 6000 ≤ B) (size : s.card ≤ 10)
    (pos : 0 < P) (rep : ∀ i ∈ s, 0 ≤ low i ∧ low i < P)
    (target : 0 ≤ N ∧ N < P)
    (lam : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) (err : ∀ i ∈ s, |e i| ≤ 1)
    (rad : ∀ i ∈ s, ∀ k ≤ d, |r i k| < B)
    (skip : ∃ k, 0 < k ∧ k ≤ d ∧ ∀ i ∈ s, r i k = 0)
    (j t : ι → ℤ) :
    (∑ i ∈ s, (low i + coefficient B d (j i) (μ i) (e i) (t i) (r i) * P)) ≠
      N + K B d * P := by
  intro eq
  obtain ⟨sum, lo, hi⟩ := initial_carry size pos rep target eq
  exact coefficient_exclusion large size lam err rad skip (abs_lt.mpr ⟨by omega, hi⟩) j t sum

/-- Choose a schedule before seeing the lifts. A grid occurrence has
label none. A high occurrence has label some (row, slot), and only
the selected slot may have nonzero displacement at a positive digit.
Different terms may carry the same label. If every row misses a slot,
the gap cannot be represented. -/
theorem scheduled_exclusion {R : Type*} [Fintype R] {bits : ℕ}
    (large : 6000 ≤ B) (codes : Fintype.card R ≤ 2^bits)
    (room : (bits+1)^45 * 5^(2^45) ≤ d) :
    ∃ code : R → Fin bits → Bool, Function.Injective code ∧
    ∃ schedule : ℕ → Sample bits,
    ∀ {ι : Type*} (s : Finset ι) (label : ι → Option (R × Fin 5))
      (P N : ℤ) (low j μ e t : ι → ℤ) (r : ι → ℕ → ℤ),
      s.card ≤ 10 → 0 < P → (∀ i ∈ s, 0 ≤ low i ∧ low i < P) → 0 ≤ N ∧ N < P →
      (∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 5) → (∀ i ∈ s, |e i| ≤ 1) →
      (∀ i ∈ s, ∀ k ≤ d, |r i k| < B) →
      (∀ a, ∃ slot, ∀ i ∈ s, label i ≠ some (a, slot)) →
      (∀ i ∈ s, ∀ k, 0 < k → k ≤ d → r i k ≠ 0 →
        ∃ a, label i = some (a, pick (schedule k) (code a))) →
      (∑ i ∈ s, (low i + coefficient B d (j i) (μ i) (e i) (t i) (r i) * P)) ≠
        N + K B d * P := by
  classical
  obtain ⟨code, inj, schedule, avoid⟩ := selector_exists codes room
  refine ⟨code, inj, schedule, ?_⟩
  intro ι s label P N low j μ e t r size pos rep target lam err rad miss rule
  apply gap_exclusion large size pos rep target lam err rad _ j t
  let occ := eraseNone (s.image label)
  have few : occ.card ≤ 10 := (card_eraseNone_le _).trans (card_image_le.trans size)
  have missing : ∀ a, ∃ slot, (a, slot) ∉ occ := by
    intro a
    obtain ⟨slot, h⟩ := miss a
    refine ⟨slot, fun mem => ?_⟩
    obtain ⟨i, hi, eq⟩ := mem_image.mp (mem_eraseNone.mp mem)
    exact h i hi eq
  obtain ⟨k, hk, kd, zero⟩ := avoid occ few missing
  refine ⟨k, hk, kd, ?_⟩
  intro i hi
  by_contra nonzero
  obtain ⟨a, eq⟩ := rule i hi k hk kd nonzero
  exact zero (a, pick (schedule k) (code a))
    (mem_eraseNone.mpr (mem_image.mpr ⟨i, hi, eq⟩)) rfl

end GrekosSix.Guard
