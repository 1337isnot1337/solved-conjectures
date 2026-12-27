import GrekosGuardWindows
import Mathlib.Data.Int.ModEq

/-!
# Digit equations at both scales

Reuse the signed place-value identity from GrekosFour. A terminal
condition modulo T gives the middle test. Taking T = 0 gives equality
at the upper scale, including the signed top contribution.
-/

namespace GrekosGuard
open Finset

variable {L w : ℕ} {Q b a T : ℤ} {Digit : ℕ → Set ℤ}
  {c d e : ℕ → ℤ} {finish : ℤ → Prop} {R : ℕ → Prop}

/-- A uniform discrepancy bound keeps the path inside the carry range. -/
theorem carry_bound (pos : 0 < Q) (nonneg : 0 ≤ b)
    (bounds : ∀ j < L, |d j - e j| ≤ b * (Q-1))
    (start : c 0 = 0) (step : ∀ j < L, c j + d j - e j = Q * c (j+1)) :
    ∀ j ≤ L, |c j| ≤ b := by
  intro j hj
  induction j with
  | zero => simpa only [start, abs_zero] using nonneg
  | succ j ih =>
    apply (mul_le_mul_iff_right₀ pos).mp
    calc
      Q * |c (j+1)| = |Q * c (j+1)| := by rw [abs_mul, abs_of_pos pos]
      _ = |c j + (d j - e j)| := by rw [← step j hj, add_sub_assoc]
      _ ≤ |c j| + |d j - e j| := abs_add_le _ _
      _ ≤ b + b * (Q-1) := add_le_add (ih (Nat.le_of_lt hj)) (bounds j hj)
      _ = Q * b := by rw [mul_sub, mul_one, mul_comm b Q]; omega

/-- The digit equation for an arbitrary terminal predicate reduces to
the full carry test. A path itself recovers a legal signed digit sum
at each position. -/
theorem digits_iff (pos : 0 < Q) (nonneg : 0 ≤ b)
    (bounds : ∀ j < L, ∀ t ∈ Digit j, |t - e j| ≤ b * (Q-1)) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ Digit j) ∧
      ∃ u, finish u ∧ (∑ j ∈ range L, (d j - e j) * Q^j) = u * Q^L) ↔
      Window Q b Digit e finish L 0 L := by
  constructor
  · rintro ⟨d, allowed, u, ok, eq⟩
    obtain ⟨c, start, last, step⟩ := GrekosFour.carries_iff.mp eq
    have bd := carry_bound pos nonneg (fun j hj => bounds j hj _ (allowed j hj)) start step
    refine ⟨c, fun j _ => bd j, fun j _ hj => ?_, fun _ => start, fun _ => last.symm ▸ ok⟩
    rw [← step j hj, show c j + d j - e j - c j + e j = d j by omega]
    exact allowed j hj
  rintro ⟨c, _, step, start, stop⟩
  refine ⟨fun j => Q * c (j+1) - c j + e j, fun j => step j (Nat.zero_le _),
    c L, stop rfl, GrekosFour.carries_iff.mpr ⟨c, start rfl, rfl, ?_⟩⟩
  intro j _
  omega

private theorem terminal_iff {s v : ℤ} :
    s ≡ a * v [ZMOD T * v] ↔ ∃ u : ℤ, u ≡ a [ZMOD T] ∧ s = u * v := by
  constructor
  · intro eq
    obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp eq
    refine ⟨a - T*r, Int.modEq_iff_dvd.mpr ⟨r, by omega⟩, ?_⟩
    rw [sub_mul, mul_right_comm T r v]
    omega
  · rintro ⟨u, ok, rfl⟩
    exact ok.mul_right'

/-- With a simultaneous reset in every run of width w we need only
w+1 consecutive digit sums at a time. The end congruence is tested
inside the windows reaching L. -/
theorem modEq_windows_iff (nonneg : 0 ≤ b) (large : 2*b < Q)
    (bounds : ∀ j < L, ∀ t ∈ Digit j, |t - e j| ≤ b * (Q-1))
    (fixed : ∀ j < L, R j → ∃ z, Digit j = {z})
    (often : ∀ i, i + w ≤ L → ∃ j, i ≤ j ∧ j < i + w ∧ R j) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ Digit j) ∧
      (∑ j ∈ range L, (d j - e j) * Q^j) ≡ a * Q^L [ZMOD T * Q^L]) ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+w+1 →
        Window Q b Digit e (fun u => u ≡ a [ZMOD T]) L i k := by
  simp_rw [terminal_iff (v := Q^L) (T := T)]
  exact (digits_iff (by omega) nonneg bounds).trans (windows_iff large fixed often)

/-- The upper digit test uses exact equality at the last carry. -/
theorem exact_windows_iff (nonneg : 0 ≤ b) (large : 2*b < Q)
    (bounds : ∀ j < L, ∀ t ∈ Digit j, |t - e j| ≤ b * (Q-1))
    (fixed : ∀ j < L, R j → ∃ z, Digit j = {z})
    (often : ∀ i, i + w ≤ L → ∃ j, i ≤ j ∧ j < i + w ∧ R j) :
    (∃ d : ℕ → ℤ, (∀ j < L, d j ∈ Digit j) ∧
      (∑ j ∈ range L, (d j - e j) * Q^j) = a * Q^L) ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+w+1 →
        Window Q b Digit e (fun u => u = a) L i k := by
  simpa only [zero_mul, Int.ModEq, Int.emod_zero] using
    modEq_windows_iff (T := 0) (a := a) nonneg large bounds fixed often

end GrekosGuard
