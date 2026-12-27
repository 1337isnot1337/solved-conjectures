import GrekosGuardDigits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# From independent candidate slots to short carry tests

Fix the decoded words and the applicable pins. At one place each slot
now ranges over a signed integer interval, possibly a singleton. For a
candidate of length p = h-2 we obtain the carry bound 100h and the exact
local criterion directly from the individual slot bounds.
-/

namespace GrekosGuard
open Finset

variable {p h L w : ℕ} {Q a T : ℤ} {R : ℕ → Prop}
  {lo hi : ℕ → Fin p → ℤ} {d e : ℕ → ℤ}

/-- The full interval between the endpoint sums is attainable, including
when every slot is fixed. -/
theorem sum_intervals_iff {l u : Fin p → ℤ} {t : ℤ} (ordered : ∀ r, l r ≤ u r) :
    t ∈ Set.Icc (∑ r, l r) (∑ r, u r) ↔
      ∃ x : Fin p → ℤ, (∀ r, x r ∈ Set.Icc (l r) (u r)) ∧ ∑ r, x r = t := by
  constructor
  · intro mem
    induction p generalizing t with
    | zero =>
      refine ⟨l, fun r => Fin.elim0 r, ?_⟩
      simp only [Finset.univ_eq_empty, sum_empty, Set.Icc_self, Set.mem_singleton_iff] at mem
      simpa using mem.symm
    | succ p ih =>
      have tail : (∑ r : Fin p, l r.succ) ≤ ∑ r : Fin p, u r.succ :=
        sum_le_sum fun r _ => ordered _
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ u, ← Set.Icc_add_Icc (ordered 0) tail] at mem
      obtain ⟨v, hv, s, hs, rfl⟩ := mem
      obtain ⟨x, inside, sum⟩ := ih (fun r => ordered r.succ) hs
      refine ⟨Fin.cons v x, ?_, ?_⟩
      · intro r
        cases r using Fin.cases with
        | zero => exact hv
        | succ i => simpa only [Fin.cons_succ] using inside i
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum]
  · rintro ⟨x, inside, rfl⟩
    exact ⟨sum_le_sum fun i _ => (inside i).1, sum_le_sum fun i _ => (inside i).2⟩

/-- The aggregate candidate digit set at one place. -/
def totals (lo hi : ℕ → Fin p → ℤ) (j : ℕ) : Set ℤ :=
  Set.Icc (∑ r, lo j r) (∑ r, hi j r)

private theorem realize (ordered : ∀ j < L, ∀ r, lo j r ≤ hi j r)
    (inside : ∀ j < L, d j ∈ totals lo hi j) :
    ∃ x : ℕ → Fin p → ℤ, ∀ j < L,
      (∀ r, x j r ∈ Set.Icc (lo j r) (hi j r)) ∧ ∑ r, x j r = d j := by
  refine Classical.axiomOfChoice (r := fun (j : ℕ) (x : Fin p → ℤ) =>
    j < L → (∀ r, x r ∈ Set.Icc (lo j r) (hi j r)) ∧ ∑ r, x r = d j) ?_
  intro j
  by_cases hj : j < L
  · obtain ⟨x, ok⟩ := (sum_intervals_iff (ordered j hj)).mp (inside j hj)
    exact ⟨x, fun _ => ok⟩
  exact ⟨fun _ => 0, fun h => (hj h).elim⟩

private theorem discrepancy (few : p+1 ≤ h) (large : 200*(h : ℤ) < Q)
    {l u : Fin p → ℤ} {t z : ℤ} (slots : ∀ r, -(2*Q) ≤ l r ∧ u r ≤ 2*Q)
    (target : |z| ≤ 2*Q) (mem : t ∈ Set.Icc (∑ r, l r) (∑ r, u r)) :
    |t - z| ≤ 100*(h : ℤ) * (Q-1) := by
  have upper : t ≤ p * (2*Q) := by
    apply mem.2.trans
    simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_card_nsmul univ u (2*Q) (fun r _ => (slots r).2)
  have lower : -(p * (2*Q)) ≤ t := by
    apply le_trans _ mem.1
    have le : (∑ _r : Fin p, -(2*Q)) ≤ ∑ r, l r := sum_le_sum fun r _ => (slots r).1
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg] using le
  calc
    |t - z| ≤ (p : ℤ) * (2*Q) + 2*Q := abs_le.mpr (by have := abs_le.mp target; omega)
    _ = ((p : ℤ)+1) * (2*Q) := by rw [add_mul, one_mul]
    _ ≤ (h : ℤ) * (100*(Q-1)) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    _ = 100*(h : ℤ) * (Q-1) := by rw [← mul_assoc, mul_comm (h : ℤ)]

/-- For any fixed candidate with independent signed digit intervals, the
middle congruence or upper equality (T = 0) is equivalent to checking
only windows with at most w+1 digits. The target digit at zero may
already incorporate the low-coordinate correction. -/
theorem candidate_iff (few : p+1 ≤ h) (large : 200*(h : ℤ) < Q)
    (ordered : ∀ j < L, ∀ r, lo j r ≤ hi j r)
    (slots : ∀ j < L, ∀ r, -(2*Q) ≤ lo j r ∧ hi j r ≤ 2*Q)
    (target : ∀ j < L, |e j| ≤ 2*Q)
    (fixed : ∀ j < L, R j → ∀ r, lo j r = hi j r)
    (often : ∀ i, i + w ≤ L → ∃ j, i ≤ j ∧ j < i + w ∧ R j) :
    (∃ x : ℕ → Fin p → ℤ, (∀ j < L, ∀ r, x j r ∈ Set.Icc (lo j r) (hi j r)) ∧
      (∑ j ∈ range L, ((∑ r, x j r) - e j) * Q^j) ≡ a * Q^L [ZMOD T * Q^L]) ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+w+1 →
        Window Q (100*h) (totals lo hi) e (fun u => u ≡ a [ZMOD T]) L i k := by
  have reset (j : ℕ) (hj : j < L) (rj : R j) : ∃ z, totals lo hi j = {z} := by
    unfold totals
    rw [show lo j = hi j from funext (fixed j hj rj)]
    exact ⟨_, Set.Icc_self _⟩
  have bound (j : ℕ) (hj : j < L) (t : ℤ) (mem : t ∈ totals lo hi j) :
      |t - e j| ≤ 100*(h : ℤ) * (Q-1) :=
    discrepancy few large (slots j hj) (target j hj) mem
  rw [← modEq_windows_iff (by omega) (by omega) bound reset often]
  constructor
  · rintro ⟨x, inside, eq⟩
    exact ⟨fun j => ∑ r, x j r, fun j hj =>
      (sum_intervals_iff (ordered j hj)).mpr ⟨x j, inside j hj, rfl⟩, eq⟩
  rintro ⟨d, inside, eq⟩
  obtain ⟨x, hx⟩ := realize ordered inside
  refine ⟨x, fun j hj => (hx j hj).1, ?_⟩
  have same : (∑ j ∈ range L, ((∑ r, x j r) - e j) * Q^j) =
      ∑ j ∈ range L, (d j - e j) * Q^j := by
    refine sum_congr rfl fun j hj => ?_
    rw [(hx j (mem_range.mp hj)).2]
  rwa [same]

end GrekosGuard
