import GrekosFourResets
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Find

/-!
# Local tests for bounded signed carries

One digit shared by two windows forces their paths to agree there if
its total is fixed and the radix exceeds twice the carry bound. In the
upper test this fixed digit can be a signed offset. The first and last
windows enforce the initial carry and an arbitrary terminal predicate.
-/

namespace GrekosGuard

open GrekosFour (ResetInterval)

/-- A test on the digits in [i,k). The carry at k is included. The same
carry has to meet both end conditions if the entire string is empty. -/
def Window (Q bound : ℤ) (Digit : ℕ → Set ℤ) (e : ℕ → ℤ)
    (finish : ℤ → Prop) (L i k : ℕ) : Prop :=
  ∃ c : ℕ → ℤ,
    (∀ j, i ≤ j → j ≤ k → |c j| ≤ bound) ∧
    (∀ j, i ≤ j → j < k → Q * c (j+1) - c j + e j ∈ Digit j) ∧
    (i = 0 → c 0 = 0) ∧ (k = L → finish (c L))

variable {Q b : ℤ} {Digit : ℕ → Set ℤ} {e : ℕ → ℤ} {finish : ℤ → Prop}
  {L i j k : ℕ} {R : ℕ → Prop}

/-- The window test quantifies over just k-i+1 bounded integers. When
i = k, the single carry must meet both applicable end conditions. -/
theorem finite_window_iff (hik : i ≤ k) :
    Window Q b Digit e finish L i k ↔
      ∃ f : Fin (k-i+1) → ↥(Finset.Icc (-b) b),
        (∀ r : Fin (k-i), Q * (f r.succ).val - (f r.castSucc).val + e (i+r.val)
          ∈ Digit (i+r.val)) ∧
        (i = 0 → (f 0).val = 0) ∧ (k = L → finish (f (Fin.last (k-i))).val) := by
  constructor
  · rintro ⟨c, bd, step, start, last⟩
    let f (r : Fin (k-i+1)) : ↥(Finset.Icc (-b) b) :=
      ⟨c (i+r.val), Finset.mem_Icc.mpr (abs_le.mp (bd _ (by omega) (by omega)))⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro r
      simpa only [f, Fin.val_succ, Fin.val_castSucc, Nat.add_assoc] using
        step (i+r.val) (by omega) (by omega)
    · intro h
      simpa only [f, Fin.val_zero, Nat.add_zero, h] using start h
    · intro h
      simpa only [f, Fin.val_last, Nat.add_sub_of_le hik, ← h] using last h
  rintro ⟨f, step, start, last⟩
  let g (n : ℕ) := f ⟨min (n-i) (k-i), by omega⟩
  have agree (n : ℕ) (r : Fin (k-i+1)) (eq : n = i+r.val) : g n = f r := by
    apply congrArg f
    apply Fin.ext
    change min (n-i) (k-i) = r.val
    omega
  refine ⟨fun n => (g n).val, fun n _ _ => abs_le.mpr (Finset.mem_Icc.mp (g n).property),
    ?_, ?_, ?_⟩
  · intro n lo hi
    let r : Fin (k-i) := ⟨n-i, by omega⟩
    have eq : n = i+r.val := Nat.add_sub_of_le lo |>.symm
    dsimp only
    rw [agree n r.castSucc eq, agree (n+1) r.succ (by rw [Fin.val_succ]; omega)]
    simpa only [← eq] using step r
  · intro h
    dsimp only
    rw [agree 0 0 (by rw [Fin.val_zero]; omega)]
    exact start h
  · intro h
    dsimp only
    rw [agree L (Fin.last (k-i)) (by rw [Fin.val_last]; omega)]
    exact last h

/-- Enlarging digit sets preserves each successful test, and only
target digits in the window need to agree. -/
theorem window_mono {Digit' : ℕ → Set ℤ} {e' : ℕ → ℤ}
    (test : Window Q b Digit e finish L i k)
    (sub : ∀ j, i ≤ j → j < k → Digit j ⊆ Digit' j)
    (same : ∀ j, i ≤ j → j < k → e j = e' j) :
    Window Q b Digit' e' finish L i k := by
  obtain ⟨c, bd, step, start, last⟩ := test
  refine ⟨c, bd, fun j lo hi => sub j lo hi ?_, start, last⟩
  rw [← same j lo hi]
  exact step j lo hi

/-- Even an arbitrary fixed signed digit determines both carries at a
reset. The outgoing carries need no a priori bound. -/
theorem reset_unique {a a' u u' z t : ℤ} (large : 2*b < Q)
    (ha : |a| ≤ b) (ha' : |a'| ≤ b)
    (left : Q*u - a + t = z) (right : Q*u' - a' + t = z) :
    a = a' ∧ u = u' := by
  have h := abs_le.mp ha
  have h' := abs_le.mp ha'
  have gap (x y : ℤ) (lt : x < y) : 2*b < Q*y - Q*x := by
    rw [← mul_sub]
    exact large.trans_le (by
      simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ y - x by omega)
        (show 0 ≤ Q by omega))
  rcases lt_trichotomy u u' with lt | rfl | lt
  · have := gap _ _ lt
    omega
  · omega
  · have := gap _ _ lt
    omega

private theorem glue (large : 2*b < Q) (fixed : ∃ z, Digit j = {z})
    (overlap : j < k) (left : Window Q b Digit e finish L 0 (j+1))
    (right : Window Q b Digit e finish L j k) :
    Window Q b Digit e finish L 0 k := by
  obtain ⟨c, bd, step, start, _⟩ := left
  obtain ⟨c', bd', step', _, last⟩ := right
  obtain ⟨z, hz⟩ := fixed
  have first := step j (Nat.zero_le _) (Nat.lt_succ_self _)
  have second := step' j le_rfl overlap
  rw [hz, Set.mem_singleton_iff] at first second
  have join := reset_unique large (bd j (Nat.zero_le _) (Nat.le_succ _))
    (bd' j le_rfl overlap.le) first second
  let f (n : ℕ) := if n ≤ j then c n else c' n
  have l (n : ℕ) (hn : n ≤ j) : f n = c n := ite_eq_left hn
  have r (n : ℕ) (hn : j ≤ n) : f n = c' n := by
    rcases hn.eq_or_lt with rfl | lt
    · exact (l _ le_rfl).trans join.1
    · exact ite_eq_right lt.not_ge
  refine ⟨f, ?_, ?_, fun _ => (l 0 (Nat.zero_le _)).trans (start rfl), ?_⟩
  · intro n lo hi
    rcases le_total n j with hn | hn
    · rw [l n hn]
      exact bd n lo (by omega)
    · rw [r n hn]
      exact bd' n hn hi
  · intro n lo hi
    rcases lt_or_ge n j with hn | hn
    · rw [l n hn.le, l (n+1) hn]
      exact step n lo (by omega)
    · rw [r n hn, r (n+1) (by omega)]
      exact step' n hn hi
  · intro eq
    rw [r L (by omega)]
    exact last eq

private theorem cover_prefix (large : 2*b < Q)
    (fixed : ∀ j < L, R j → ∃ z, Digit j = {z})
    (tests : ∀ i k, ResetInterval R L i k →
      Window Q b Digit e finish L (i-1) (min (k+1) L))
    (k : ℕ) (le : k ≤ L) (stop : k = L ∨ R k) :
    Window Q b Digit e finish L 0 (min (k+1) L) := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let start (i : ℕ) := i = 0 ∨ R (i-1)
    let i := Nat.findGreatest start k
    have hik : i ≤ k := Nat.findGreatest_le k
    have beginAt : i = 0 ∨ R (i-1) :=
      Nat.findGreatest_spec (P := start) (Nat.zero_le k) (.inl rfl)
    have inside (n : ℕ) (lo : i ≤ n) (hi : n < k) : ¬ R n :=
      fun hn => Nat.findGreatest_is_greatest (P := start) (n := k)
        (show i < n+1 by omega) hi (.inr hn)
    have right := tests i k ⟨hik, le, beginAt, stop, inside⟩
    by_cases h : i = 0
    · rw [h] at right
      exact right
    have reset := beginAt.resolve_left h
    have left := ih (i-1) (by omega) (by omega) (.inr reset)
    rw [min_eq_left (by omega : i-1+1 ≤ L)] at left
    exact glue large (fixed (i-1) (by omega) reset) (by omega) left right

private theorem restrict (all : Window Q b Digit e finish L 0 L) (hi : k ≤ L) :
    Window Q b Digit e finish L i k := by
  obtain ⟨c, bd, step, start, last⟩ := all
  exact ⟨c, fun j _ hj => bd j (Nat.zero_le _) (hj.trans hi),
    fun j _ hj => step j (Nat.zero_le _) (hj.trans_le hi),
    fun _ => start rfl, fun _ => last rfl⟩

/-- Test each maximal reset-free interval with the adjacent reset digits
included. Consecutive resets therefore test one shared boundary carry.
There is no spacing assumption here. -/
theorem reset_intervals_iff (large : 2*b < Q)
    (fixed : ∀ j < L, R j → ∃ z, Digit j = {z}) :
    Window Q b Digit e finish L 0 L ↔
      ∀ i k, ResetInterval R L i k →
        Window Q b Digit e finish L (i-1) (min (k+1) L) := by
  refine ⟨fun all _ _ _ => restrict all (min_le_right _ _), fun tests => ?_⟩
  simpa only [min_eq_right (Nat.le_succ L)] using
    cover_prefix large fixed tests L le_rfl (.inl rfl)

/-- If each run of width w contains a reset, every maximal interval
including its two neighbouring resets uses at most w+1 digits. This also
covers truncated strings and the empty string. -/
theorem windows_iff {w : ℕ} (large : 2*b < Q)
    (fixed : ∀ j < L, R j → ∃ z, Digit j = {z})
    (often : ∀ i, i + w ≤ L → ∃ j, i ≤ j ∧ j < i + w ∧ R j) :
    Window Q b Digit e finish L 0 L ↔
      ∀ i k, i ≤ k → k ≤ L → k ≤ i+w+1 → Window Q b Digit e finish L i k := by
  refine ⟨fun all _ _ _ le _ => restrict all le, fun tests => ?_⟩
  apply (reset_intervals_iff large fixed).mpr
  intro i k h
  have ordered := h.ordered
  have le := h.within
  have short : k < i + w := by
    by_contra! tooLong
    obtain ⟨j, lo, hi, rj⟩ := often i (tooLong.trans le)
    exact h.inside j lo (hi.trans_le tooLong) rj
  exact tests _ _ (by omega) (by omega) (by omega)

end GrekosGuard
