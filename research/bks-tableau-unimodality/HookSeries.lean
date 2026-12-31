import HookAudit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Short denominators for shapes with three or four cells off a row

We use four integer sequences for the reciprocals of the hook products
after removing one corner. Each sequence has constant second difference
at step twelve. The coefficients are checked here from the recurrence.
-/

namespace HookAudit.Thin

structure Series where
  sizes : List ℕ
  values : List ℕ
  steps : List ℕ
  curve : ℕ

def Series.coeff (s : Series) (k : ℕ) : ℤ :=
  let t : ℤ := ↑(k/12)
  ((s.values[k%12]?.getD 0 : ℕ) : ℤ) + ↑(s.steps[k%12]?.getD 0) * t +
    (s.curve : ℤ) * t * (t-1)

def b32 : Series := ⟨[3,2], [1,0,1,1,1,1,2,1,2,2,2,2], List.replicate 12 2, 0⟩
def b31 : Series := ⟨[3,1], [1,1,1,2,2,2,3,3,3,4,4,4], List.replicate 12 4, 0⟩
def b432 : Series :=
  ⟨[4,3,2], [1,0,1,1,2,1,3,2,4,3,5,4], [6,5,7,6,8,7,9,8,10,9,11,10], 3⟩
def b421 : Series :=
  ⟨[4,2,1], [1,1,2,2,4,4,6,6,9,9,12,12], [15,15,18,18,21,21,24,24,27,27,30,30], 9⟩

theorem increase (s : Series) (n : ℕ) : s.coeff n ≤ s.coeff (n+12) := by
  have e : s.coeff (n+12) - s.coeff n =
      ↑(s.steps[n%12]?.getD 0) + 2 * (s.curve : ℤ) * ↑(n/12) := by
    simp only [Series.coeff,Nat.add_mod_right,Nat.add_div_right _ (by decide : 0 < 12),
      Int.natCast_add,Int.natCast_one]
    ring
  exact sub_nonneg.mp (by rw [e]; positivity)

theorem nonneg (s : Series) (n : ℕ) : 0 ≤ s.coeff n := by
  by_cases h : n/12 = 0
  · simp [Series.coeff,h]
  have h₁ : 0 ≤ ((n/12 : ℕ) : ℤ) - 1 := by omega
  unfold Series.coeff
  dsimp only
  positivity

theorem curve12 (s : Series) (n : ℕ) :
    s.coeff (n+24) - 2*s.coeff (n+12) + s.coeff n = 2*(s.curve : ℤ) := by
  rw [show n+24 = n+12+12 by rfl]
  simp only [Series.coeff,Nat.add_mod_right,Nat.add_div_right _ (by decide : 0 < 12),
    Int.natCast_add,Int.natCast_one]
  ring

theorem curve24 (s : Series) (n : ℕ) :
    s.coeff (n+48) - 2*s.coeff (n+24) + s.coeff n = 8*(s.curve : ℤ) := by
  have a := curve12 s n
  have b := curve12 s (n+12)
  have c := curve12 s (n+24)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c
  omega

theorem curve36 (s : Series) (n : ℕ) :
    s.coeff (n+72) - 2*s.coeff (n+36) + s.coeff n = 18*(s.curve : ℤ) := by
  have a := curve12 s n
  have b := curve12 s (n+12)
  have c := curve12 s (n+24)
  have d := curve12 s (n+36)
  have e := curve12 s (n+48)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c d e
  omega


private theorem affine (A : List ℕ) {f : Seq} {m : ℕ}
    (h : ∀ n, m ≤ n → f (n+24) - 2*f (n+12) + f n = 0)
    (n : ℕ) (le : m + A.sum ≤ n) :
    factors A f (n+24) - 2*factors A f (n+12) + factors A f n = 0 := by
  induction A generalizing f m with
  | nil => exact h n le
  | cons x A ih =>
    rw [List.sum_cons] at le
    apply ih (m := m+x) _ (by omega)
    intro k hk
    have a := h k (by omega)
    have b := h (k-x) (by omega)
    rw [show k-x+12=k+12-x by omega,show k-x+24=k+24-x by omega] at b
    simp only [diff,ite_eq_left (show x ≤ k by omega),
      ite_eq_left (show x ≤ k+12 by omega),ite_eq_left (show x ≤ k+24 by omega)]
    omega

private theorem identify (s : Series) (h : ℕ) (l : List ℕ) (e : s.sizes = h :: l)
    (short : h + l.sum ≤ 12)
    (table : ∀ k : Fin 36, factors s.sizes s.coeff k.val = start k.val) :
    factors s.sizes s.coeff = start := by
  have rel (n : ℕ) (hn : 12 ≤ n) : factors s.sizes s.coeff (n+24) -
      2 * factors s.sizes s.coeff (n+12) + factors s.sizes s.coeff n = 0 := by
    rw [e,factors]
    apply affine l (m := h) _ n (by omega)
    intro k hk
    have a := curve12 s k
    have b := curve12 s (k-h)
    rw [show k-h+12=k+12-h by omega,show k-h+24=k+24-h by omega] at b
    simp only [diff,ite_eq_left hk, ite_eq_left (show h ≤ k+12 by omega),
      ite_eq_left (show h ≤ k+24 by omega)]
    omega
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 36
    · exact table ⟨k,small⟩
    have a := rel (k-24) (by omega)
    rw [Nat.sub_add_cancel (by omega : 24 ≤ k),ih _ (show k-24+12 < k by omega),
      ih _ (show k-24 < k by omega)] at a
    unfold start at a ⊢
    rw [ite_eq_right (show k-24+12 ≠ 0 by omega),ite_eq_right (show k-24 ≠ 0 by omega),
      mul_zero,sub_zero,add_zero] at a
    rw [ite_eq_right (show k ≠ 0 by omega)]
    exact a

theorem denom32 : factors [3,2] b32.coeff = start :=
  identify b32 3 [2] rfl (by decide) (by decide +kernel)

theorem denom31 : factors [3,1] b31.coeff = start :=
  identify b31 3 [1] rfl (by decide) (by decide +kernel)

theorem denom432 : factors [4,3,2] b432.coeff = start :=
  identify b432 4 [3,2] rfl (by decide) (by decide +kernel)

theorem denom421 : factors [4,2,1] b421.coeff = start :=
  identify b421 4 [2,1] rfl (by decide) (by decide +kernel)

end HookAudit.Thin
