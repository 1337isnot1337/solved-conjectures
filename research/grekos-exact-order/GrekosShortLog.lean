import GrekosShortBound
import Mathlib.Data.Nat.Log

/-!
# An explicit choice of the batch size

For m ≥ 1024, round twice the ceiling binary logarithm of m up to a power of two.
The previous scalar estimate covers the smaller orders.
-/
namespace GrekosScalar
open Pointwise
open scoped symmDiff

variable {m h : ℕ}

private theorem square_le_power (x : ℕ) (hx : 12 ≤ x) :
    (4*(x+1))^2 ≤ 2^x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rw [pow_succ (2 : ℕ) x]
    nlinarith

/-- Number of initial stages before switching to the scalar iteration. -/
def shortStages (m : ℕ) := Nat.clog 2 (2 * Nat.clog 2 m)

/-- The rounded batch satisfies every size hypothesis and grows at most
linearly in the ceiling binary logarithm. -/
theorem short_parameters (hm : 1024 ≤ m) :
    let b := 2^shortStages m
    16 ≤ b ∧ b^2 ≤ m ∧ m^2 ≤ 2^b ∧ b < 4 * Nat.clog 2 m := by
  let L := Nat.clog 2 m
  let t := shortStages m
  have hL : 10 ≤ L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    ((by decide : 2^9 < 1024).trans_le hm)
  have lo : 2 * L ≤ 2^t := Nat.le_pow_clog (by decide) _
  have up : 2^t < 4 * L := by
    have aux : 2^(t-1) < 2 * L :=
      Nat.pow_pred_clog_lt_self (by decide) (by omega : 1 < 2*L)
    have ht : 0 < t := Nat.clog_pos (by decide) (by omega : 1 < 2*L)
    have eq := pow_succ (2 : ℕ) (t-1)
    rw [Nat.sub_add_cancel ht] at eq
    omega
  change 16 ≤ 2^t ∧ (2^t)^2 ≤ m ∧ m^2 ≤ 2^(2^t) ∧ 2^t < 4*L
  refine ⟨by omega, ?_, ?_, up⟩
  · by_cases small : L ≤ 16
    · have h : t ≤ 5 := Nat.clog_le_of_le_pow (by omega : 2*L ≤ 2^5)
      exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) h) 2).trans hm
    have bound := square_le_power (L-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at bound
    exact (Nat.pow_le_pow_left up.le 2).trans
      (bound.trans (Nat.pow_pred_clog_lt_self (by decide) (by omega : 1 < m)).le)
  · calc
      m^2 ≤ (2^L)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
      _ = 2^(2*L) := by rw [← pow_mul, Nat.mul_comm L]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) lo

/-- Absorb the factor in front of the array size into the base. -/
theorem short_size_log (hm : 1024 ≤ m) :
    6*m^2*batchN m (2^shortStages m) <
      (2^13 * (Nat.clog 2 m)^2)^(2^(m+1)) := by
  let b := 2^shortStages m
  obtain ⟨hb, hs, hn, hl⟩ := short_parameters hm
  have hle : b ≤ m := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans hs
  have bpos : 0 < b := by omega
  have small : 6*m^2 < 2^(2^(m+1)) := by
    calc
      _ < 2^3*2^b := Nat.mul_lt_mul_of_lt_of_le (by decide) hn (by positivity)
      _ = 2^(3+b) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        rw [pow_succ]
        have : m < 2^m := Nat.lt_two_pow_self
        omega)
  unfold batchN
  calc
    _ < 2^(2^(m+1))*(256*b^2)^(2^(m+1)) :=
      Nat.mul_lt_mul_of_pos_right small (by positivity)
    _ = (2*(256*b^2))^(2^(m+1)) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by
      rw [show 2^13 * (Nat.clog 2 m)^2 = 2*(256*(4*Nat.clog 2 m)^2) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl.le _))) _

private theorem short_all_orders {α : Type*} {E : Set α} (hh : 3 ≤ h)
    (scalar : E.Finite ∧ E.ncard < 2*(16*(h-1)^2)^(2^h))
    (batch : ∀ {b t : ℕ}, 16 ≤ b → b^2 ≤ h-1 → b = 2^t → (h-1)^2 ≤ 2^b →
      E.Finite ∧ E.ncard ≤ 6*(h-1)^2*batchN (h-1) b) :
    E.Finite ∧ E.ncard < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h) := by
  refine ⟨scalar.1, ?_⟩
  by_cases large : 1024 ≤ h-1
  · obtain ⟨hb, hm, hn, _⟩ := short_parameters large
    have fit := (batch hb hm rfl hn).2.trans_lt (short_size_log large)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at fit
    exact fit.trans_le (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (by decide : 2^13 ≤ 2^19)) _)
  have factor : h-1 ≤ 128 * Nat.clog 2 (h-1) := by
    by_cases small : h-1 ≤ 128
    · have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < h-1)
      omega
    have : 7 < Nat.clog 2 (h-1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
    omega
  apply scalar.2.trans_le
  calc
    _ ≤ 2^(2^h) * (16*(h-1)^2)^(2^h) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity) _)
    _ = (2*(16*(h-1)^2))^(2^h) := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by
      rw [show 2^19 * (Nat.clog 2 (h-1))^2 =
          2*(16*(128 * Nat.clog 2 (h-1))^2) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left factor _))) _

/-- The double ceiling logarithm is at most h plus a triple ceiling
logarithm and an absolute constant. -/
theorem clog_log_rate {n : ℕ}
    (hn : n < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h)) :
    Nat.clog 2 (Nat.clog 2 n) ≤
      h + Nat.clog 2 (Nat.clog 2 (Nat.clog 2 (h-1))) + 5 := by
  let L := Nat.clog 2 (h-1)
  let w := Nat.clog 2 L
  let t := Nat.clog 2 w
  have hw : 19 + w*2 ≤ 2^t * 2^5 := by
    have : w ≤ 2^t := Nat.le_pow_clog (by decide) _
    have hp : 0 < 2^t := by positivity
    omega
  apply Nat.clog_le_of_le_pow
  apply Nat.clog_le_of_le_pow
  refine hn.le.trans ?_
  calc
    _ ≤ (2^19 * (2^w)^2)^(2^h) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) L) _)) _
    _ = 2^((19 + w*2) * 2^h) := by rw [← pow_mul, ← pow_add, ← pow_mul]
    _ ≤ 2^(2^(h+t+5)) := Nat.pow_le_pow_right (by decide) (by
      rw [pow_add (2 : ℕ) (h+t), pow_add (2 : ℕ) h, mul_assoc, mul_comm (2^h)]
      exact Nat.mul_le_mul_right _ hw)

variable {H : Type*} [AddCommGroup H]

/-- Parameter-free estimate for sets invariant up to finite symmetric differences. -/
theorem uniform_log_rate (hh : 3 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h) :=
  short_all_orders hh (uniform_rate hh T A diff base)
    fun hb hm ht hn => short_uniform_rate hb hm ht hn T A diff base

/-- Parameter-free estimate for translatable semigroups. -/
theorem semigroup_log_rate (hh : 3 ≤ h) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ c ∈ T, a+c ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h) :=
  short_all_orders hh (semigroup_rate hh T A closed diff shift base)
    fun hb hm ht hn => short_semigroup_rate hb hm ht hn T A closed diff shift base

/-- Parameter-free estimate for asymptotic bases of ℕ. -/
theorem nat_log_rate (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard < (2^19 * (Nat.clog 2 (h-1))^2)^(2^h) :=
  short_all_orders hh (nat_rate hh A base)
    fun hb hm ht hn => short_nat_rate hb hm ht hn A base

end GrekosScalar
