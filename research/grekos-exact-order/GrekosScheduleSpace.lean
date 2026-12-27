import GrekosScheduleBlocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Space for guard and reading schedules

Both row lists and the degrees are fixed. The bit lengths may be
bounded by arbitrary fixed powers of the scale parameter. The exact
capacity inequality then holds at all sufficiently large scales.
-/

namespace GrekosSchedule
open Finset

private theorem eventual_bound (A k : ℕ) :
    ∃ W > 0, ∀ x ≥ W, A*x^k ≤ 2^x := by
  let c := 2*(k+1)
  refine ⟨(A*c^k+1)*(k+1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), ?_⟩
  intro x lower
  let t := x / (k+1)
  have large : A*c^k + 1 ≤ t := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr lower
  have rem : x % (k+1) < k+1 := Nat.mod_lt x (Nat.succ_pos k)
  have eq : x % (k+1) + (k+1)*t = x := Nat.mod_add_div ..
  have first : k+1 ≤ (k+1)*t := Nat.le_mul_of_pos_right _ (by omega)
  have bound : x ≤ c*t := by
    unfold c
    rw [Nat.mul_assoc]
    omega
  calc
    A*x^k ≤ A*(c*t)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = A*c^k*t^k := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ t*t^k := Nat.mul_le_mul_right _ (by omega)
    _ = t^(k+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ (2^t)^(k+1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2^((k+1)*t) := by rw [← Nat.pow_mul, Nat.mul_comm t]
    _ ≤ 2^x := Nat.pow_le_pow_right (by decide) (by omega)

/-- Every sufficiently large parameter x admits a schedule on 2^x digits
for all identifier lengths up to x^I and word lengths up to x^E. -/
theorem schedule_eventually {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
    (width : R → ℕ) (degree : C → ℕ) (m B I E : ℕ)
    (positive : ∀ r, 0 < width r) (bounded : ∀ c, degree c ≤ m-1) :
    ∃ W : ℕ, ∀ x ≥ W, ∀ b ≤ x^I, ∀ w ≤ x^E,
      ∃ s : ℕ → Guard m b width ⊕ Reading w degree, Runs B (2^x) s := by
  let k := budget m
  let M := ∏ r, (width r)^(2^k)
  let count := ∑ c, degree c
  let e := max (I*k) (E*(m-1))
  obtain ⟨W, pos, eventual⟩ := eventual_bound ((2^k*M+count)*(B+1)) e
  refine ⟨W, ?_⟩
  intro x hx b hb w hw
  have xp := pos.trans_le hx
  have guards : (b+1)^k*M ≤ 2^k*M*x^e := by
    have h : 0 < x^I := Nat.pow_pos xp
    calc
      (b+1)^k*M ≤ (2*x^I)^k*M :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2^k*M*x^(I*k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm]
      _ ≤ 2^k*M*x^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (le_max_left ..))
  have readings : (∑ c, ∑ j : Fin (degree c), w^(j.val+1)) ≤ count*x^e := by
    unfold count
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    calc
      (∑ j : Fin (degree c), w^(j.val+1)) ≤ ∑ _j : Fin (degree c), x^e := by
        refine Finset.sum_le_sum fun j _ => ?_
        have deg : E*(j.val+1) ≤ e :=
          (Nat.mul_le_mul_left E (j.isLt.trans_le (bounded c))).trans (le_max_right ..)
        exact (Nat.pow_le_pow_left hw _).trans (by
          rw [← Nat.pow_mul]
          exact Nat.pow_le_pow_right xp deg)
      _ = degree c * x^e := by simp
  apply (schedule_iff degree positive).mpr
  exact (Nat.mul_le_mul_right (B+1) (Nat.add_le_add guards readings)).trans (by
    rw [← Nat.add_mul, Nat.mul_right_comm]
    exact eventual x hx)

end GrekosSchedule
