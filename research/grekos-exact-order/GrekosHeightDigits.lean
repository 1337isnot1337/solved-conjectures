import GrekosHeightPair
import Mathlib.Tactic.Choose

/-!
# Independent choices in a guarded row

A selector assigns one free slot to every digit. The row can have
different top capacities in its different slots.
-/

namespace GrekosHeight

open Finset
open scoped Pointwise

variable {m n B d : ℕ}

private theorem allocate (s : Finset (Fin m)) (cap : Fin m → ℕ)
    (fits : n ≤ ∑ i ∈ s, cap i) :
    ∃ t : Fin m → ℕ, (∀ i ∈ s, t i ≤ cap i) ∧ ∑ i ∈ s, t i = n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [sum_empty] at fits
    exact ⟨cap, fun _ _ => le_rfl, by rw [sum_empty]; omega⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at fits
    obtain ⟨t,caps,total⟩ := ih (n := n - cap i) (by omega)
    refine ⟨fun j => if j = i then min n (cap i) else t j, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | mem
      · simp
      simpa only [ite_eq_right (show j ≠ i by rintro rfl; contradiction)] using caps j mem
    rw [sum_insert hi, ite_eq_left rfl]
    have eq : (∑ j ∈ s, if j = i then min n (cap i) else t j) = ∑ j ∈ s, t j := by
      refine sum_congr rfl fun j hj => ite_eq_right ?_
      rintro rfl
      contradiction
    rw [eq, total]
    omega

/-- Allocate exactly the requested total, retaining the specified per-slot caps. -/
theorem distribute (cap : Fin m → ℕ) (fits : n ≤ ∑ i, cap i) :
    ∃ t : Fin m → ℕ, (∀ i, t i ≤ cap i) ∧ ∑ i, t i = n := by
  obtain ⟨t,h,e⟩ := allocate univ cap fits
  exact ⟨t, fun i => h i (mem_univ i), e⟩

private theorem digits_lt (a : ℕ → ℕ) (ha : ∀ j < d, a j < B) :
    ∑ j ∈ range d, a j * B^j < B^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have low := ih fun j h => ha j (by omega)
    have high := Nat.mul_le_mul_right (B^d) (show a d + 1 ≤ B from ha d (by omega))
    rw [Nat.succ_mul] at high
    rw [sum_range_succ, pow_succ', add_comm]
    omega

private theorem digits_exist (pos : 0 < B) (small : n < B^d) :
    ∃ a : ℕ → ℕ, (∀ j < d, a j < B) ∧ ∑ j ∈ range d, a j * B^j = n := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero] at small
    exact ⟨fun _ => 0, fun _ _ => pos, by rw [sum_range_zero]; omega⟩
  | succ d ih =>
    have hp : 0 < B^d := Nat.pow_pos pos
    obtain ⟨a,bound,e⟩ := ih (Nat.mod_lt n hp)
    rw [pow_succ'] at small
    let b := fun j => if j = d then n / B^d else a j
    refine ⟨b, ?_, ?_⟩
    · intro j hj
      by_cases eq : j = d
      · subst j
        simpa [b] using (Nat.div_lt_iff_lt_mul hp).mpr small
      simpa [b, eq] using bound j (by omega)
    have low : ∑ j ∈ range d, b j * B^j = ∑ j ∈ range d, a j * B^j := by
      refine sum_congr rfl fun j hj => ?_
      simp [b, (mem_range.mp hj).ne]
    rw [sum_range_succ, low, e, show b d = n / B^d by simp [b], Nat.mul_comm (n / B^d)]
    exact Nat.mod_add_div _ _

/-- Displacements allowed in one position of the guarded row. -/
def slot (B d : ℕ) (sel : ℕ → Fin m) (t : Fin m → ℕ) (i : Fin m) : Set ℕ :=
  {z | ∃ (q : ℕ) (a : ℕ → ℕ), q ≤ t i ∧ (∀ j < d, a j < B) ∧
    z = q * B^d + ∑ j ∈ range d, if sel j = i then a j * B^j else 0}

/-- No digit assignment can exceed the reserved space. -/
theorem slot_bound {sel : ℕ → Fin m} {t : Fin m → ℕ} {i : Fin m}
    (mem : n ∈ slot B d sel t i) : n ≤ t i * B^d + (B^d-1) := by
  obtain ⟨q,a,top,bound,rfl⟩ := mem
  have part : (∑ j ∈ range d, if sel j = i then a j * B^j else 0) ≤
      ∑ j ∈ range d, a j * B^j := by
    refine sum_le_sum fun j _ => ?_
    split <;> omega
  have small := digits_lt a bound
  exact Nat.add_le_add (Nat.mul_le_mul_right _ top) (by omega)

private theorem collect (B d : ℕ) (sel : ℕ → Fin m)
    (q : Fin m → ℕ) (a : Fin m → ℕ → ℕ) :
    (∑ i, (q i * B^d + ∑ j ∈ range d, if sel j = i then a i j * B^j else 0)) =
      (∑ i, q i) * B^d + ∑ j ∈ range d, a (sel j) j * B^j := by
  rw [sum_add_distrib, ← sum_mul, sum_comm]
  simp

/-- For any selection, the sumset of independent slot displacements
is exactly the full interval. Its size depends only on the total capacity. -/
theorem displacement_range (pos : 0 < B) (d : ℕ) (sel : ℕ → Fin m) (t : Fin m → ℕ) :
    (∑ i, slot B d sel t i) = Set.Icc 0 (((∑ i, t i) + 1) * B^d - 1) := by
  have hp : 0 < B^d := Nat.pow_pos pos
  ext z
  rw [Set.mem_fintype_sum, Set.mem_Icc, Nat.succ_mul]
  constructor
  · rintro ⟨f,hf,rfl⟩
    unfold slot at hf
    simp only [Set.mem_ofPred_eq] at hf
    choose q a top bound eq using hf
    rw [sum_congr rfl (fun i _ => eq i), collect]
    have cap := Nat.mul_le_mul_right (B^d) (sum_le_sum (s := univ) (fun i _ => top i))
    have rem := digits_lt (fun j => a (sel j) j) (fun j hj => bound (sel j) j hj)
    exact ⟨Nat.zero_le _, by omega⟩
  rintro ⟨_,hz⟩
  obtain ⟨q,top,total⟩ := distribute t ((Nat.div_le_iff_le_mul hp).mpr hz)
  obtain ⟨a,bound,eq⟩ := digits_exist pos (Nat.mod_lt z hp)
  refine ⟨fun i => q i * B^d + ∑ j ∈ range d, if sel j = i then a j * B^j else 0,
    fun i => ⟨q i,a,top i,bound,rfl⟩, ?_⟩
  rw [collect B d sel q (fun _ => a), total, eq, Nat.mul_comm (z / B^d)]
  exact Nat.div_add_mod _ _

end GrekosHeight
