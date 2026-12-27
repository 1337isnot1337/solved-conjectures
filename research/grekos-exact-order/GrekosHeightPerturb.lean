import GrekosHeightAnchor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Perturbations of displaced rows

Number the first p positions in all rows injectively. A zero sum
of at most 2(p+1) perturbations then forces equal multiplicities
within each row.
-/

namespace GrekosHeight
open Finset

private theorem distinct_powers {ι : Type*} [Fintype ι] {b : ℤ}
    (pos : 0 < b) (E : ι → ℕ) (inj : Function.Injective E) (a : ι → ℤ)
    (small : ∀ i, |a i| < b) (vanish : ∑ i, a i * b^(E i) = 0) : ∀ i, a i = 0 := by
  classical
  intro i
  by_contra nz
  obtain ⟨k,hk,least⟩ := (univ.filter fun j => a j ≠ 0).exists_min_image E
    ⟨i,mem_filter.mpr ⟨mem_univ i,nz⟩⟩
  have rest : b^(E k+1) ∣ ∑ j ∈ univ.erase k, a j * b^(E j) := by
    refine dvd_sum fun j hj => ?_
    by_cases eq : a j = 0
    · rw [eq,zero_mul]
      exact dvd_zero _
    have lt := least j (mem_filter.mpr ⟨mem_univ j,eq⟩)
    have ne := inj.ne (mem_erase.mp hj).1
    exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _
  rw [← sum_erase_add _ _ (mem_univ k)] at vanish
  have div : b ∣ a k := by
    apply (mul_dvd_mul_iff_right (pow_ne_zero (E k) pos.ne')).mp
    rw [← pow_succ']
    rw [show a k * b^(E k) = -(∑ j ∈ univ.erase k, a j * b^(E j)) by omega]
    exact dvd_neg.mpr rest
  exact (mem_filter.mp hk).2 (Int.eq_zero_of_abs_lt_dvd div (small k))

variable {ρ : Type*} {p : ℕ}

/-- The last position cancels the sum of all the other positions in the row. -/
def perturb (E : ρ × Fin p → ℕ) (r : ρ) : Fin (p+1) → ℤ :=
  let a := fun i => (4*((p : ℤ)+1)+1)^(E (r,i))
  Fin.snoc (α := fun _ => ℤ) a (-(∑ i, a i))

/-- Scaling the integer perturbations leaves each row total unchanged. -/
theorem perturb_sum (E : ρ × Fin p → ℕ) (r : ρ) (R : ℤ) :
    ∑ i, R * perturb E r i = 0 := by
  rw [← mul_sum, Fin.sum_univ_castSucc]
  simp [perturb]

variable [Fintype ρ]

/-- A cancellation with repetitions forces all positions of every row
to have exactly the same multiplicity as its last position. -/
theorem perturb_rigid (E : ρ × Fin p → ℕ) (inj : Function.Injective E)
    (f : ρ → Fin (p+1) → ℕ) (size : ∑ r, ∑ i, f r i ≤ 2*(p+1))
    (cancel : ∑ r, ∑ i, (f r i : ℤ) * perturb E r i = 0) :
    ∀ r i, f r i = f r (Fin.last p) := by
  let b := 4*((p : ℤ)+1)+1
  let a := fun x : ρ × Fin p => (f x.1 x.2.castSucc : ℤ) - f x.1 (Fin.last p)
  have small (r) (i) : f r i ≤ 2*(p+1) := calc
    f r i ≤ ∑ j, f r j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ ≤ ∑ t, ∑ j, f t j :=
      single_le_sum (f := fun t => ∑ j, f t j) (fun _ _ => Nat.zero_le _) (mem_univ r)
    _ ≤ _ := size
  have cap (x : ρ × Fin p) : |a x| < b := by
    have lo := small x.1 x.2.castSucc
    have hi := small x.1 (Fin.last p)
    dsimp [a,b]
    rw [abs_lt]
    omega
  have vanish : ∑ x, a x * b^(E x) = 0 := by
    rw [Fintype.sum_prod_type, ← cancel]
    refine sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_castSucc (fun i => (f r i : ℤ) * perturb E r i)]
    simp only [a, b, perturb, Fin.snoc_castSucc, Fin.snoc_last, sub_mul,
      sum_sub_distrib, mul_neg, mul_sum]
    rw [sub_eq_add_neg]
  have zero := distinct_powers (b := b) (by unfold b; omega) E inj a cap vanish
  intro r i
  induction i using Fin.lastCases with
  | last => rfl
  | cast i =>
    have h := zero (r,i)
    dsimp [a] at h
    omega

end GrekosHeight
