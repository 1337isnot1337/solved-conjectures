import WildSupportMoments

/-!
# A second bound for the squared degrees

Specialise the incidence estimate in avoidance.md to the whole ground
set. Here the exact pair moment is available from WildSupportMoments.
The proof sums squares after clearing denominators.
-/

namespace WildFour.Factorization.Rooted.Design
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V)

private theorem paired (w : Finset V → ℕ) :
    (∑ P ∈ (pool z).powersetCard 2, (∑ x ∈ P, degree F z x) * w P) =
      ∑ x ∈ pool z, degree F z x *
        ∑ P ∈ ((pool z).powersetCard 2).filter ({x} ⊆ ·), w P := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero, singleton_subset_iff]
  rw [sum_comm (s := pool z)]
  refine sum_congr rfl fun P hp => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hp).1, sum_mul]

private theorem sums (nv : Fintype.card V = 34) {x : V} (hx : x ∈ pool z) :
    (∑ P ∈ ((pool z).powersetCard 2).filter ({x} ⊆ ·), ∑ y ∈ P, degree F z y) =
      31 * degree F z x + 3 * (blocks F z).card := by
  have pairs : ((pool z).powersetCard 2).filter ({x} ⊆ ·) =
      ((pool z).erase x).image (fun y => ({y,x} : Finset V)) := by
    rw [filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx) (by simp),
      card_singleton, show 2 - 1 = 1 by decide, powersetCard_one, sdiff_singleton_eq_erase]
    ext P
    simp [pair_comm x]
  rw [pairs, sum_image]
  · have eval (y) (hy : y ∈ (pool z).erase x) :
        (∑ a ∈ ({y,x} : Finset V), degree F z a) = degree F z y + degree F z x := by
      rw [sum_pair (mem_erase.mp hy).1]
    rw [sum_congr rfl eval, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
      card_erase_of_mem hx, size z nv]
    have h := sum_erase_add (pool z) (degree F z) hx
    rw [degrees F z] at h
    omega
  · intro a ha b _ eq
    change ({a,x} : Finset V) = {b,x} at eq
    exact (mem_insert.mp (eq ▸ mem_insert_self a _ : a ∈ ({b,x} : Finset V))).resolve_right
      (fun h => (mem_erase.mp ha).1 (mem_singleton.mp h))

private theorem sum_sq {ι : Type*} (I : Finset ι) (t d : ι → ℕ) (m A : ℕ)
    (size : I.card = 528) (total : ∑ i ∈ I, t i = 3 * m)
    (points : ∑ i ∈ I, d i = 96 * m)
    (mixed : ∑ i ∈ I, d i * t i = 2 * A)
    (sq : ∑ i ∈ I, d i ^ 2 = 31 * A + 9 * m ^ 2) :
    64 * A ≤ 496 * (∑ i ∈ I, t i ^ 2) + 9 * m ^ 2 := by
  -- Expand (496 t + 3 m - 32 d)² ≥ 0, where d sums the two endpoint degrees.
  have le (i) :
      31744 * (d i * t i) + (192 * m) * d i ≤
        246016 * t i ^ 2 + (2976 * m) * t i + 9 * m ^ 2 + 1024 * d i ^ 2 := by
    nlinarith only [two_mul_le_add_sq (496 * t i + 3 * m) (32 * d i)]
  have h := sum_le_sum (s := I) fun i _ => le i
  simp only [sum_add_distrib, ← mul_sum, mixed, points, total, sq,
    sum_const, Nat.nsmul_eq_mul, size] at h
  nlinarith only [h]

variable [DecidableEq C]

/-- In the frame notation this is 192 p ≤ 31 (s + 2 h₁) + 99 s². -/
theorem incidence_bound (nv : Fintype.card V = 34) :
    64 * (∑ x ∈ pool z, degree F z x ^ 2) ≤
      496 * (3 * (blocks F z).card + 6 * hist F z 1) + 9 * (blocks F z).card ^ 2 := by
  rw [← pair_second F z]
  apply sum_sq _ _ (fun P => ∑ x ∈ P, degree F z x)
  · rw [card_powersetCard, size z nv]
    decide
  · simpa using incidences F z 2 (fun _ => 1)
  · have h := paired F z (fun _ => 1)
    simp only [mul_one, sum_const, Nat.nsmul_eq_mul] at h
    rw [h, sum_congr rfl (g := fun x => degree F z x * 32) ?_, ← sum_mul, degrees F z]
    · ring
    intro x hx
    rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx) (by simp),
      card_singleton, size z nv]
    rfl
  · rw [paired F z, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have h := point_sum F z (x := x) (fun _ => 1)
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at h
    rw [h]
    unfold degree
    ring
  · simp only [pow_two]
    rw [paired F z]
    have h := sum_congr (s₁ := pool z) rfl fun x hx =>
      congrArg (degree F z x * ·) (sums F z nv hx)
    rw [h]
    simp only [mul_add, mul_left_comm (degree F z _) 31, sum_add_distrib, ← sum_mul,
      ← mul_sum, degrees F z]
    ring

end WildFour.Factorization.Rooted.Design
