import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Incidences at score 46

The graph and colouring interpretations appear in structure-count.md.
All hypotheses on the finite families and numerical prices are explicit.
-/

namespace WildStructureCount

open Finset

variable {X I : Type*}

/-- Two positive multiplicities give a path in a link. -/
def pair (x y : ℕ) : ℕ := if 0 < x ∧ 0 < y then 1 else 0

/-- Charge two units per path and three per repeat after the first.
The total is bounded by three times the surplus of marks. -/
def charge (a b c : ℕ) : ℕ :=
  2 * (pair a b + pair a c + pair b c) + 3 * ((a - 1) + (b - 1) + (c - 1))

theorem perPoint (a b c cost : ℕ) (enough : a + b + c ≤ cost) :
    charge a b c + 3 ≤ 3 * cost + (if cost = 0 then 3 else 0) := by
  unfold charge pair
  split_ifs <;> omega

/-- On a rainbow four-set the exterior points get twelve marks in total.
One third of the total charge is a lower bound for the number of extensions. -/
theorem perFour (U : Finset X) (a b c cost : X → ℕ)
    (enough : ∀ x ∈ U, a x + b x + c x ≤ cost x)
    (total : ∑ x ∈ U, cost x = U.card) :
    ∑ x ∈ U, charge (a x) (b x) (c x) ≤ 3 * (U.filter (fun x => cost x = 0)).card := by
  have h := sum_le_sum fun x hx => perPoint _ _ _ _ (enough x hx)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, total, ← sum_filter] at h
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at h
  omega

/-- The two link estimates and the summed charge bound imply at least
38 rainbow five-sets through the root. -/
theorem rainbowCount (V : Finset X) (r : ℕ) (incidence weight : X → ℕ)
    (size : V.card = 15) (total : ∑ x ∈ V, incidence x = 4 * r)
    (budget : ∑ x ∈ V, weight x ≤ 12 * r)
    (types : ∀ x ∈ V, (8 ≤ incidence x ∧ 36 ≤ weight x) ∨
        (12 ≤ incidence x ∧ 24 ≤ weight x)) :
    38 ≤ r := by
  have h := sum_le_sum (s := V) (f := fun _ => 60)
    (g := fun x => 3 * incidence x + weight x) (fun x hx => by have := types x hx; omega)
  rw [sum_const, size, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, ← mul_sum, total] at h
  omega

/-- Each vertex of P lies in exactly one member of an indexed family. -/
theorem oneCover [DecidableEq X] (P : Finset X) (F : Finset I) (A : I → Finset X)
    (one : ∀ v ∈ P, (F.filter (fun i => v ∈ A i)).card = 1) :
    (∑ i ∈ F, (P ∩ A i).card) = P.card := by
  have eq (i : I) : (P ∩ A i).card = ∑ v ∈ P, if v ∈ A i then 1 else 0 := by
    rw [← sum_filter]
    have sub : P.filter (fun v => v ∈ A i) = P ∩ A i := by ext; simp
    simp [sub]
  simp_rw [eq]
  rw [sum_comm]
  have h (v : X) (hv : v ∈ P) : (∑ i ∈ F, if v ∈ A i then 1 else 0) = 1 := by
    rw [← sum_filter]
    simp [one v hv]
  rw [sum_congr rfl h]
  simp

/-- H and M index the omitted triples and pairs, respectively. In an
exceptional deletion, both are unique and the pair lies in the triple.
Five exceptional deletions would force a triple partitioned into pairs. -/
theorem atMostFour [DecidableEq X] (V E : Finset X) (H M : Finset I) (T P : I → Finset X)
    (size : V.card = 6) (inside : E ⊆ V)
    (triple : ∀ i ∈ H, T i ⊆ V ∧ (T i).card = 3)
    (two : ∀ j ∈ M, (P j).card = 2)
    (root : ∀ v ∈ E, (H.filter (fun i => v ∈ T i)).card = 1)
    (ord : ∀ v ∈ E, (M.filter (fun j => v ∈ P j)).card = 1)
    (nest : ∀ v ∈ E, ∀ i ∈ H, v ∈ T i → ∀ j ∈ M, v ∈ P j → P j ⊆ T i) :
    E.card ≤ 4 := by
  by_contra! h
  obtain ⟨S, sub, n⟩ := exists_subset_card_eq (show 5 ≤ E.card by omega)
  have full : ∃ i ∈ H, T i ⊆ S := by
    by_contra! fail
    have hits (i : I) (hi : i ∈ H) : (S ∩ T i).card = 2 := by
      have le := card_le_card (union_subset (sub.trans inside) (triple i hi).1)
      have eq := card_union_add_card_inter S (T i)
      have lt : (S ∩ T i).card < (T i).card := by
        apply card_lt_card
        exact ⟨inter_subset_right, fun z => fail i hi (z.trans inter_subset_left)⟩
      have := (triple i hi).2
      omega
    have sum := oneCover S H T fun v hv => root v (sub hv)
    rw [sum_congr rfl hits, sum_const, nsmul_eq_mul, Nat.cast_id] at sum
    omega
  obtain ⟨i, hi, covered⟩ := full
  have good : T i ⊆ E := covered.trans sub
  have hits (j : I) (hj : j ∈ M) :
      (T i ∩ P j).card = if P j ⊆ T i then 2 else 0 := by
    split
    · next ss => rw [inter_eq_right.mpr ss, two j hj]
    · next ns =>
      by_contra ne
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      obtain ⟨lt, lp⟩ := mem_inter.mp hx
      exact ns (nest x (good lt) i hi lt j hj lp)
  have sum := oneCover (T i) M P fun v hv => ord v (good hv)
  rw [sum_congr rfl hits, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, (triple i hi).2] at sum
  omega

/-- The eleven possible extensions of a rainbow five-set have
thirty old-colour repetitions between them. -/
theorem extensionMass (U : Finset X) (d : X → ℕ)
    (n : U.card = 11) (count : ∑ x ∈ U, d x = 30) :
    3 ≤ ∑ x ∈ U, (3 - d x) := by
  have h := sum_le_sum (s := U) (f := fun _ => 3)
    (g := fun x => d x + (3 - d x)) (fun x _ => by omega)
  rw [sum_const, n, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, count] at h
  omega

/-- All productive cores charge two units per qualifying extension,
except the nested mixed row which charges three. -/
theorem cap (D : Finset X) (fee : X → ℕ)
    (size : D.card ≤ 6) (limit : ∀ x ∈ D, fee x ≤ 3)
    (few : (D.filter (fun x => fee x = 3)).card ≤ 4)
    (full : D.card = 6 → ∀ x ∈ D, fee x ≤ 2) :
    ∑ x ∈ D, fee x ≤ 14 := by
  by_cases exactSize : D.card = 6
  · have h := sum_le_sum (full exactSize)
    rw [sum_const, exactSize, nsmul_eq_mul, Nat.cast_id] at h
    omega
  have h := sum_le_sum (s := D) (f := fee)
    (g := fun x => 2 + (if fee x = 3 then 1 else 0)) (fun x hx => by
      have := limit x hx
      split <;> omega)
  rw [sum_add_distrib, sum_const, ← sum_filter, sum_const] at h
  simp only [nsmul_eq_mul, Nat.cast_id] at h
  omega

/-- Two double counts. Each row of the first matrix carries the surplus
from a rainbow five-set to its productive cores. Each core passes on at
least that amount to the qualifying seven-sets in the second matrix. -/
theorem nineStarts {C Y : Type*} (R : Finset X) (cores : Finset C) (U : Finset Y)
    (input : X → C → ℕ) (output : C → Y → ℕ)
    (many : 38 ≤ R.card) (stars : ∀ x ∈ R, 3 ≤ ∑ c ∈ cores, input x c)
    (prices : ∀ c ∈ cores, ∑ x ∈ R, input x c ≤ ∑ u ∈ U, output c u)
    (bound : ∀ u ∈ U, ∑ c ∈ cores, output c u ≤ 14) :
    9 ≤ U.card := by
  have a := sum_le_sum stars
  have b := sum_le_sum prices
  have d := sum_le_sum bound
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_comm] at a
  rw [sum_comm (s := cores) (t := U)] at b
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at d
  omega

end WildStructureCount
