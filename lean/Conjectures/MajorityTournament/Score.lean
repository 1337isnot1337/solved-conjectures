module

public import Conjectures.MajorityTournament.Distribution
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq

/-!
# Expected row score in integer arithmetic

For a row with a, b, f external triples of sizes 1, 2, 3 and c internal
wins, the integer mass below is an upper bound in units of 1 / 3^(a+b).
-/

@[expose] public section

namespace MajorityTournament.Rotation
open Finset
open scoped Classical
open Moment

def size (a b f c : ℕ) := a+2*b+3*f+c
def radix : ℕ := 2^300
def ordinary (a b f k : ℕ) : ℕ :=
  let z := law a b f radix
  2 * packed z radix k + 3 * packed z radix (k+1) + 3 * packed z radix (k+2)

def correction (a b f c d : ℕ) : ℕ :=
  if d % 2 = 1 then
    let z := rare a b f radix
    2 * (2-c) * (packed z radix (d/2-1) - packed z radix (d/2))
  else 0

def units (a b f c : ℕ) :=
  ordinary a b f (size a b f c / 2) + correction a b f c (size a b f c)

noncomputable section

theorem hits_sum (V : Finset ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) (c : ℕ → Color) :
    ∑ j : Color, hits V G c x j = deg V G x := by
  have e (j : Color) : hits V G c x j =
      ∑ y ∈ wins V G x, if c y = j then (1:ℕ) else 0 := by simp [hits]
  simp_rw [e]
  rw [sum_comm]
  simp [deg]

private theorem missing (V : Finset ℕ) (G : ℕ → ℕ → Prop) (x : ℕ)
    (c : ℕ → Color) (h : flagged V G c x) :
    deg V G x % 2 = 1 ∧ ∃ j : Color, c x ≠ j ∧ hits V G c x j = 0 := by
  obtain ⟨hs,j,ne,hj⟩ := h
  unfold slack at hs
  have hsum := hits_sum V G x c
  rw [Fin.sum_univ_three] at hsum
  generalize hc : c x = i at *
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk] at * <;>
    first | exact absurd rfl ne |
      (constructor
       · omega
       · first | exact ⟨0, by decide, by omega⟩ | exact ⟨1, by decide, by omega⟩ |
                    exact ⟨2, by decide, by omega⟩)

def threeTails (x k : ℕ) :=
  2 * (if k ≤ x then 1 else 0) + 3 * (if k + 1 ≤ x then 1 else 0) +
    3 * (if k + 2 ≤ x then 1 else 0)

def flagCost (x d v : ℕ) :=
  if d % 2 = 1 then 2 * ((if d/2 - 1 ≤ x then v else 0) -
    (if d/2 ≤ x then v else 0)) else 0

variable {G : ℕ → ℕ → Prop} {m x : ℕ}

theorem row_le (G : ℕ → ℕ → Prop) (x : ℕ) (s : Shifts m) :
    rowScore (range (3*m)) G (coloring s) x ≤
      threeTails (X G x s) (deg (range (3*m)) G x / 2) +
      flagCost (X G x s) (deg (range (3*m)) G x) (absent G x s) := by
  have hflag : flagged (range (3*m)) G (coloring s) x →
      deg (range (3*m)) G x % 2 = 1 ∧ 1 ≤ absent G x s ∧
        slack (range (3*m)) G (coloring s) x = 1 := by
    intro hf
    obtain ⟨he,j,hj⟩ := missing _ _ _ _ hf
    refine ⟨he, ?_, hf.1⟩
    unfold absent
    have h : (if coloring s x ≠ j ∧ hits (range (3*m)) G (coloring s) x j = 0
        then 1 else 0) = 1 := ite_eq_left hj
    exact le_trans (le_of_eq h.symm) (single_le_sum (f := fun i => if coloring s x ≠ i ∧
      hits (range (3*m)) G (coloring s) x i = 0 then (1:ℕ) else 0) (fun _ _ => Nat.zero_le _)
      (mem_univ j))
  unfold rowScore threeTails flagCost X
  by_cases hf : flagged (range (3*m)) G (coloring s) x
  · specialize hflag hf
    simp only [slack] at *
    simp only [hf, or_true, ite_true]
    split_ifs <;> omega
  · simp only [hf, or_false, slack]
    split_ifs <;> omega

theorem radix_gt {a b : ℕ} (h : a + b < 186) : 3^(a+b)+1 < radix := by
  have hp := Nat.pow_le_pow_right (show 0 < 3 by decide) (show a+b ≤ 185 by omega)
  exact lt_of_le_of_lt (Nat.add_le_add_right hp 1) (by decide +kernel : 3^185+1 < radix)

theorem normal_tail (ht : Tournament (range (3*m)) G) (hx : x < 3*m)
    (hd : freq m G x 1 + freq m G x 2 < 186) (k : ℕ) :
    (∑ s : Shifts m, if k ≤ X G x s then 1 else 0) =
      scale m G x * packed (law (freq m G x 1) (freq m G x 2) (freq m G x 3) radix) radix k := by
  refine scaled_tail univ (fun _ : Shifts m => 1) (X G x) (poly_law _ _ _)
    (fun z => by simpa using gen_normal ht hx z) ?_ k
  simpa [law, pow_add] using radix_gt hd

theorem rare_tail (ht : Tournament (range (3*m)) G) (hx : x < 3*m)
    (hd : freq m G x 1 + freq m G x 2 < 186) (k : ℕ) :
    (∑ s : Shifts m, if k ≤ X G x s then absent G x s else 0) =
      scale m G x * (2 - (slots G x (x/3)).card) *
        packed (rare (freq m G x 1) (freq m G x 2) (freq m G x 3) radix) radix k := by
  refine scaled_tail univ (absent G x) (X G x) (poly_rare _ _ _) (gen_rare ht hx) ?_ k
  refine lt_of_le_of_lt (Nat.add_le_add_right ?_ 1) (radix_gt hd)
  simp only [rare, one_pow, Nat.mul_one, Nat.reduceAdd]
  refine le_trans (b := 2^freq m G x 1) ?_ ?_
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 0 ≤ 1 by decide) _)) (by simp)
  · exact le_trans (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) _)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem score_mass (ht : Tournament (range (3*m)) G) (hx : x < 3*m)
    (hdeg : deg (range (3*m)) G x < 186) :
    (∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x) ≤
      scale m G x *
        units (freq m G x 1) (freq m G x 2) (freq m G x 3) (slots G x (x/3)).card := by
  let d := deg (range (3*m)) G x
  have he : d = size (freq m G x 1) (freq m G x 2) (freq m G x 3)
      (slots G x (x/3)).card := degree_freq G hx
  have hd : freq m G x 1 + freq m G x 2 < 186 := by
    dsimp [d,size] at he
    omega
  refine le_trans (sum_le_sum (fun s _ => row_le G x s)) ?_
  rw [sum_add_distrib]
  unfold units
  rw [← he, Nat.mul_add]
  apply Nat.add_le_add
  · unfold threeTails ordinary
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    simp_rw [normal_tail ht hx hd]
    dsimp [d]
    exact le_of_eq (by ring)
  · change (∑ s : Shifts m, flagCost (X G x s) d (absent G x s)) ≤ _
    unfold flagCost correction
    by_cases h : d%2 = 1
    · simp only [h, ite_true]
      have hle (s : Shifts m) (_ : s ∈ univ) :
          (if d/2 ≤ X G x s then absent G x s else 0) ≤
          (if d/2 - 1 ≤ X G x s then absent G x s else 0) := by
        split_ifs <;> omega
      rw [← mul_sum, sum_tsub_distrib _ hle, rare_tail ht hx hd, rare_tail ht hx hd,
        ← Nat.mul_sub]
      exact le_of_eq (by ring)
    · simp [h]

theorem scaled_score (ht : Tournament (range (3*m)) G) (hx : x < 3*m)
    (hdeg : deg (range (3*m)) G x < 186) {u : ℕ}
    (hu : 1000000 * units (freq m G x 1) (freq m G x 2) (freq m G x 3)
      (slots G x (x/3)).card ≤ u * 3^(freq m G x 1 + freq m G x 2)) :
    1000000 * (∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x) ≤ u * 3^m := by
  refine (Nat.mul_le_mul_left 1000000 (score_mass ht hx hdeg)).trans ?_
  rw [Nat.mul_left_comm 1000000]
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  rw [Nat.mul_left_comm, total_mass G hx]

end
end MajorityTournament.Rotation
