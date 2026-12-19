module

public import Conjectures.MajorityTournament.Distribution
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# A rational exponential bound for one row

Use the generating function at two. Keep the improvement from triples
with multiple wins: the factors for two and three wins are at most
(4/3)²(15/16) and (4/3)³(15/16)² respectively. Each win in the own
triple gives at least the same improvement as a double.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open Rotation
open scoped Classical

namespace Tail

theorem score_power {α : Type*} (V : Finset α) (G : α → α → Prop) (c : α → Color) (x : α) :
    rowScore V G c x * 2^(deg V G x / 2) ≤ 4 * 2^(hits V G c x (c x)) := by
  let k := deg V G x / 2
  let t := hits V G c x (c x)
  have bad (h : slack V G c x ≤ -1) : 2 * 2^k ≤ 2^t := by
    rw [Nat.mul_comm,← Nat.pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    unfold slack at h
    unfold k t
    omega
  have near (h : slack V G c x ≤ 1) : 2^k ≤ 2^t * 2 := by
    rw [← Nat.pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    unfold slack at h
    unfold k t
    omega
  change rowScore V G c x * 2^k ≤ 4 * 2^t
  unfold rowScore
  split
  next h => have := bad (by omega); omega
  split
  next h => have := bad (by omega); omega
  split
  next h =>
    have := near (h.elim (fun he => by omega) (fun hf => hf.1.le))
    omega
  simp

variable {m x : ℕ} {G : ℕ → ℕ → Prop}

theorem row_moment (ht : Tournament (range (3*m)) G) (hx : x < 3*m) :
    (∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x) *
      2^(deg (range (3*m)) G x / 2) ≤
      4 * scale m G x * law (freq m G x 1) (freq m G x 2) (freq m G x 3) 2 := by
  rw [Nat.mul_assoc,← gen_normal ht hx 2,sum_mul,mul_sum]
  apply sum_le_sum
  exact fun s _ => score_power _ G (coloring s) x

theorem law_bound {a b f c d : ℕ} (hd : d = a + 2*b + 3*f + c) :
    (law a b f 2 : ℚ) ≤ 3^(a+b) * ((4/3)^d * (15/16)^(b+2*f+c)) := by
  have eq : (3:ℚ)^(a+b) * ((4/3)^d * (15/16)^(b+2*f+c)) =
      (3*(4/3))^a * (3*(4/3)^2*(15/16))^b *
      ((4/3)^3*(15/16)^2)^f * ((4/3)*(15/16))^c := by
    simp only [hd,pow_add,pow_mul,mul_pow]
    ring
  rw [eq]
  unfold law
  push_cast
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  norm_num
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) f)
    (by positivity)

theorem half_degree (d : ℕ) :
    (4:ℚ) * (4/3)^d ≤ 16/3 * (8/9)^(d/2) * 2^(d/2) := by
  calc
    _ ≤ (4:ℚ) * (4/3)^(2*(d/2)+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    _ = _ := by
      rw [pow_succ,pow_mul,mul_assoc (16/3 : ℚ),← mul_pow,
        show ((4:ℚ)/3)^2 = 8/9*2 by norm_num]
      ring

theorem row (ht : Tournament (range (3*m)) G) (hx : x < 3*m) :
    ((∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x : ℕ) : ℚ) / 3^m ≤
      16/3 * (8/9)^(deg (range (3*m)) G x / 2) *
        (15/16)^(freq m G x 2 + 2*freq m G x 3 + (slots G x (x/3)).card) := by
  let a := freq m G x 1
  let b := freq m G x 2
  let f := freq m G x 3
  let d := deg (range (3*m)) G x
  let r := b + 2*f + (slots G x (x/3)).card
  have hp : ((∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x : ℕ) : ℚ) *
      2^(d/2) ≤ 4 * (scale m G x : ℚ) * (law a b f 2 : ℚ) := by
    exact_mod_cast row_moment ht hx
  have hm : (scale m G x : ℚ) * 3^(a+b) = 3^m := by
    exact_mod_cast total_mass G hx
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℚ)^(d/2) by positivity)
  calc
    _ ≤ 4 * (scale m G x : ℚ) * (law a b f 2 : ℚ) := hp
    _ ≤ 4 * (scale m G x : ℚ) * (3^(a+b) * ((4/3)^d * (15/16)^r)) :=
      mul_le_mul_of_nonneg_left (law_bound (degree_freq G hx)) (by positivity)
    _ = 4 * (4/3)^d * (3^m * (15/16)^r) := by rw [← hm]; ring
    _ ≤ 16/3 * (8/9)^(d/2) * 2^(d/2) * (3^m * (15/16)^r) :=
      mul_le_mul_of_nonneg_right (half_degree d) (by positivity)
    _ = 16/3 * (8/9)^(d/2) * (15/16)^r * 3^m * 2^(d/2) := by ring

end Tail

theorem tail_row {m x : ℕ} {G : ℕ → ℕ → Prop}
    (ht : Tournament (range (3*m)) G) (hx : x < 3*m) :
    ((∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x : ℕ) : ℚ) / 3^m ≤
      (6:ℚ) * (8/9)^(deg (range (3*m)) G x / 2) := by
  refine le_trans (Tail.row ht hx) ?_
  refine le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end MajorityTournament
