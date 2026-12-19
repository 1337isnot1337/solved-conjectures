import Conjectures.BinomialSidonGrowth
import Conjectures.BinomialSidonCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Find

/-!
# Interpolation between lengths

Take the last construction whose budget fits in the interval.
The budget at the next index has the same leading term.
-/

namespace BinomialSidon
open Filter Finset

variable {h n K : ℕ}

def cost (h K n : ℕ) := h*n^(h-1) + K*n^(h-2)

private theorem advance (k : ℕ) (hn : 1 ≤ n) :
    (n+1)^k * n ≤ (n+3^k)*n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos : 1 ≤ 3^k := Nat.one_le_pow _ _ (by decide)
    have step : (n+1)*(n+3^k) ≤ (n+3^(k+1))*n := by
      rw [pow_succ]
      have a : n ≤ n*3^k := Nat.le_mul_of_pos_right _ pos
      have b : 3^k ≤ n*3^k := Nat.le_mul_of_pos_left _ hn
      nlinarith
    calc
      _ = (n+1)*((n+1)^k*n) := by rw [pow_succ',mul_assoc]
      _ ≤ (n+1)*((n+3^k)*n^k) := Nat.mul_le_mul_left _ ih
      _ = (n+1)*(n+3^k)*n^k := (mul_assoc _ _ _).symm
      _ ≤ _ := by rw [pow_succ' n]; exact (Nat.mul_le_mul_right _ step).trans_eq (mul_assoc _ _ _)

theorem next_cost (hh : 2 ≤ h) (hn : 1 ≤ n) :
    cost h K (n+1)*n ≤ (h*n + (h*3^(h-1)+K*2^(h-1)))*n^(h-1) := by
  have other : (n+1)^(h-2)*n ≤ 2^(h-1)*n^(h-1) := by
    calc
      _ ≤ (n+1)^(h-2)*(n+1) := Nat.mul_le_mul_left _ (by omega)
      _ = (n+1)^(h-1) := by rw [← pow_succ,show h-2+1=h-1 by omega]
      _ ≤ (2*n)^(h-1) := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
  unfold cost
  rw [add_mul,mul_assoc,mul_assoc K]
  apply (Nat.add_le_add (Nat.mul_le_mul_left h (advance (h-1) hn))
    (Nat.mul_le_mul_left K other)).trans
  exact le_of_eq (by ring)

theorem bracket (hh : 2 ≤ h) (K lo : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ n, lo ≤ n ∧ 2^cost h K n ≤ N ∧ N < 2^cost h K (n+1) := by
  filter_upwards [eventually_ge_atTop (2^cost h K lo)] with N hN
  have ex : ∃ n, lo ≤ n ∧ N < 2^cost h K (n+1) := by
    let n := max lo N
    have a : N ≤ n+1 := by unfold n; omega
    have b : n+1 ≤ (n+1)^(h-1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ h-1 by omega)
    have c : (n+1)^(h-1) ≤ h*(n+1)^(h-1) := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨n,le_max_left _ _,lt_of_le_of_lt (a.trans (b.trans (c.trans
      (Nat.le_add_right _ _)))) Nat.lt_two_pow_self⟩
  obtain ⟨hl,hu⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,hl,?_,hu⟩
  rcases hl.eq_or_lt with he|he
  · rwa [← he]
  · by_contra! bad
    apply Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    exact ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]⟩

private theorem exponent (hh : 2 ≤ h) {r : ℝ} (pos : 0 < r) (hr : r * h < 1) (K : ℕ) :
    ∃ lo : ℕ, 1 ≤ lo ∧ ∀ n : ℕ, lo ≤ n → (cost h K (n+1) : ℝ) * r ≤ ↑(n^(h-1)) := by
  let D := h*3^(h-1)+K*2^(h-1)
  obtain ⟨l,hl⟩ := exists_nat_gt (D * r / (1 - r * h))
  refine ⟨l+1,Nat.succ_pos _,fun n hn => ?_⟩
  have np : 1 ≤ n := by omega
  have big : (D : ℝ) * r < (n : ℝ) * (1-r*h) :=
    (div_lt_iff₀ (by linarith : 0 < 1-r*h)).mp (hl.trans (by exact_mod_cast hn : (l:ℝ) < n))
  have p : 0 < (n:ℝ) := by exact_mod_cast np
  have bound : (cost h K (n+1):ℝ)*n ≤ (h*n+(D:ℝ)) * (n:ℝ)^(h-1) := by
    exact_mod_cast next_cost (K := K) hh np
  have aux : (h*(n : ℝ)+D)*r ≤ n := by linarith
  apply le_of_mul_le_mul_right _ p
  calc
    _ = (cost h K (n+1):ℝ)*n*r := by ring
    _ ≤ (h*(n:ℝ)+D) * (n:ℝ)^(h-1) * r := mul_le_mul_of_nonneg_right bound pos.le
    _ = (h*(n:ℝ)+D)*r * (n:ℝ)^(h-1) := by ring
    _ ≤ (n:ℝ) * (n:ℝ)^(h-1) := mul_le_mul_of_nonneg_right aux (by positivity)
    _ = _ := by push_cast; ring

theorem lower {c : Fin h → ℕ} (hh : 2 ≤ h) (g : Efficient c) (r : ℝ) (hr : r*h < 1) :
    ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Icc 1 N, UniqueOn c A ∧ (N:ℝ)^r ≤ A.card := by
  obtain ⟨K,g⟩ := g
  have hpos : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  let t := max r (1 / (2 * h))
  have tp : 0 < t := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have ht : t * h < 1 := by
    rcases max_choice r (1 / (2 * h)) with e|e
    · exact (show t = r from e).symm ▸ hr
    · rw [show t = _ from e,mul_comm,← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨lo,l1,hlo⟩ := exponent hh tp ht K
  filter_upwards [bracket hh K lo,eventually_ge_atTop 1] with N hN pos
  obtain ⟨n,hn,le,lt⟩ := hN
  obtain ⟨A,b,sz,ok⟩ := from_code (g n (l1.trans hn)) (by omega) le
  refine ⟨A,b,ok,?_⟩
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast pos
  have b' : (N:ℝ) ≤ (2:ℝ)^cost h K (n+1) := by exact_mod_cast lt.le
  calc
    _ ≤ (N:ℝ)^t := Real.rpow_le_rpow_of_exponent_le a (le_max_left _ _)
    _ ≤ ((2:ℝ)^cost h K (n+1))^t := Real.rpow_le_rpow (by positivity) b' tp.le
    _ = (2:ℝ)^((cost h K (n+1):ℝ)*t) := (Real.rpow_natCast_mul (by norm_num) _ _).symm
    _ ≤ (2:ℝ)^(↑(n^(h-1)) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlo n hn)
    _ = _ := by rw [sz,Real.rpow_natCast]; norm_cast

end BinomialSidon
