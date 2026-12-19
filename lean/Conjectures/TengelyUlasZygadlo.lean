import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tengely–Ulas–Zygadło, Conjecture 3.3

We use the one-omission identity of the written solution. For unbounded
multiplicity alone one can dispense with quantitative prime estimates.
From a simultaneous solution k, take the new omission parameter
j = 2^(k+2) - 2. The congruence for j already holds at k. Increasing k
by a common period then makes the omission valid while preserving all the
old congruences. This works within any prescribed arithmetic progression.
-/

namespace TengelyUlasZygadlo

open Finset

def weight (n : ℕ) : ℚ := (n : ℚ) / 2^n

/-- A finite set records the strictly increasing list of positive indices
without counting any reordering of a solution. -/
def Solution (k n : ℕ) : Prop :=
  0 < n ∧ ∃ A : Finset ℕ, A.card = k ∧ (∀ i ∈ A, 0 < i) ∧
    (∑ i ∈ A, weight i) = weight n

private def Good (k j : ℕ) : Prop :=
  0 < j ∧ 2*j+6 ≤ k ∧ 2^(k+2) ≡ j+2 [MOD 2^j+1]

private theorem period (j : ℕ) : 2^(2*j) ≡ 1 [MOD 2^j+1] := by
  rw [mul_comm 2 j, pow_mul, Nat.modEq_iff_dvd]
  push_cast
  exact ⟨1 - (2:ℤ)^j, by ring⟩

private theorem extend {k j d : ℕ} (h : 2^(k+2) ≡ j+2 [MOD 2^j+1])
    (hd : 2*j ∣ d) : 2^(k+d+2) ≡ j+2 [MOD 2^j+1] := by
  obtain ⟨t,rfl⟩ := hd
  rw [show k+2*j*t+2 = (k+2)+2*j*t by omega, pow_add, pow_mul 2 (2*j) t]
  simpa only [one_pow, mul_one] using h.mul ((period j).pow t)

private theorem many_good (L b K : ℕ) (hL : 0 < L) (r : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ 2 ≤ k ∧ k ≡ b [MOD L] ∧
      ∃ S : Finset ℕ, S.card = r ∧ ∀ j ∈ S, Good k j := by
  induction r with
  | zero =>
    have h := Nat.le_mul_of_pos_left (K+2) hL
    exact ⟨b+L*(K+2), by omega, by omega, Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _),
      ∅, rfl, by simp⟩
  | succ r ih =>
    obtain ⟨k,hk,h2,hb,S,hs,good⟩ := ih
    let j := 2^(k+2)-2
    have hj : k < j := by
      have := Nat.lt_two_pow_self (n := k+2)
      dsimp [j]
      omega
    have hnew : j ∉ S := fun hjS => by have := (good j hjS).2.1; omega
    let d := L * (2*j).factorial * (2*j+6)
    have hd : 2*j+6 ≤ d := Nat.le_mul_of_pos_left _ (Nat.mul_pos hL (Nat.factorial_pos _))
    have hper (i : ℕ) (hi : 0 < i) (hij : i ≤ j) : 2*i ∣ d :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (Nat.dvd_factorial (by omega) (by omega)) L) _
    have hstep : k+d ≡ k [MOD L] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    refine ⟨k+d, by omega, by omega, hstep.trans hb, insert j S,
        by rw [card_insert_of_notMem hnew,hs], ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · refine ⟨by omega, by omega, extend ?_ (hper _ (by omega) le_rfl)⟩
      have eq : 2^(k+2) = j+2 := by unfold j at *; omega
      rw [eq]
    · obtain ⟨hi1,hi2,hi3⟩ := good i hi
      exact ⟨hi1, by omega, extend hi3 (hper i hi1 (by omega))⟩

private theorem pow_lower (t : ℕ) (ht : 6 ≤ t) : 6*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

/-- The quotient yields a positive starting index and the exact omitted weight. -/
private theorem start {k j : ℕ} (h : Good k j) :
    ∃ n : ℕ, 0 < n ∧ (n+1+(k-j))*2^j + (n+(k+1)+2) = 2^(k+2) := by
  obtain ⟨hj,hk,he⟩ := h
  have hp : 0 < (2:ℕ)^j := by positivity
  have ht := pow_lower (k+2-j) (by omega)
  have hl : (2^j+1)*(k+2)+(j+2) ≤ 2^(k+2) := by
    calc
      _ ≤ 2^j * (6*(k+2-j)) := by
        have h₁ := Nat.mul_le_mul_left (2^j) (show (k+2)+(k+2)+(j+2) ≤ 6*(k+2-j) by omega)
        have h₂ := Nat.le_mul_of_pos_left (k+2+(j+2)) hp
        nlinarith
      _ ≤ 2^j * 2^(k+2-j) := Nat.mul_le_mul_left _ ht
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  obtain ⟨q,hq⟩ := he.symm.dvd'
  have hq' : k+2 ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^j+1 by omega)
    omega
  refine ⟨q+j-(k+1), by omega, ?_⟩
  rw [show q+j-(k+1)+1+(k-j) = q by omega,
      show q+j-(k+1)+(k+1) = q+j by omega]
  rw [add_mul, one_mul, mul_comm] at hq
  omega

private theorem telescope (n m : ℕ) :
    (∑ i ∈ range m, weight (n+1+i)) + ((n:ℚ)+m+2)/2^(n+m) = ((n:ℚ)+2)/2^n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, add_assoc, ← ih]
    congr 1
    unfold weight
    rw [show n+1+m=n+m+1 by omega, show n+m.succ=n+m+1 by omega, pow_succ]
    push_cast
    ring

private theorem one_omission {n k j : ℕ} (hn : 0 < n) (hj : 0 < j) (hk : j ≤ k)
    (he : (n+1+(k-j))*2^j + (n+(k+1)+2) = 2^(k+2)) : Solution k n := by
  let S := (range (k+1)).erase (k-j)
  have hm : k-j ∈ range (k+1) := mem_range.mpr (by omega)
  refine ⟨hn,S.image (fun i => n+1+i), ?_, ?_, ?_⟩
  · rw [card_image_of_injOn (by intro i _ j _ h; dsimp at h; omega)]
    simp only [S,card_erase_of_mem hm,card_range,Nat.add_sub_cancel]
  · intro i hi
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    omega
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega)]
  have h := telescope n (k+1)
  rw [← sum_erase_add _ _ hm] at h
  have id : weight (n+1+(k-j)) + ((n:ℚ)+(↑(k+1 : ℕ))+2)/2^(n+(k+1)) =
      2 / (2:ℚ)^n := by
    have eq : ((↑(n+1+(k-j) : ℕ):ℚ)*2^j + ((n:ℚ)+↑(k+1 : ℕ)+2)) = 2^(k+2) := by
      exact_mod_cast he
    have exp : (2:ℚ)^(n+(k+1)) = 2^(n+1+(k-j))*2^j := by
      rw [← pow_add,show n+1+(k-j)+j=n+(k+1) by omega]
    unfold weight
    apply mul_right_cancel₀ (show (2:ℚ)^(n+(k+1)) ≠ 0 by positivity)
    rw [add_mul,div_mul_cancel₀ _ (by positivity), exp, ← mul_assoc,
        div_mul_cancel₀ _ (by positivity), ← exp, eq, pow_add 2 n, ← mul_assoc,
        div_mul_cancel₀ _ (by positivity), pow_succ 2 (k+1), mul_comm]
  rw [add_assoc, id] at h
  unfold weight at *
  dsimp [S]
  rw [add_div] at h
  exact add_right_cancel h

private theorem increasing {n k i j : ℕ} (hn : 0 < n) (hij : i < j) (hj : j ≤ k) :
    (n+1+(k-i))*2^i < (n+1+(k-j))*2^j := by
  have step (a : ℕ) (ha : a < k) :
      (n+1+(k-a))*2^a < (n+1+(k-(a+1)))*2^(a+1) := by
    rw [pow_succ, mul_comm (2^a) 2, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  induction j, hij using Nat.le_induction with
  | base => exact step i (by omega)
  | succ t _ ih => exact lt_trans (ih (by omega)) (step t (by omega))

/-- Arbitrarily large term counts in each progression have arbitrarily many
distinct positive starting integers n, each with a k-term representation. -/
theorem progression (L b : ℕ) (hL : 0 < L) (K r : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ 2 ≤ k ∧ k ≡ b [MOD L] ∧
      ∃ A : Finset ℕ, A.card = r ∧ ∀ n ∈ A, Solution k n := by
  obtain ⟨k,hk,h2,hb,S,hs,good⟩ := many_good L b K hL r
  let f := fun j => if h : j ∈ S then (start (good j h)).choose else 0
  have hf (j) (hj : j ∈ S) :
      0 < f j ∧ (f j+1+(k-j))*2^j + (f j+(k+1)+2) = 2^(k+2) := by
    dsimp only [f]
    rw [dite_eq_left hj]
    exact (start (good j hj)).choose_spec
  refine ⟨k,hk,h2,hb,S.image f,?_,?_⟩
  · rw [card_image_of_injOn,hs]
    intro i hi j hj e
    obtain ⟨hn,ei⟩ := hf i hi
    have ej := (hf j hj).2
    rw [← e] at ej
    have hki := (good i hi).2.1
    have hkj := (good j hj).2.1
    rcases lt_trichotomy i j with h|h|h
    · have := increasing hn h (show j ≤ k by omega)
      omega
    · exact h
    · have := increasing hn h (show i ≤ k by omega)
      omega
  · intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have h := good j hj
    exact one_omission (hf j hj).1 h.1 (by have := h.2.1; omega) (hf j hj).2

/-- Conjecture 3.3, in the unbounded-tail formulation of infinite limsup. -/
theorem conjecture_3_3 (K r : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ 2 ≤ k ∧ ∃ A : Finset ℕ, A.card = r ∧ ∀ n ∈ A, Solution k n := by
  obtain ⟨k,hk,h2,_,h⟩ := progression 1 0 (by decide) K r
  exact ⟨k,hk,h2,h⟩

end TengelyUlasZygadlo
