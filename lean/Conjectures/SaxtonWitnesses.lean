import Conjectures.SaxtonPairs

namespace Saxton.Sharp
open Finset
noncomputable section

variable {K : Type} [Field K] {k r : ℕ}

def isolatedPair (K : Type) [Field K] (r : ℕ) (i : Fin k) : Cols k r → K
  | .inl _ => 0
  | .inr (.inl j) => if j = i then 0 else 1
  | .inr (.inr _) => 0

def isolatedTotal (K : Type) [Field K] (k : ℕ) (t : Fin (r+1)) : Cols k r → K
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => (t.val : K)

theorem pair_bit (K : Type) [Field K] (i : Fin k) : Bit (isolatedPair K r i) := by
  rintro (j|j|j) <;> simp [isolatedPair]
  exact Classical.em _

theorem total_bit (K : Type) [Field K] (hr : r ≤ 1) (t : Fin (r+1)) :
    Bit (isolatedTotal K k t) := by
  rintro (j|j|j) <;> simp [isolatedTotal]
  rcases (show t.val = 0 ∨ t.val = 1 by omega) with h|h <;> simp [h]

variable [CharZero K]

theorem pair_unique (i : Fin k) (s : Rows k r) (h : value (isolatedPair K r i) s = 0) :
    s = .inl i := by
  rcases s with j|t
  · rw [pair] at h
    by_cases hj : j = i
    · rw [hj]
    · simp [isolatedPair,hj] at h
  rw [total] at h
  have he : ∑ j : Fin k, (if j = i then 0 else (1:K)) = (k:K)-1 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hh := sum_congr (s₂:=univ.erase i) (g:=fun _ => (1:K)) rfl
      (fun j hj => ite_eq_right (mem_erase.mp hj).1 :
        ∀ j ∈ univ.erase i, (if j = i then (0:K) else 1) = 1)
    have h₁ := add_sum_erase univ (fun _ : Fin k => (1:K)) (mem_univ i)
    rw [hh,ite_eq_left rfl,zero_add]
    apply eq_sub_of_add_eq'
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using h₁
  simp only [isolatedPair,zero_add,he,sum_const_zero,add_zero] at h
  have ht : ((t.val+1:ℕ):K) = 0 := by push_cast;linear_combination -h
  exact False.elim (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) ht)

theorem total_unique (hr : r ≤ 1) (t : Fin (r+1)) (s : Rows k r)
    (h : value (isolatedTotal K k t) s = 0) : s = .inr t := by
  rcases s with j|u
  · rw [pair] at h
    simp [isolatedTotal] at h
  rw [total] at h
  have he : (∑ _j : Fin r, (t.val:K)) = t.val := by
    rcases (show r = 0 ∨ r = 1 by omega) with h'|h'
    · simp [h',show t.val = 0 by omega]
    · simp [h']
  simp only [isolatedTotal,zero_add,he] at h
  have he' : (t.val:K) = u.val := by simpa using sub_eq_zero.mp h
  exact congrArg Sum.inr (Fin.ext (Nat.cast_injective (R:=K) he').symm)

end
end Saxton.Sharp
