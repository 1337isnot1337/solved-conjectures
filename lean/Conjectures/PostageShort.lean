import Conjectures.PostageHistogram

namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}


variable {K Q d h C R U M Y Z : ℕ}

theorem point_bound (hm : (Q+1)*m ≤ Q*K) (y : ℕ) :
    bit (y < m) * K^2 + ((Q+1)^2 * (2*K)) * y ≤ (Q+1)^2 * (y^2 + K^2) := by
  by_cases hy : y < m
  · have hk := (Nat.mul_le_mul_left (Q+1) hy.le).trans hm
    have hu : K + (Q+1)*y ≤ (Q+1)*K := by rw [add_mul Q 1 K,one_mul];omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hu
    simp only [bit,hy,ite_true,one_mul]
    calc
      _ ≤ (K+d)^2 + ((Q+1)^2 * (2*K)) * y :=
        Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) _
      _ = (K+d)^2 + 2*((Q+1)*K)*((Q+1)*y) := by ring
      _ = ((Q+1)*y)^2 + ((Q+1)*K)^2 := by rw [hd];ring
      _ = _ := by ring
  simp only [bit,hy,ite_false,zero_mul,zero_add]
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith [sq_nonneg (y-K : ℤ)]

theorem short_count (hm : (Q+1)*m ≤ Q*K) (y : I → ℕ) :
    num (fun i => y i < m)*K^2 + ((Q+1)^2*(2*K))*(∑ i, y i) ≤
      (Q+1)^2*((∑ i, y i^2) + Fintype.card I*K^2) := by
  have hh := sum_le_sum (s:=univ) (fun i _ => point_bound hm (y i))
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,← num_sum] at hh
  exact hh

theorem pick_small [Nonempty I] (f : I → ℕ) (h : ∑ i, f i ≤ Fintype.card I*b) :
    ∃ i, f i ≤ b := by
  have hb : ∑ i, f i ≤ ∑ _ : I, b := by simpa using h
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hb
  exact ⟨i,hi⟩

end
end Postage.Place
