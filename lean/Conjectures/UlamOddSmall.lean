import Conjectures.UlamOddShape
import Conjectures.UlamOddRate

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem small_scale (hn : 0 < n) (hm : 0 < m) (small : 2*m ≤ (n-d).choose (d+1))
    (he : x = max 1 (scale d n m)) :
    (m:ℝ) ≤ n^d*x^(d+1) ∧ x^(d+1) ≤ n := by
  have ux := scale_pow hn d m
  have h : scale d n m ≤ x := he.symm ▸ le_max_right _ _
  refine ⟨ux.symm.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (scale_pos hn hm d).le h _) (by positivity)),?_⟩
  rw [he]
  rcases le_total 1 (scale d n m) with t|t
  · rw [max_eq_right t]
    have v := (Nat.choose_le_pow (n-d) (d+1)).trans (Nat.pow_le_pow_left (Nat.sub_le n d) _)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n:ℝ)^d)
    rw [ux,← pow_succ]
    exact_mod_cast (show m ≤ n^(d+1) by omega)
  rw [max_eq_left t,one_pow]
  exact_mod_cast hn

theorem small_host (hd : 2 ≤ d) (hn : 0 < n) (hm : 0 < m) (small : 2*m ≤ (n-d).choose (d+1))
    (he : x = max 1 (scale d n m)) (big : (2*factor d^2)^3 ≤ (n:ℝ)) :
    ∃ s ≤ n, (s:ℝ) ≤ factor d*x ∧ ∃ A : System (Fin n),
      Uniform (arity d) A ∧ m ≤ A.card ∧ Confined A d s := by
  obtain ⟨w,z⟩ := small_scale hn hm small he
  let s := ⌈(height d:ℝ)*x⌉₊
  have hx : 1 ≤ x := he.symm ▸ le_max_left _ _
  obtain ⟨l,mid,u⟩ := side d hx
  have ps : 0 < s := by change 2*arity d ≤ s at l; unfold arity at l; omega
  obtain ⟨b,p,hb,c,r⟩ := choose_prime ps (room hd big hx z u)
  let : Fact b.Prime := ⟨p⟩
  obtain ⟨A,ta,ca,f⟩ := host (show 0 < d by omega) hb c
  exact ⟨s,(Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans c,u,A,ta,
    (enough r hx w mid l).trans_eq ca.symm,f⟩

end
end Ulam.Odd.Construction
