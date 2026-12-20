import Conjectures.UlamOddShape

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

theorem large_size (hm : 0 < m) (fit : m ≤ n.choose (arity d)) :
    ∃ s ≤ n, m ≤ s.choose (arity d) ∧ (s:ℝ)^(arity d) ≤ (factor d)^(arity d)*m := by
  have hr : 0 < arity d := by unfold arity; omega
  let x := (m:ℝ)^(1/(arity d:ℝ))
  have hx : 1 ≤ x := one_le_rpow (by exact_mod_cast hm) (by positivity)
  have eq : x^(arity d) = (m:ℝ) := by
    unfold x
    rw [← rpow_mul_natCast (Nat.cast_nonneg m),one_div,inv_mul_cancel₀ (by positivity),rpow_one]
  let a := ⌈(height d:ℝ)*x⌉₊
  obtain ⟨l,mid,u⟩ := side d hx
  have ha : m ≤ a.choose (arity d) := by
    have w := height_pow d hx mid hr
    rw [eq] at w
    have v : (a:ℝ)^(arity d) ≤ loss (arity d)*(a.choose (arity d):ℝ) := by
      exact_mod_cast volume_full l
    have g : (0:ℝ) < loss (arity d) := by exact_mod_cast loss_pos _
    have le : (1:ℝ) ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
    suffices (m:ℝ) ≤ a.choose (arity d) by exact_mod_cast this
    apply le_of_mul_le_mul_left _ g
    rw [mul_assoc] at w
    exact (le_mul_of_one_le_left (by positivity) le).trans (w.trans v)
  refine ⟨min n a,min_le_left _ _,?_,?_⟩
  · rcases le_total n a with w|w
    · rwa [min_eq_left w]
    rwa [min_eq_right w]
  have bound := (Nat.cast_le.mpr (min_le_right n a) : (↑(min n a):ℝ) ≤ a).trans u
  rw [← eq,← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) bound _

theorem large_host (hm : 0 < m) (fit : m ≤ n.choose (arity d)) :
    ∃ s ≤ n, (s:ℝ)^(arity d) ≤ (factor d)^(arity d)*m ∧ ∃ A : System (Fin n),
      Uniform (arity d) A ∧ m ≤ A.card ∧ Confined A 0 s := by
  obtain ⟨s,hs,mass,bound⟩ := large_size hm fit
  obtain ⟨P,_,c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := s)
    (by simpa only [card_univ,Fintype.card_fin] using hs)
  exact ⟨s,hs,bound,P.powersetCard (arity d),fun _ g => (mem_powersetCard.mp g).2,
    by rwa [card_powersetCard,c],fun _ _ => ⟨P,c.le,fun _ g _ => (mem_powersetCard.mp g).1⟩⟩

end
end Ulam.Odd.Construction
