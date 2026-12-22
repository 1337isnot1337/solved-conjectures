import Conjectures.OddEquationExcess
import Conjectures.OddEquationWeighted
import Conjectures.OddEquationLipschitz

namespace OddEquation
open Finset
noncomputable section

variable {r n : ℕ}

theorem repair (hr : 0 < r) (χ : Fin n → Fin r) :
    ∃ ψ : Fin n → Fin r, Balanced ψ ∧ ∀ e : Law,
      e.stat (indicate ψ) ≤ e.stat (indicate χ) + (debt χ:ℝ)*e.loss r := by
  induction χ using WellFounded.induction (measure debt).wf with
  | h χ ih =>
    by_cases h : Balanced χ
    · exact ⟨χ,h,fun e => le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (e.loss_nonneg _))⟩
    obtain ⟨φ,j,ho,hd⟩ := reduce_debt hr χ h
    obtain ⟨ψ,hψ,hh⟩ := ih φ hd
    refine ⟨ψ,hψ,fun e => (hh e).trans ?_⟩
    have hl := (abs_le.mp (e.stat_le (indicate_dist φ) (indicate_dist χ) ho)).2
    have h' : (debt φ:ℝ)+1 ≤ debt χ := by exact_mod_cast hd
    linarith [mul_le_mul_of_nonneg_right h' (e.loss_nonneg r)]

theorem debt_le (hr : 0 < r) {p : Paint r n} (hp : ExpectedBalanced p)
    {χ : Fin n → Fin r} {K : ℝ} (hk : 0 ≤ K)
    (hc : ∀ c, |amount c (indicate χ) - amount c p| ≤ K) :
    (debt χ:ℝ) ≤ r*(K+2) := by
  rw [debt,Nat.cast_sum]
  have h (c : Fin r) : (excess χ c:ℝ) ≤ K+2 := by
    have ha := (abs_le.mp (hc c)).2
    have hb := (abs_le.mp (hp c)).2
    have hd := (abs_le.mp (quota_abs hr n c)).1
    unfold amount at ha
    rw [excess]
    rcases le_total (quota n c) (pop χ c) with h'|h'
    · rw [Nat.cast_sub h',pop_real,amount]
      linarith
    · rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero]
      positivity
  exact (sum_le_sum fun c _ => h c).trans (by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

end
end OddEquation
