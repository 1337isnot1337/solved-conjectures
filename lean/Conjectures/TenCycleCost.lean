import Conjectures.TenCycleSubfamily

/-! With threshold D/r⁵ the non-heavy term in the deterministic
bound is 2D. The sampling estimate on two-step routes is stronger
than the required inequality. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

variable {r D C c : ℕ}

theorem costs (hr : 2 ≤ r) (hd : r^60 ≤ D) (C c : ℕ) :
    1 < (D:ℝ)/r^5 ∧ (r:ℝ) * (D/r^12 : ℝ) ≤ D/r^5 ∧
    (c:ℝ) * (C * ((2*D : ℕ):ℝ) + 2*r*(((r^3:ℕ):ℝ)*r*(D/r^5 : ℝ))) =
      c*((2*(C:ℝ)+2)*D) := by
  have a : 1 < (r:ℝ) := by exact_mod_cast (show 1 < r from hr)
  have b : (0:ℝ) < r := by positivity
  refine ⟨(one_lt_div (by positivity)).mpr ?_,?_,?_⟩
  · exact (pow_lt_pow_right₀ a (by decide : 5 < 60)).trans_le (by exact_mod_cast hd)
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [show (r:ℝ)*D*r^5 = D*r^6 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.le (by decide : 6 ≤ 12))
      (Nat.cast_nonneg D)
  push_cast
  field_simp

theorem control {P Λ : Type} [Fintype P] [Fintype Λ] [DecidableEq P]
    {pts : Λ → Finset P} (s : Sparse pts r D C) (hr : 2 ≤ r) (hc : 0 < c)
    (hd : r^60 ≤ D) (hC : 0 < C) {H : SimpleGraph (Λ ⊕ (P × Fin c))}
    (h : H ≤ incGraph pts c) (ok : (Diam5 H ∧ TwoConn H) ∨ TenCycleProperty H) :
    (H.edgeSet.ncard : ℝ) ≤ c*((2*(C:ℝ)+2)*D) := by
  have d : 0 < D := (by positivity : 0 < r^60).trans_le hd
  have h1 : 1 ≤ c * (C * (2*D)) := Nat.succ_le_of_lt (by positivity)
  obtain ⟨ht,hb,e⟩ := costs hr hd C c
  rw [← e]
  rcases ok with ⟨diam,conn⟩|ten
  · exact negative_core s.toLineHyp (by omega) hC ht s.degree s.routes hb s.pair s.pack
      h1 h diam conn
  exact negative_core_tenCycle s.toLineHyp (by omega) hC ht s.degree s.routes hb s.pair s.pack
    h1 h ten

end
end DukeErdosRodlTenCycles.Sample
