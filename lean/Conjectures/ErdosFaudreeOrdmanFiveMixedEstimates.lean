import Conjectures.ErdosFaudreeOrdmanFiveMixedSound
import Conjectures.ErdosFaudreeOrdmanFiveMixedCertificates

/-!
# The two mixed estimates for five covering cliques

Combine closed-rectangle coverage with the leaf inequalities.
The high score and the center penalty are arbitrary real numbers.
-/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
open Grid

theorem estimates : Estimates := by
  intro k q h cases hq hq' hh hm hh'
  have cert : Certified k topQ Q baseH (2*Q) := by
    rcases cases with rfl|rfl
    · exact cross_checked
    exact triple_checked
  obtain ⟨t,ok⟩ := cert
  have qa : (topQ:ℝ) ≤ q*Q :=
    (div_le_iff₀ q_pos).mp (val_topQ.trans_le hq)
  have qb : q*Q ≤ (Q:ℝ) := mul_le_of_le_one_left q_pos.le hq'
  have hc : (baseH:ℝ) ≤ h*Q :=
    (div_le_iff₀ q_pos).mp (val_baseH.trans_le hh)
  have hd : h*Q ≤ ((2*Q:ℕ):ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hh' q_pos.le
  obtain ⟨z,a,b,c,d,pass,ha,hb,low,_,x₀,x₁,y₀,y₁⟩ := t.cover ok qa qb hc hd
  exact sound pass ha hb low ((div_le_iff₀ q_pos).mpr x₀) ((le_div_iff₀ q_pos).mpr x₁)
    ((div_le_iff₀ q_pos).mpr y₀) ((le_div_iff₀ q_pos).mpr y₁) hm


end ErdosFaudreeOrdmanRectangle.Five.Mixed
