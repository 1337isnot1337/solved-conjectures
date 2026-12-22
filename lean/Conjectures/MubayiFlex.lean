import Conjectures.MubayiReservoir
import Mathlib.Analysis.SpecificLimits.Basic

/-! Doubling until the available gain covers a switch, then building
finite chains with arbitrarily small upward steps. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

open Filter

theorem doubling (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Pool I ((1/12)^3*(2*P)^n) (Q^n)) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,mul_one]
    exact ⟨Unit,inferInstance,⟨initial⟩⟩
  | succ n ih =>
    obtain ⟨I,i,⟨s⟩⟩ := ih
    rw [pow_succ (2*P) n,pow_succ Q n,← mul_assoc]
    exact ⟨I × Bool,inferInstance,⟨s.double⟩⟩

theorem rich_pool :
    ∃ (I : Type) (_ : Fintype I) (a b : ℝ), Rich a b ∧ Nonempty (Pool I a b) := by
  let K := (1/12)^3*(7*P^3)*width / (Q^3*g)
  have hk : 0 < K := by unfold K width P Q g; positivity
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [P,Q] : 0 ≤ Q/(2*P)) (by norm_num [P,Q])).eventually
      (gt_mem_nhds hk) |>.exists
  obtain ⟨I,i,h⟩ := doubling n
  refine ⟨I,i,_,_,⟨by unfold P; positivity,by unfold Q; positivity,?_⟩,h⟩
  change (Q/(2*P))^n < K at hn
  rw [div_pow] at hn
  have pp : 0 < P := by norm_num [P]
  have qq : 0 < Q := by norm_num [Q]
  unfold K at hn
  have g0 : 0 < g := by norm_num [g]
  have u := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hn
  exact u.le.trans_eq (by ring)

theorem flexibility : ∃ δ : ℝ, 0 < δ ∧ Flexible δ := by
  obtain ⟨I,i,a,b,h,⟨s⟩⟩ := rich_pool
  refine ⟨a*width,mul_pos h.1 width_pos,?_⟩
  intro ε he
  have m := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [Q] : 0 ≤ Q^3) (by norm_num [Q])).const_mul b).mul_const g
  rw [mul_zero,zero_mul] at m
  obtain ⟨n,hn⟩ := (m.eventually (gt_mem_nhds he)).exists
  refine ⟨_,_,s.gain width_pos.le (fun _ => separation n),?_⟩
  have mono {A B : Tree} (p : Relation.ReflTransGen (Step (b*(Q^3)^n*g)) A B) :
      Relation.ReflTransGen (Step ε) A B := by
    induction p with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail fun κ hk => (edge κ hk).trans (le_of_lt hn)
  exact mono (through s h n)

end
end LiuMubayiNonjump.Canopy
