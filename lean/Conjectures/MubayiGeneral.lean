import Conjectures.MubayiOverlaps
import Conjectures.MubayiUniformUpper

/-! The conditional chains induce chains of cone optima with the
same step bound and a quantitative gap at the two endpoints. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

open Finset
variable {b a d D : ℕ} {S T : Tree} {s t : Profile b a d} {δ ε : ℝ}

theorem Profile.Optimal.active (sopt : s.Optimal S)
    (size : D = 2*b+3*a+d) (big : 100000 ≤ D) :
    ∀ i, 0 < s.x i ∧ 3/4 ≤ s.z/s.x i := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  intro i
  obtain ⟨low,_,rate⟩ := (sopt.bounds size big).1 i
  exact ⟨lt_of_lt_of_le (by positivity) low,rate⟩

theorem Profile.Optimal.step (sopt : s.Optimal S) (topt : t.Optimal T)
    (size : D = 2*b+3*a+d) (big : 100000 ≤ D) (he : 0 ≤ ε) (cmp : Step ε S T) :
    t.score - s.score ≤ ε := by
  have rev : ∀ κ : ℝ, 3/4 ≤ κ → -ε ≤ W S κ - W T κ :=
    fun κ hk => by linarith only [cmp κ hk]
  have le := topt.toOK.compare sopt (topt.active size big) rev
  linarith only [le,mul_le_mul_of_nonneg_right topt.toOK.cubes he]

theorem Profile.Optimal.gain (sopt : s.Optimal S) (topt : t.Optimal T)
    (size : D = 2*b+3*a+d) (big : 100000 ≤ D) (hd : 0 ≤ δ)
    (cmp : ∀ κ : ℝ, 3/4 ≤ κ → δ ≤ W T κ - W S κ) :
    (b:ℝ)*δ*(1/(16*(D:ℝ)))^3 ≤ t.score - s.score := by
  have each (i : Fin b) : (1/(16*(D:ℝ)))^3 ≤ (s.x i)^3 :=
    pow_le_pow_left₀ (by positivity) ((sopt.bounds size big).1 i).1 _
  have low := sum_le_sum (s:=univ) fun i _ => each i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
  refine le_trans ?_ (sopt.toOK.compare topt (sopt.active size big) cmp)
  linarith only [mul_le_mul_of_nonneg_right low hd]

end
end LiuMubayiNonjump.Canopy
