import Conjectures.MubayiPool
import Conjectures.MubayiFan

/-! Each layer reserves seven of the eight descendant positions.
When every reserved position changes, their combined gain scales by
7P³, which exceeds the factor Q³ for the cost of one change. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {I : Type} {a b : ℝ}

def Pool.layer (s : Pool I a b) (f : I → Tree) :
    Pool (I × Fin 7) (a*(7*P^3)) (b*Q^3) where
  plug h := s.plug fun i => fan (f i) (fun j => h (i,j))
  gain := by
    intro u v d hd cmp κ hk
    rw [show a*(7*P^3)*d = a*(P^3*(0+7*d)) by ring]
    exact s.gain (by unfold P; positivity) (fun i =>
      fan_lower (lower_same _) (fun j => cmp (i,j)) le_rfl hd) κ hk
  cost := by
    rintro u v d hd ⟨i,j⟩ same cmp
    rw [mul_assoc]
    apply s.cost (by unfold Q; positivity) i
    · intro k ne
      exact congrArg (fan (f k)) (funext fun z => same (k,z) (by simp [ne]))
    exact fan_one (j:=j) (fun z hz => same (i,z) (by simp [hz])) cmp hd _

def low : ℕ → Tree
  | 0 => off
  | n+1 => fan off (fun _ => low n)

def high : ℕ → Tree
  | 0 => .stop
  | n+1 => fan .stop (fun _ => high n)

def width : ℝ := P^3*(1/500)
theorem width_pos : 0 < width := by norm_num [width,P]

theorem separation (n : ℕ) : Lower (low n) (high n) width := by
  have gain : Lower off .stop (1/500) := fun _ h => switch_gain (by linarith)
  induction n with
  | zero =>
    exact fun κ k => (by norm_num [width,P] : width ≤ 1/500).trans (gain κ k)
  | succ n ih =>
    have cmp := fan_lower gain (fun _ => ih) (by norm_num) width_pos.le
    exact fun κ k => (by norm_num [width,P] : width ≤ P^3*(1/500 + 7*width)).trans
      (cmp κ k)

def Rich (a b : ℝ) : Prop := 0 < a ∧ 0 < b ∧ b*(Q^3*g) ≤ a*(7*P^3)*width

theorem Rich.next (h : Rich a b) : Rich (a*(7*P^3)) (b*Q^3) := by
  obtain ⟨ha,hb,h⟩ := h
  refine ⟨by unfold P; positivity,by unfold Q; positivity,?_⟩
  have e : Q^3 ≤ 7*P^3 := by norm_num [P,Q]
  calc
    _ = (b*(Q^3*g))*Q^3 := by ring
    _ ≤ a*(7*P^3)*width*(7*P^3) :=
      mul_le_mul h e (by unfold Q; positivity) (by unfold width P; positivity)
    _ = _ := by ring

end
end LiuMubayiNonjump.Canopy
