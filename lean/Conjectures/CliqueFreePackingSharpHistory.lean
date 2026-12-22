import Conjectures.CliqueFreePackingSharpRun
import Conjectures.CliqueFreePackingSharpChange

/-! Extend the history of a surviving row or column by one round. -/

namespace CliqueFreePacking.Sharp
noncomputable section

variable {a : Rates} {u v : Stats} {y q d g i k l : ℝ} {t : ℕ}

theorem traced_zero (h : u.W = 1) (hy : u.Y ≤ a.R₀) (hj : u.J = 0)
    (hb : u.B ≤ a.K*a.R₀) (hv : u.Q = 0)
    (nn : 0 ≤ u.Y ∧ 0 ≤ u.J ∧ 0 ≤ u.B ∧ 0 ≤ u.Q) : Traced a 0 u 1 := by
  let s : History := ⟨fun _ => u.W,fun _ => u.Y,fun _ => u.J,fun _ => u.B,fun _ => u.Q,
    0,0,0,0,0⟩
  exact ⟨s,fun _ => 1,⟨h,hy,hj,hb,hv,nn,fun _ h => (Nat.not_lt_zero _ h).elim⟩,
    ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Traced.next (h : Traced a t u y) (c : Change a u v d g i k l)
    (nn : 0 ≤ v.Y ∧ 0 ≤ v.J ∧ 0 ≤ v.B ∧ 0 ≤ v.Q)
    (lo : 0 ≤ q) (hi : q ≤ a.θ) (skip : a.θ-q ≤ 4*a.θ*g) :
    Traced a (t+1) v (y*(1-q)) := by
  obtain ⟨s,ρ,p,r,hy,hw,he,hj,hb,hv⟩ := h
  let s' : History :=
    ⟨fun j => if j ≤ t then s.W j else v.W,fun j => if j ≤ t then s.Y j else v.Y,
     fun j => if j ≤ t then s.J j else v.J,fun j => if j ≤ t then s.B j else v.B,
     fun j => if j ≤ t then s.Q j else v.Q,fun j => if j < t then s.D j else d,
     fun j => if j < t then s.A j else g,fun j => if j < t then s.I j else i,
     fun j => if j < t then s.k j else k,fun j => if j < t then s.l j else l⟩
  let ρ' := fun j => if j ≤ t then ρ j else y*(1-q)
  have step (j) (hj' : j < t+1) : Round a s' j := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hj'|rfl
    · have old := p.rounds j hj'
      constructor <;> simp only [s',ite_eq_left hj',ite_eq_left hj'.le,
        ite_eq_left (Nat.succ_le_of_lt hj')] <;> first
        | exact old.drop
        | exact old.skip
        | exact old.upper
        | exact old.lower
        | exact old.energy
        | exact old.counter
        | exact old.budget
        | exact old.variance
    constructor <;> simp only [s',le_refl,ite_true,Nat.not_succ_le_self,ite_false,
      lt_self_iff_false,hw,he,hj,hb,hv] <;> first
      | exact c.drop
      | exact c.skip
      | exact c.upper
      | exact c.lower
      | exact c.energy
      | exact c.counter
      | exact c.budget
      | exact c.variance
  have pre : Prefix a s' (t+1) := by
    refine ⟨?_,?_,?_,?_,?_,?_,step⟩ <;> simp only [s',Nat.zero_le,ite_true,
      Nat.not_succ_le_self,ite_false] <;> first
      | exact p.start
      | exact p.energy
      | exact p.counter
      | exact p.budget
      | exact p.variance
      | exact nn
  have track : Track a s' ρ' (t+1) := by
    refine ⟨by simp [ρ',r.init],?_⟩
    intro j hj'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hj'|rfl
    · simpa only [s',ρ',ite_eq_left hj',ite_eq_left hj'.le,ite_eq_left
        (Nat.succ_le_of_lt hj')] using r.step j hj'
    refine ⟨q,lo,hi,?_,?_⟩ <;> simp [ρ',s',hy,skip]
  exact ⟨s',ρ',pre,track,by simp [ρ'],by simp [s'],by simp [s'],by simp [s'],
    by simp [s'],by simp [s']⟩

end
end CliqueFreePacking.Sharp
