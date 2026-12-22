import Conjectures.Asides.Xkcd2529Grammar

/-! # The transfer rules realize the identities in the occupation series -/

namespace MarbleWalk.Sweep.Axis
open PowerSeries
noncomputable section

variable (d : Axis) (r l : ℕ)

def val : State → Series
  | .stop => 1
  | .free => d.track.A bare r l
  | .stem => d.track.A d.extra r l
  | .jump => d.track.J bare r l
  | .back => d.track.J d.extra r l
  | .link => d.track.L r l
  | .pair => d.track.D d.extra bare r l
  | .start => d.track.root d.extra bare r l

def applyAll : List Letter → Series → Series
  | [], f => f
  | c::cs, f => liftT (d.letter l c) * applyAll cs f

def act (a : Rule) : Series :=
  X^a.cost * d.applyAll l a.letters (d.val r (l+a.move) a.dest)

theorem letter_one : d.letter l .one = d.track.edge l (l+1) := d.letter_edge _ _
theorem letter_two : d.letter l .two = d.track.edge l (l+2) := d.letter_edge _ _
theorem letter_three : d.letter l .three = d.track.edge l (l+3) := d.letter_edge _ _

set_option maxHeartbeats 800000 in
theorem run (t : State) (h : l+3 ≤ r) (hne : t ≠ .stop) :
    d.val r l t = ((rules t).map (d.act r l)).sum := by
  cases t with
  | stop => exact (hne rfl).elim
  | free =>
    rw [val,Track.A_front _ bare (show l ≤ r by omega),Track.front_eq _ bare h]
    simp only [rules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      act,applyAll,val,letter_here,letter_one,letter_two,letter_three,
      Track.W,Track.E,bare,map_one]
    ring
  | stem =>
    rw [val,Track.A_front _ d.extra (show l ≤ r by omega),Track.front_eq _ d.extra h]
    simp only [rules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      act,applyAll,val,letter_here,letter_extra,letter_one,letter_two,letter_three,
      Track.W,Track.E]
    ring
  | jump =>
    rw [val,Track.jump_eq _ bare h]
    simp only [rules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      act,applyAll,val,letter_here,letter_near,letter_one,letter_two,Nat.add_zero,
      Track.W,Track.E,bare,map_one]
    ring
  | back =>
    rw [val,Track.jump_eq _ d.extra h]
    simp only [rules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      act,applyAll,val,letter_here,letter_near,letter_extra,letter_one,letter_two,Nat.add_zero,
      Track.W,Track.E]
    ring
  | link =>
    rw [val,Track.link_eq _ h]
    simp only [rules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      act,applyAll,val,letter_here,letter_near,letter_one,letter_two,
      Track.W,Track.E]
    ring
  | pair =>
    rw [val,Track.pair_eq _ _ _ h]
    simp only [rules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      act,applyAll,val,letter_here,letter_extra,letter_two,
      Track.W,Track.E,bare,map_one]
    ring
  | start =>
    rw [val,Track.root_eq _ _ _ h,Track.front_eq _ bare h]
    simp only [rules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      act,applyAll,val,letter_here,letter_extra,letter_one,letter_two,letter_three,
      Track.W,Track.E,bare,map_one]
    ring

end
end MarbleWalk.Sweep.Axis
