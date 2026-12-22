import Conjectures.Asides.Xkcd2529Extreme

/-! # A finite list of transfer rules at an exposed site

The terminal state contributes 1. In a rule, `cost` is the number of
marbles accounted for now and `move` is the increment of the minimum rank.
Each letter chooses one physical piece independently, with intersections
excluded by multiplication in the footprint semiring.
-/

namespace MarbleWalk.Sweep

inductive State where
  | stop | free | stem | jump | back | link | pair | start
  deriving DecidableEq, Repr

inductive Letter where
  | here | near | tail | one | two | three
  deriving DecidableEq, Repr

structure Rule where
  letters : List Letter
  dest : State
  cost : ℕ
  move : ℕ
  deriving DecidableEq, Repr

def rules : State → List Rule
  | .stop => []
  | .free => [⟨[.here], .stop, 1, 0⟩, ⟨[.here,.one], .free, 1, 1⟩,
      ⟨[.here,.two], .jump, 1, 1⟩, ⟨[.here,.three], .free, 1, 3⟩]
  | .stem => [⟨[.here,.tail], .stop, 1, 0⟩, ⟨[.here,.one], .stem, 1, 1⟩,
      ⟨[.here,.two], .back, 1, 1⟩, ⟨[.here,.three], .stem, 1, 3⟩]
  | .jump => [⟨[], .free, 0, 1⟩, ⟨[], .link, 0, 0⟩,
      ⟨[.here,.near,.one,.two], .free, 2, 2⟩]
  | .back => [⟨[], .stem, 0, 1⟩, ⟨[.tail], .link, 0, 0⟩,
      ⟨[.here,.near,.one,.two], .stem, 2, 2⟩]
  | .link => [⟨[.here,.one,.near], .stop, 2, 0⟩, ⟨[.here,.two], .link, 1, 1⟩]
  | .pair => [⟨[.here,.tail], .free, 1, 1⟩, ⟨[.here], .stem, 1, 1⟩,
      ⟨[.here,.two], .pair, 1, 1⟩]
  | .start => [⟨[.here,.tail], .stop, 1, 0⟩,
      ⟨[.here,.tail,.one], .free, 1, 1⟩, ⟨[.here,.tail,.two], .jump, 1, 1⟩,
      ⟨[.here,.tail,.three], .free, 1, 3⟩, ⟨[.here,.one], .stem, 1, 1⟩,
      ⟨[.here,.two], .back, 1, 1⟩, ⟨[.here,.three], .stem, 1, 3⟩,
      ⟨[.here,.one,.two], .pair, 1, 1⟩]

def states : List State := [.stop,.free,.stem,.jump,.back,.link,.pair,.start]
theorem in_states (t : State) : t ∈ states := by cases t <;> decide

def State.pending : State → ℕ
  | .jump | .back => 1
  | _ => 0

theorem smaller {t : State} {a : Rule} (ha : a ∈ rules t) :
    a.move ≤ 3 ∧ a.dest.pending < 2*a.cost + t.pending := by
  have h : ∀ u ∈ states, ∀ b ∈ rules u, b.move ≤ 3 ∧ b.dest.pending < 2*b.cost + u.pending :=
    by decide +kernel
  exact h _ (in_states t) _ ha

namespace Axis
open Finset
variable (d : Axis)

def edges (i : ℕ) := ((walks d.N).filter (fun w => tip w == d.pos i)).map guts
def letters : Letter → List Path
  | .here => [[origin]]
  | .near => [[d.pos 1]]
  | .tail => (walks d.N).map fun w => shift (-tip w) w.tail
  | .one => d.edges 1
  | .two => d.edges 2
  | .three => d.edges 3

def letter (l : ℕ) (c : Letter) := ((d.letters c).map fun a => ink (shift (d.pos l) a)).sum

theorem letter_edge (l i : ℕ) :
    ((d.edges i).map fun a => ink (shift (d.pos l) a)).sum = d.track.edge l (l+i) := by
  change _ = interiors d.N (d.pos l) (d.pos (l+i))
  have ht : fromTo d.N (d.pos l) (d.pos (l+i)) =
      ((walks d.N).filter fun w => tip w == d.pos i).toFinset := by
    ext w
    simp only [fromTo_mem,pos_add,List.mem_toFinset,List.mem_filter,mem_walks,beq_iff_eq,
      add_right_inj]
  rw [interiors,ht,List.sum_toFinset _ ((walks_nodup _).filter _)]
  simp [edges,Function.comp_def]

theorem letter_extra (l : ℕ) : d.letter l .tail = d.extra l := by
  have he : space d.N = (walks d.N).toFinset := by ext; simp [mem_space,mem_walks]
  rw [letter,letters,extra,he,List.sum_toFinset _ (walks_nodup _)]
  simp [Function.comp_def,shift_shift,sub_eq_add_neg]

theorem letter_here (l : ℕ) : d.letter l .here = d.track.mark l := by
  simp only [letter,letters,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    shift,origin_zero,add_zero];rfl

theorem letter_near (l : ℕ) : d.letter l .near = d.track.mark (l+1) := by
  simp only [letter,letters,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    shift,track,pos_add]

end Axis
end MarbleWalk.Sweep
