import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite metric lines of aspect ratio at most two, for issue 304.
See SHARP-ORDER.md for the source, scope and attribution.
-/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines
/-- All three triangle equalities are allowed. The endpoints satisfy these tests too. -/
def line {X : Type*} [MetricSpace X] (u v : X) : Set X :=
  {x | dist u v = dist u x + dist v x ∨ dist u x = dist u v + dist v x ∨
    dist v x = dist u v + dist u x}

/-- Count distinct sets, using only generators with different endpoints. -/
def lines (X : Type*) [MetricSpace X] [Fintype X] : Finset (Set X) :=
  ((univ ×ˢ univ).filter fun p : X × X => p.1 ≠ p.2).image fun p => line p.1 p.2

variable {X : Type*} [MetricSpace X] {u v a x y z w : X}

theorem line_mem [Fintype X] (h : u ≠ v) : line u v ∈ lines X := by
  exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_univ _, mem_univ _⟩, h⟩, rfl⟩

theorem left_mem (u v : X) : u ∈ line u v :=
  Or.inl (by rw [dist_self, zero_add, dist_comm])

theorem line_symm (u v : X) : line u v = line v u := by
  ext x
  simp only [line, Set.mem_ofPred_eq, dist_comm v u, add_comm (dist v x) (dist u x)]
  tauto

theorem right_mem (u v : X) : v ∈ line u v := line_symm v u ▸ left_mem v u

theorem rotate (h : x ∈ line u v) : v ∈ line u x := by
  simp only [line, Set.mem_ofPred_eq, dist_comm x v, add_comm (dist u x) (dist u v)] at *
  tauto

/-- An admissible scale. We do not require that either extreme be attained. -/
structure Band (X : Type*) [MetricSpace X] where
  d : ℝ
  pos : 0 < d
  bounds : ∀ {x y : X}, x ≠ y → d ≤ dist x y ∧ dist x y ≤ d + d

namespace Band
variable (b : Band X)

def Short (u v : X) : Prop := dist u v = b.d
def Long (u v : X) : Prop := dist u v = b.d + b.d
def Middle (u v : X) : Prop := u ≠ v ∧ ¬ b.Short u v ∧ ¬ b.Long u v

variable {b}

theorem Short.rev (h : b.Short u v) : b.Short v u := by
  unfold Short at *; rwa [dist_comm]

theorem Long.rev (h : b.Long u v) : b.Long v u := by
  unfold Long at *; rwa [dist_comm]

theorem Middle.rev (h : b.Middle u v) : b.Middle v u :=
  ⟨Ne.symm h.1, fun s => h.2.1 s.rev, fun l => h.2.2 l.rev⟩

theorem Short.ne (h : b.Short u v) : u ≠ v :=
  dist_pos.mp (h.symm ▸ b.pos : 0 < dist u v)

theorem Long.ne (h : b.Long u v) : u ≠ v := by
  apply dist_pos.mp
  exact (show dist u v = _ from h).symm ▸ add_pos b.pos b.pos

theorem Long.ns (h : b.Long u v) (s : b.Short u v) : False := by
  unfold Long Short at *
  linarith [b.pos]

theorem not_self (b : Band X) (u : X) : ¬b.Short u u := fun h => h.ne rfl

theorem classify (h : u ≠ v) (p : x ∈ line u v) (hx : x ≠ u) (hy : x ≠ v) :
    (b.Long u v ∧ b.Short u x ∧ b.Short v x) ∨
    (b.Short u v ∧ b.Long u x ∧ b.Short v x) ∨
    (b.Short u v ∧ b.Short u x ∧ b.Long v x) := by
  obtain ⟨a₁, a₂⟩ := b.bounds h
  obtain ⟨c₁, c₂⟩ := b.bounds hx.symm
  obtain ⟨e₁, e₂⟩ := b.bounds hy.symm
  unfold Short Long
  rcases p with p|p|p
  · left; constructor <;> [linarith; constructor <;> linarith]
  · right; left; constructor <;> [linarith; constructor <;> linarith]
  · right; right; constructor <;> [linarith; constructor <;> linarith]

theorem Short.cross (s : b.Short u v) (h : x ∈ line u v) (hu : x ≠ u) (hv : x ≠ v) :
    (b.Long u x ∧ b.Short v x) ∨ (b.Short u x ∧ b.Long v x) := by
  rcases classify (b := b) s.ne h hu hv with p|p|p
  · exact (p.1.ns s).elim
  · exact .inl p.2
  · exact .inr p.2

theorem Long.cross (l : b.Long u v) (h : x ∈ line u v) (hu : x ≠ u) (hv : x ≠ v) :
    b.Short u x ∧ b.Short v x := by
  rcases classify (b := b) l.ne h hu hv with p|p|p
  · exact p.2
  · exact (l.ns p.1).elim
  · exact (l.ns p.1).elim

theorem Middle.ends (m : b.Middle u v) (h : x ∈ line u v) : x = u ∨ x = v := by
  by_cases p : x = u
  · exact .inl p
  by_cases q : x = v
  · exact .inr q
  rcases classify (b := b) m.1 h p q with t|t|t
  · exact (m.2.2 t.1).elim
  · exact (m.2.1 t.1).elim
  · exact (m.2.1 t.1).elim

theorem Short.exclude (s : b.Short u v) (h : b.Short u x) (k : b.Short v x) :
    x ∉ line u v := by
  intro hx
  rcases s.cross hx h.ne.symm k.ne.symm with t|t
  · exact t.1.ns h
  · exact t.2.ns k

theorem Long.includePt (l : b.Long u v) (h : b.Short u x) (k : b.Short v x) :
    x ∈ line u v := by
  left
  unfold Short at h k
  rw [h, k]
  exact l

theorem Short.includePt (s : b.Short u v) (h : b.Long u x) (k : b.Short v x) :
    x ∈ line u v := by
  right; left
  unfold Short at s k
  rw [s, k]
  exact h

theorem Short.fork (s : b.Short a u) (t : b.Short a w)
    (e : line a u = line a w) (h : u ≠ w) : b.Long u w := by
  rcases s.cross (e.symm ▸ right_mem a w) t.ne.symm h.symm with p|p
  · exact (p.1.ns t).elim
  · exact p.2

theorem Long.unique (s : b.Long a u) (t : b.Long a w)
    (e : line a u = line a w) : u = w := by
  by_contra h
  exact t.ns (s.cross (e.symm ▸ right_mem a w) t.ne.symm (Ne.symm h)).1

end Band
end MetricLines
