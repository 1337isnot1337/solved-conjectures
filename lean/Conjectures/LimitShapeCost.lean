import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Shape.Moments
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial

/-!
# Finite cost expressions

Costs of explicit lattice paths, their sums and their minima are recorded as expressions in the
weights of finitely many edges. The same expression is evaluated exactly in rational arithmetic
and analyzed over the reals.
-/

namespace LimitShapes

open AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal

/-- An edge of the square lattice: its axis (`true` for horizontal) and its lower left end. -/
abbrev Site := Bool × ℤ × ℤ

/-- The edge with given coordinates. -/
def toEdge (e : Site) : Edge := if e.1 then hEdge e.2 else vEdge e.2

/-- A cost expression in the weights of finitely many edges. -/
inductive Cost
  | zero : Cost
  | edge : Site → Cost
  | add : Cost → Cost → Cost
  | min : Cost → Cost → Cost

namespace Cost

/-- The value of an expression for given weights. -/
def eval {R : Type*} [Zero R] [Add R] [Min R] (w : Site → R) : Cost → R
  | zero => 0
  | edge e => w e
  | add a b => eval w a + eval w b
  | min a b => Min.min (eval w a) (eval w b)

/-- The edges of an expression, with repetitions. -/
def edges : Cost → List Site
  | zero => []
  | edge e => [e]
  | add a b => edges a ++ edges b
  | min a b => edges a ++ edges b

theorem eval_congr {R : Type*} [Zero R] [Add R] [Min R] {w w' : Site → R} (t : Cost)
    (h : ∀ e ∈ t.edges, w e = w' e) : t.eval w = t.eval w' := by
  induction t with
  | zero => rfl
  | edge e => exact h e (by simp [edges])
  | add a b iha ihb | min a b iha ihb =>
    simp only [eval]
    rw [iha fun e he => h e (by simp [edges, he]), ihb fun e he => h e (by simp [edges, he])]

theorem eval_mono {w w' : Site → ℝ≥0} (h : ∀ e, w e ≤ w' e) (t : Cost) :
    t.eval w ≤ t.eval w' := by
  induction t with
  | zero => exact le_rfl
  | edge e => exact h e
  | add a b iha ihb => exact add_le_add iha ihb
  | min a b iha ihb => exact min_le_min iha ihb

theorem eval_cast (w : Site → ℚ≥0) (t : Cost) :
    ((t.eval w : ℚ≥0) : ℝ≥0) = t.eval fun e => (w e : ℝ≥0) := by
  induction t with
  | zero => simp [eval]
  | edge e => rfl
  | add a b iha ihb => simp only [eval, ← iha, ← ihb, NNRat.cast_add]
  | min a b iha ihb => simp only [eval, ← iha, ← ihb, NNRat.cast_min]

theorem continuous_eval {X : Type*} [TopologicalSpace X] {w : X → Site → ℝ≥0} (t : Cost)
    (h : ∀ e ∈ t.edges, Continuous fun x => w x e) : Continuous fun x => t.eval (w x) := by
  induction t with
  | zero => exact continuous_const
  | edge e => exact h e (by simp [edges])
  | add a b iha ihb =>
    have ha := iha fun e he => h e (by simp [edges, he])
    have hb := ihb fun e he => h e (by simp [edges, he])
    exact ha.add hb
  | min a b iha ihb =>
    have ha := iha fun e he => h e (by simp [edges, he])
    have hb := ihb fun e he => h e (by simp [edges, he])
    exact ha.min hb

/-- Changing every weight by at most `ε` below the level `N` changes the value, capped at
`A ≤ N`, by at most `ε` for each edge. -/
theorem min_eval_le {w w' : Site → ℝ≥0} {A N ε : ℝ≥0} (hA : A ≤ N) (t : Cost)
    (h : ∀ e ∈ t.edges, Min.min (w e) N ≤ w' e + ε) :
    Min.min (t.eval w) A ≤ Min.min (t.eval w') A + t.edges.length * ε := by
  induction t with
  | zero => simp [eval]
  | edge e =>
    have := h e (by simp [edges])
    simp only [eval, edges, List.length_singleton, Nat.cast_one, one_mul]
    rw [min_add]
    refine le_min ((min_le_min le_rfl hA).trans this) ((min_le_right _ _).trans le_self_add)
  | add a b iha ihb =>
    have ha := iha fun e he => h e (by simp [edges, he])
    have hb := ihb fun e he => h e (by simp [edges, he])
    simp only [eval, edges, List.length_append, Nat.cast_add, add_mul]
    set p : ℝ≥0 := a.edges.length * ε
    set q : ℝ≥0 := b.edges.length * ε
    have h1 : Min.min (a.eval w + b.eval w) A ≤ Min.min (a.eval w) A + Min.min (b.eval w) A := by
      rcases le_total (a.eval w) A with h | h
      · rcases le_total (b.eval w) A with h' | h'
        · rw [min_eq_left h, min_eq_left h']; exact min_le_left _ _
        · rw [min_eq_right h']; exact (min_le_right _ _).trans le_add_self
      · rw [min_eq_right h]; exact (min_le_right _ _).trans le_self_add
    rw [min_add]
    refine le_min ?_ ((min_le_right _ _).trans le_self_add)
    calc _ ≤ _ := h1
      _ ≤ (Min.min (a.eval w') A + p) + (Min.min (b.eval w') A + q) := add_le_add ha hb
      _ ≤ (a.eval w' + p) + (b.eval w' + q) := by gcongr <;> exact min_le_left _ _
      _ = _ := by ring
  | min a b iha ihb =>
    have ha := iha fun e he => h e (by simp [edges, he])
    have hb := ihb fun e he => h e (by simp [edges, he])
    simp only [eval, edges, List.length_append, Nat.cast_add, add_mul]
    rcases le_total (a.eval w') (b.eval w') with h | h
    · rw [min_eq_left h]
      exact (min_le_min (min_le_left _ _) le_rfl).trans (ha.trans (by gcongr; exact le_self_add))
    · rw [min_eq_right h]
      exact (min_le_min (min_le_right _ _) le_rfl).trans (hb.trans (by gcongr; exact le_add_self))

end Cost

/-! ### Lattice paths -/

/-- A unit step: its axis (`true` for horizontal) and its sign (`true` for positive). -/
abbrev Step := Bool × Bool

/-- The end of a step. -/
def move (x : ℤ × ℤ) (s : Step) : ℤ × ℤ :=
  match s with
  | (true, true) => (x.1 + 1, x.2)
  | (true, false) => (x.1 - 1, x.2)
  | (false, true) => (x.1, x.2 + 1)
  | (false, false) => (x.1, x.2 - 1)

/-- The edge used by a step. -/
def stepEdge (x : ℤ × ℤ) (s : Step) : Site :=
  match s with
  | (true, true) => (true, x)
  | (true, false) => (true, (x.1 - 1, x.2))
  | (false, true) => (false, x)
  | (false, false) => (false, (x.1, x.2 - 1))

/-- The end of a path. -/
def pathEnd (x : ℤ × ℤ) : List Step → ℤ × ℤ
  | [] => x
  | s :: l => pathEnd (move x s) l

/-- The vertices of a path. -/
def verts (x : ℤ × ℤ) : List Step → List (ℤ × ℤ)
  | [] => [x]
  | s :: l => x :: verts (move x s) l

/-- The cost of a path. -/
def pathCost (x : ℤ × ℤ) : List Step → Cost
  | [] => .zero
  | s :: l => .add (.edge (stepEdge x s)) (pathCost (move x s) l)

theorem coe_toEdge_stepEdge (x : ℤ × ℤ) (s : Step) :
    ((toEdge (stepEdge x s) : Edge) : Sym2 (ℤ × ℤ)) = s(x, move x s) := by
  obtain ⟨a, b⟩ := x
  rcases s with ⟨_ | _, _ | _⟩ <;> simp [stepEdge, toEdge, hEdge, vEdge, move]

theorem grid_adj_move (x : ℤ × ℤ) (s : Step) : grid.Adj x (move x s) := by
  have := (toEdge (stepEdge x s)).2
  rwa [coe_toEdge_stepEdge] at this

theorem exists_step {x y : ℤ × ℤ} (h : grid.Adj x y) : ∃ s, y = move x s := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rcases grid_adj_iff.1 h with h | h | h | h <;> simp only at h
  · exact ⟨(true, true), by simp only [move, Prod.mk.injEq]; omega⟩
  · exact ⟨(true, false), by simp only [move, Prod.mk.injEq]; omega⟩
  · exact ⟨(false, true), by simp only [move, Prod.mk.injEq]; omega⟩
  · exact ⟨(false, false), by simp only [move, Prod.mk.injEq]; omega⟩

/-- The weights in coordinates. -/
def coord (ω : Config) : Site → ℝ≥0 := fun e => ω (toEdge e)

theorem walkCost_cons_move (ω : Config) {x y : ℤ × ℤ} (s : Step) (h : grid.Adj x (move x s))
    (p : grid.Walk (move x s) y) :
    walkCost ω (.cons h p) = coord ω (stepEdge x s) + walkCost ω p := by
  rw [walkCost_cons]
  congr 2
  exact Subtype.ext (coe_toEdge_stepEdge x s).symm

/-- Every list of steps is a walk with the same cost and vertices. -/
theorem exists_walk (ω : Config) (l : List Step) : ∀ x, ∃ p : grid.Walk x (pathEnd x l),
    walkCost ω p = (pathCost x l).eval (coord ω) ∧ p.support = verts x l := by
  induction l with
  | nil => exact fun x => ⟨.nil, walkCost_nil ω x, rfl⟩
  | cons s l ih =>
    intro x
    obtain ⟨p, h1, h2⟩ := ih (move x s)
    refine ⟨.cons (grid_adj_move x s) p, ?_, congrArg (x :: ·) h2⟩
    exact (walkCost_cons_move ω s (grid_adj_move x s) p).trans (by rw [h1]; rfl)

/-- Every walk is given by a list of steps with the same cost and vertices. -/
theorem exists_steps {x y : ℤ × ℤ} (p : grid.Walk x y) : ∃ l : List Step, pathEnd x l = y ∧
    verts x l = p.support ∧ l.length = p.length ∧
      ∀ ω : Config, (pathCost x l).eval (coord ω) = walkCost ω p := by
  induction p with
  | nil => exact ⟨[], rfl, rfl, rfl, fun ω => (walkCost_nil ω _).symm⟩
  | @cons x x' y h p ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih
    obtain ⟨s, rfl⟩ := exists_step h
    exact ⟨s :: l, h1, by simp [verts, h2], by simp [h3], fun ω => by
      rw [walkCost_cons_move, ← h4]; rfl⟩

theorem passageTime_le_pathCost (ω : Config) (x : ℤ × ℤ) (l : List Step) :
    passageTime ω x (pathEnd x l) ≤ (pathCost x l).eval (coord ω) := by
  obtain ⟨p, h, _⟩ := exists_walk ω l x
  exact h ▸ passageTime_le_walkCost ω p

theorem pathEnd_mem_verts (l : List Step) : ∀ x, pathEnd x l ∈ verts x l := by
  induction l with
  | nil => exact fun x => List.mem_singleton_self x
  | cons s l ih => exact fun x => List.mem_cons_of_mem _ (ih _)

theorem mem_edges_pathCost {l : List Step} : ∀ {x : ℤ × ℤ} {e : Site},
    e ∈ (pathCost x l).edges → ∀ u ∈ ((toEdge e : Edge) : Sym2 (ℤ × ℤ)), u ∈ verts x l := by
  induction l with
  | nil => intro x e he; simp [pathCost, Cost.edges] at he
  | cons s l ih =>
    intro x e he u hu
    simp only [pathCost, Cost.edges, List.singleton_append, List.mem_cons] at he
    rcases he with rfl | he
    · rw [coe_toEdge_stepEdge, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        cases l <;> simp [verts]
    · exact List.mem_cons_of_mem _ (ih he u hu)

end LimitShapes
