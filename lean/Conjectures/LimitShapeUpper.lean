import Conjectures.LimitShapeChain
import Conjectures.LimitShapeFamily

/-!
# The upper certificate

A path from the origin to a multiple of a point is given together with finitely many further
paths. The minimum of their costs, capped at a level, bounds the time constant. Detours around the
edges of the first path control the second moment.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

/-! ### Detours around an edge -/

/-- Four edge-disjoint paths between the ends of an edge. -/
def detours : Bool → Fin 4 → List Step
  | true => ![[(true, true)], [(false, true), (true, true), (false, false)],
      [(false, false), (true, true), (false, true)],
      [(true, false), (false, true), (false, true), (true, true), (true, true), (true, true),
        (false, false), (false, false), (true, false)]]
  | false => ![[(false, true)], [(true, true), (false, true), (true, false)],
      [(true, false), (false, true), (true, true)],
      [(false, false), (true, true), (true, true), (false, true), (false, true), (false, true),
        (true, false), (true, false), (false, false)]]

/-- The cost of the cheapest of the four detours. -/
def detour (e : Site) : Cost :=
  .min (.min (pathCost e.2 (detours e.1 0)) (pathCost e.2 (detours e.1 1)))
    (.min (pathCost e.2 (detours e.1 2)) (pathCost e.2 (detours e.1 3)))

/-- The far end of an edge. -/
def farEnd (e : Site) : ℤ × ℤ := move e.2 (e.1, true)

/-- The walk given by a list of steps. -/
def walkOf : ∀ (x : ℤ × ℤ) (l : List Step), grid.Walk x (pathEnd x l)
  | x, [] => (SimpleGraph.Walk.nil : grid.Walk x x)
  | x, s :: l => (SimpleGraph.Walk.cons (grid_adj_move x s) (walkOf (move x s) l) :
      grid.Walk x (pathEnd (move x s) l))

theorem walkCost_walkOf (ω : Config) : ∀ (l : List Step) (x : ℤ × ℤ),
    walkCost ω (walkOf x l) = (pathCost x l).eval (coord ω)
  | [], x => walkCost_nil ω x
  | s :: l, x => (walkCost_cons_move ω s (grid_adj_move x s) (walkOf (move x s) l)).trans
      (by rw [walkCost_walkOf ω l]; rfl)

theorem pathEnd_detours (b : Bool) (i : Fin 4) :
    pathEnd 0 (detours b i) = farEnd (b, 0, 0) := by
  revert b i; decide

/-- The four detours of an edge at the origin as walks. -/
def detourWalk (b : Bool) (i : Fin 4) : grid.Walk (0 : ℤ × ℤ) (farEnd (b, 0, 0)) :=
  (walkOf 0 (detours b i)).copy rfl (pathEnd_detours b i)

theorem walkCost_detourWalk (ω : Config) (b : Bool) (i : Fin 4) :
    walkCost ω (detourWalk b i) = (pathCost 0 (detours b i)).eval (coord ω) := by
  exact (Bridge.walkCost_copy ω _ _ _).trans (walkCost_walkOf ω _ _)

theorem length_detourWalk (b : Bool) (i : Fin 4) : (detourWalk b i).length ≤ 9 := by
  revert b i; decide

theorem disjoint_detourWalk (b : Bool) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (walkEdgeSet (detourWalk b i)) (walkEdgeSet (detourWalk b j)) := by
  refine disjoint_walkEdgeSet_of_edges ?_
  revert b i j
  decide

theorem eval_detour (ω : Config) (e : Site) :
    (detour e).eval (coord ω) = minCost4 (detourWalk e.1) (shift e.2 ω) := by
  simp only [detour, Cost.eval, minCost4, walkCost_detourWalk, eval_pathCost_shift, zero_add]

theorem passageTime_le_detour (ω : Config) (e : Site) :
    passageTime ω e.2 (farEnd e) ≤ (detour e).eval (coord ω) := by
  rw [eval_detour]
  refine le_trans (le_of_eq ?_) (passageTime_le_minCost4 _ _)
  rw [passageTime_shift, zero_add]
  congr 1
  rcases e with ⟨_ | _, a, b⟩ <;> simp [farEnd, move, add_comm]

variable (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]

theorem moment_detour (e : Site) :
    ∫⁻ ω, (((detour e).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂law ν ≤ 9 ^ 6 * moment ν := by
  simp_rw [eval_detour]
  exact ((measurePreserving_shift (isIIDWeights_law ν) e.2).lintegral_comp
    ((measurable_minCost4 (detourWalk e.1)).coe_nnreal_ennreal.pow_const 2)).trans_le
    (lintegral_sq_minCost4_le (isIIDWeights_law ν) (detourWalk e.1)
      (fun _ _ => disjoint_detourWalk e.1) (length_detourWalk e.1))

/-- The cost of a path whose edges may be replaced by their detours. -/
def thick (x : ℤ × ℤ) : List Step → Cost
  | [] => .zero
  | s :: l => .add (detour (stepEdge x s)) (thick (move x s) l)

theorem passageTime_le_step (ω : Config) (x : ℤ × ℤ) (s : Step) :
    passageTime ω x (move x s) ≤ (detour (stepEdge x s)).eval (coord ω) := by
  have h := passageTime_le_detour ω (stepEdge x s)
  rcases s with ⟨_ | _, _ | _⟩
  · rw [passageTime_symm]
    simpa [stepEdge, farEnd, move] using h
  · exact h
  · rw [passageTime_symm]
    simpa [stepEdge, farEnd, move] using h
  · exact h

theorem passageTime_le_thick (ω : Config) : ∀ (l : List Step) (x : ℤ × ℤ),
    passageTime ω x (pathEnd x l) ≤ (thick x l).eval (coord ω)
  | [], x => (passageTime_self ω x).le
  | s :: l, x => (passageTime_triangle ω x (move x s) _).trans
      (add_le_add (passageTime_le_step ω x s) (passageTime_le_thick ω l _))

theorem measurable_eval (t : Cost) : Measurable fun ω : Config => t.eval (coord ω) := by
  induction t with
  | zero => exact measurable_const
  | edge e => exact measurable_coord e
  | add a b iha ihb => exact iha.add ihb
  | min a b iha ihb => exact iha.min ihb

/-- The second moment along a path grows at most quadratically in its length. -/
theorem moment_thick (l : List Step) : ∀ x : ℤ × ℤ,
    ∫⁻ ω, (((thick x l).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ^ 2 ∂law ν ≤ (l.length : ℝ≥0∞) ^ 2 *
      (9 ^ 6 * moment ν) := by
  have key : ∀ x : ℤ × ℤ, (∫⁻ ω, (((thick x l).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) ∂law ν) ^
      (1 / 2 : ℝ) ≤ (l.length : ℝ≥0∞) * (9 ^ 6 * moment ν) ^ (1 / 2 : ℝ) := by
    induction l with
    | nil => intro x; simp [thick, Cost.eval]
    | cons s l ih =>
      intro x
      have h1 := ENNReal.lintegral_Lp_add_le (μ := law ν) (p := 2)
        (measurable_eval (detour (stepEdge x s))).coe_nnreal_ennreal.aemeasurable
        (measurable_eval (thick (move x s) l)).coe_nnreal_ennreal.aemeasurable (by norm_num)
      have h2 := moment_detour ν (stepEdge x s)
      simp only [thick, Cost.eval, ENNReal.coe_add]
      refine h1.trans ?_
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      refine add_le_add (ih _) (ENNReal.rpow_le_rpow ?_ (by norm_num))
      simpa only [ENNReal.rpow_ofNat] using h2
  intro x
  have h := ENNReal.rpow_le_rpow (key x) (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul] at h
  simpa using h

/-! ### The certificate -/

/-- The cost of the cheapest of finitely many paths from the origin, or of the first path with
detours. -/
def upCost (l₀ : List Step) (ls : List (List Step)) : Cost :=
  ls.foldr (fun l t => .min (pathCost 0 l) t) (thick 0 l₀)

theorem upCost_le_thick (ω : Config) (l₀ : List Step) (ls : List (List Step)) :
    (upCost l₀ ls).eval (coord ω) ≤ (thick 0 l₀).eval (coord ω) := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih => exact (min_le_right _ _).trans ih

theorem upCost_le_path (ω : Config) {l₀ l : List Step} {ls : List (List Step)} (hl : l ∈ ls) :
    (upCost l₀ ls).eval (coord ω) ≤ (pathCost 0 l).eval (coord ω) := by
  induction ls with
  | nil => simp at hl
  | cons l' ls ih =>
    rcases List.mem_cons.1 hl with rfl | hl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hl)

theorem passageTime_le_upCost (ω : Config) {l₀ : List Step} {ls : List (List Step)}
    (h : ∀ l ∈ ls, pathEnd 0 l = pathEnd 0 l₀) :
    passageTime ω 0 (pathEnd 0 l₀) ≤ (upCost l₀ ls).eval (coord ω) := by
  induction ls with
  | nil => exact passageTime_le_thick ω l₀ 0
  | cons l ls ih =>
    refine le_min ?_ (ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    rw [← h l List.mem_cons_self]
    exact passageTime_le_pathCost ω 0 l

/-- A capped mean and the second moment bound the mean of the passage time. -/
theorem mean_le_of_up {l₀ : List Step} {ls : List (List Step)}
    (h : ∀ l ∈ ls, pathEnd 0 l = pathEnd 0 l₀) {A : ℕ} (hA : 0 < A) :
    ∫⁻ ω, (passageTime ω 0 (pathEnd 0 l₀) : ℝ≥0∞) ∂law ν ≤
      capMean ν (upCost l₀ ls) A + (l₀.length : ℝ≥0∞) ^ 2 * (9 ^ 6 * moment ν) / A := by
  have hA0 : (A : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
  have hpt : ∀ ω : Config, (passageTime ω 0 (pathEnd 0 l₀) : ℝ≥0∞) ≤
      ((min ((upCost l₀ ls).eval (coord ω)) A : ℝ≥0) : ℝ≥0∞) +
        (((thick 0 l₀).eval (coord ω) : ℝ≥0) : ℝ≥0∞) ^ 2 / A := by
    intro ω
    have h1 := passageTime_le_upCost ω h
    have h2 := upCost_le_thick ω l₀ ls
    set y := (upCost l₀ ls).eval (coord ω)
    set w := (thick 0 l₀).eval (coord ω)
    have h3 : y ≤ min y A + w ^ 2 / A := by
      rcases le_total y A with h4 | h4
      · rw [min_eq_left h4]; exact le_self_add
      · refine le_trans ?_ le_add_self
        rw [le_div_iff₀ (Nat.cast_pos.2 hA), pow_two]
        exact mul_le_mul' h2 (h4.trans h2)
    rw [← ENNReal.coe_pow, ← ENNReal.coe_natCast A, ← ENNReal.coe_div hA0, ← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.2 (h1.trans h3)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left ((measurable_eval _).min measurable_const).coe_nnreal_ennreal]
  refine add_le_add le_rfl ?_
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ ((measurable_eval _).coe_nnreal_ennreal.pow_const 2)]
  gcongr
  exact moment_thick ν l₀ 0

end LimitShapes
