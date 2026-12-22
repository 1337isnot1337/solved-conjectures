import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Shape.Lattice
import Conjectures.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Conjectures.LimitShapeTest

/-!
# Chains of large steps

A lattice path is cut whenever it reaches the boundary of the box around the current tile. Every
piece that starts in a good tile costs at least a prescribed amount. After loops of the sequence
of tiles are erased, the remaining steps still have disjoint pieces of the path.
-/

namespace LimitShapes

open AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal

/-! ### Paths as lists of steps -/

theorem pathEnd_append (l l' : List Step) : ∀ x, pathEnd x (l ++ l') = pathEnd (pathEnd x l) l' := by
  induction l with
  | nil => exact fun _ => rfl
  | cons s l ih => exact fun x => ih _

theorem eval_pathCost_append (w : Site → ℝ≥0) (l l' : List Step) : ∀ x,
    (pathCost x (l ++ l')).eval w = (pathCost x l).eval w + (pathCost (pathEnd x l) l').eval w := by
  induction l with
  | nil => exact fun x => (zero_add _).symm
  | cons s l ih =>
    intro x
    simp only [List.cons_append, pathCost, Cost.eval, ih, pathEnd, add_assoc]

theorem verts_append_singleton (l : List Step) (s : Step) : ∀ x,
    verts x (l ++ [s]) = verts x l ++ [move (pathEnd x l) s] := by
  induction l with
  | nil => exact fun _ => rfl
  | cons t l ih => intro x; simp only [List.cons_append, verts, ih, pathEnd]

theorem move_add (x y : ℤ × ℤ) (s : Step) : move (x + y) s = move x s + y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rcases s with ⟨_ | _, _ | _⟩ <;>
    simp only [move, Prod.mk_add_mk, Prod.mk.injEq, true_and, and_true] <;> omega

theorem pathEnd_add (l : List Step) : ∀ x y, pathEnd (x + y) l = pathEnd x l + y := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons s l ih => intro x y; simp only [pathEnd, move_add, ih]

theorem verts_add (l : List Step) : ∀ x y, verts (x + y) l = (verts x l).map (· + y) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons s l ih => intro x y; simp only [verts, move_add, ih, List.map_cons]

theorem coord_shift (y : ℤ × ℤ) (ω : Config) (e : Site) :
    coord (shift y ω) e = coord ω (e.1, e.2 + y) := by
  rw [coord, shift_apply_apply]
  refine congrArg ω (Subtype.ext ?_)
  rw [Bridge.coe_edgeShift]
  rcases e with ⟨_ | _, a, b⟩ <;>
    simp [toEdge, hEdge, vEdge, add_assoc, add_comm]

theorem stepEdge_add (x y : ℤ × ℤ) (s : Step) :
    stepEdge (x + y) s = ((stepEdge x s).1, (stepEdge x s).2 + y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rcases s with ⟨_ | _, _ | _⟩ <;>
    simp only [stepEdge, Prod.mk_add_mk, Prod.mk.injEq, true_and, and_true] <;> omega

theorem eval_pathCost_shift (y : ℤ × ℤ) (ω : Config) (l : List Step) : ∀ x,
    (pathCost x l).eval (coord (shift y ω)) = (pathCost (x + y) l).eval (coord ω) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons s l ih =>
    intro x
    simp only [pathCost, Cost.eval, ih, move_add, coord_shift, stepEdge_add]

theorem nonempty_walk (x y : ℤ × ℤ) : Nonempty (grid.Walk x y) :=
  ⟨(Bridge.walkEquiv x y).symm
    (CurvatureVariance.Infra.FPP.nonempty_walk (Bridge.toVertex x) (Bridge.toVertex y)).some⟩

/-- Every lattice point is the end of a list of steps from the origin. -/
theorem exists_pathEnd (z : ℤ × ℤ) : ∃ l, pathEnd 0 l = z := by
  obtain ⟨l, h, -⟩ := exists_steps (nonempty_walk 0 z).some
  exact ⟨l, h⟩

/-! ### Sup norm and tiles -/

theorem supNorm_le_iff {x : ℤ × ℤ} {n : ℕ} :
    supNorm x ≤ n ↔ (-(n : ℤ) ≤ x.1 ∧ x.1 ≤ n) ∧ (-(n : ℤ) ≤ x.2 ∧ x.2 ≤ n) := by
  simp only [supNorm, max_le_iff]; omega

theorem supNorm_add_le (x y : ℤ × ℤ) : supNorm (x + y) ≤ supNorm x + supNorm y := by
  simp only [supNorm, Prod.fst_add, Prod.snd_add]; omega

theorem supNorm_neg (x : ℤ × ℤ) : supNorm (-x) = supNorm x := by simp [supNorm]

theorem supNorm_nsmul (n : ℕ) (x : ℤ × ℤ) : supNorm (n • x) = n * supNorm x := by
  simp [supNorm, Int.natAbs_mul, Nat.mul_max_mul_left]

theorem supNorm_move_le (x c : ℤ × ℤ) (s : Step) : supNorm (move x s - c) ≤ supNorm (x - c) + 1 := by
  rcases s with ⟨_ | _, _ | _⟩ <;> simp only [supNorm, move, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- The index of the tile of side `L` containing a point. -/
def tile (L : ℕ) (x : ℤ × ℤ) : ℤ × ℤ := (x.1 / L, x.2 / L)

/-- The points of a tile. -/
def InTile (L : ℕ) (z x : ℤ × ℤ) : Prop :=
  (0 ≤ x.1 - L * z.1 ∧ x.1 - L * z.1 < L) ∧ (0 ≤ x.2 - L * z.2 ∧ x.2 - L * z.2 < L)

variable {L M : ℕ}

theorem inTile_tile (hL : 0 < L) (x : ℤ × ℤ) : InTile L (tile L x) x := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h : ∀ a : ℤ, 0 ≤ a - L * (a / L) ∧ a - L * (a / L) < L := fun a => by
    rw [← Int.emod_def]
    exact ⟨Int.emod_nonneg _ hL'.ne', Int.emod_lt_of_pos _ hL'⟩
  exact ⟨h _, h _⟩

theorem tile_add (hL : 0 < L) (x z : ℤ × ℤ) : tile L (x + L • z) = tile L x + z := by
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  simp [tile, Prod.ext_iff, Int.add_mul_ediv_left _ _ hL']

/-- A point on the boundary of the box around a tile lies `M` tiles away. -/
theorem supNorm_tile (hL : 0 < L) {x : ℤ × ℤ} (hx : supNorm x = M * L) :
    supNorm (tile L x) = M := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := supNorm_le_iff.1 hx.le
  push_cast at h1
  have lo : ∀ a : ℤ, -((M : ℤ) * L) ≤ a → -(M : ℤ) ≤ a / L := fun a h =>
    (Int.le_ediv_iff_mul_le hL').2 (by linarith)
  have hi : ∀ a : ℤ, a ≤ (M : ℤ) * L → a / L ≤ M := fun a h =>
    (Int.ediv_le_ediv hL' h).trans_eq (Int.mul_ediv_cancel _ hL'.ne')
  refine le_antisymm (supNorm_le_iff.2 ⟨⟨lo _ h1.1.1, hi _ h1.1.2⟩, lo _ h1.2.1, hi _ h1.2.2⟩) ?_
  have key : ∀ a : ℤ, a.natAbs = M * L → (a / L).natAbs = M := by
    intro a ha
    rcases Int.natAbs_eq a with h | h
    · rw [h, ha]; push_cast; rw [Int.mul_ediv_cancel _ hL'.ne', Int.natAbs_natCast]
    · rw [h, ha]; push_cast
      rw [← neg_mul, Int.mul_ediv_cancel _ hL'.ne', Int.natAbs_neg, Int.natAbs_natCast]
  simp only [supNorm, tile] at hx ⊢
  rcases max_choice x.1.natAbs x.2.natAbs with h | h <;> rw [h] at hx
  · exact (key _ hx).symm.le.trans (le_max_left _ _)
  · exact (key _ hx).symm.le.trans (le_max_right _ _)

/-- Two tiles are joined when their indices differ by exactly `M` in sup norm. -/
def tileGraph (M : ℕ) : SimpleGraph (ℤ × ℤ) where
  Adj z w := z ≠ w ∧ supNorm (w - z) = M
  symm := ⟨fun z w h => ⟨h.1.symm, by rw [← neg_sub, supNorm_neg, h.2]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Cutting a path.** Let `φ z w` be at most the cost of every path from tile `z` that first
reaches the boundary of the box around `z` at its last point, in tile `w`. Then every path from a
tile costs at least the sum of `φ` along some walk of tiles, which ends near the end of the
path. -/
theorem exists_chain (hL : 0 < L) (hM : 0 < M) (w : Site → ℝ≥0) (φ : ℤ × ℤ → ℤ × ℤ → ℝ≥0)
    (hφ : ∀ z x l, InTile L z x → (∀ y ∈ verts x l, supNorm (y - L • z) ≤ M * L) →
      supNorm (pathEnd x l - L • z) = M * L →
        φ z (tile L (pathEnd x l)) ≤ (pathCost x l).eval w)
    (l : List Step) : ∀ (z x : ℤ × ℤ) (s : List Step), InTile L z x →
      (∀ y ∈ verts x s, supNorm (y - L • z) < M * L) →
        ∃ z' : ℤ × ℤ, ∃ q : (tileGraph M).Walk z z',
          supNorm (pathEnd x (s ++ l) - L • z') ≤ M * L ∧
            (q.darts.map fun d => φ d.fst d.snd).sum ≤ (pathCost x (s ++ l)).eval w := by
  induction l with
  | nil =>
    intro z x s _ hs
    exact ⟨z, .nil, by rw [List.append_nil]; exact (hs _ (pathEnd_mem_verts s x)).le,
      by simp⟩
  | cons t l ih =>
    intro z x s hx hs
    have hsl : s ++ t :: l = (s ++ [t]) ++ l := by simp
    have hc := hs _ (pathEnd_mem_verts s x)
    have hend : pathEnd x (s ++ [t]) = move (pathEnd x s) t := pathEnd_append s [t] x
    have hstep := supNorm_move_le (pathEnd x s) (L • z) t
    rcases lt_or_ge (supNorm (move (pathEnd x s) t - L • z)) (M * L) with h | h
    · rw [hsl]
      refine ih z x (s ++ [t]) hx fun y hy => ?_
      rw [verts_append_singleton, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hs y hy
      · exact h
    · have heq : supNorm (pathEnd x (s ++ [t]) - L • z) = M * L := by rw [hend]; omega
      set c := pathEnd x (s ++ [t])
      have h1 := hφ z x (s ++ [t]) hx (fun y hy => by
        rw [verts_append_singleton, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact (hs y hy).le
        · rw [← hend]; exact heq.le) heq
      have hML : L ≤ M * L := Nat.le_mul_of_pos_left _ hM
      obtain ⟨z', q, h2, h3⟩ := ih (tile L c) c [] (inTile_tile hL c) (fun y hy => by
        rw [verts, List.mem_singleton] at hy
        subst hy
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := inTile_tile hL c
        refine lt_of_lt_of_le ?_ hML
        simp only [supNorm, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd]
        simp only [nsmul_eq_mul]
        omega)
      have hadj : (tileGraph M).Adj z (tile L c) := by
        have h4 : tile L c - z = tile L (c - L • z) := by
          have := tile_add hL (c - L • z) z
          rw [sub_add_cancel] at this
          rw [this, add_sub_cancel_right]
        have h5 : supNorm (tile L c - z) = M := by rw [h4]; exact supNorm_tile hL heq
        refine ⟨fun h => ?_, h5⟩
        rw [← h, sub_self] at h5
        simp [supNorm] at h5
        omega
      refine ⟨z', .cons hadj q, ?_, ?_⟩
      · rw [hsl, pathEnd_append]; exact h2
      · rw [hsl, eval_pathCost_append, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
        exact add_le_add h1 h3

/-- Erasing loops lowers a sum over the steps of a walk. -/
theorem sum_bypass_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} (q : G.Walk u v)
    (φ : V → V → ℝ≥0) : (q.bypass.darts.map fun d => φ d.fst d.snd).sum ≤
      (q.darts.map fun d => φ d.fst d.snd).sum :=
  (q.darts_bypass_sublist_darts.map _).sum_le_sum (by simp)

end LimitShapes
