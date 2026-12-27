import GPTwinPath

/-!
# An induced path outside a separated middle block

If the outside has no induced three-vertex path, its vertices away
from p and q must all meet q. Otherwise deleting p disconnects the
graph. The resulting adjacency closes the spanning path into a cycle.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {X : Finset V} {p q : V} {r : V → ℕ} {t : ℕ}

/-- After deleting p, an exterior component missing q has no way
to leave the outside through the separated block. -/
private theorem exterior_adj (m : MissingDegree U t) (ord : PathOrder U univ r)
    (bd : Gap.Boundary U X p q) (none : ¬ ContainsP3 U (univ \ X))
    (x : V) (hx : x ∉ X) (xp : x ≠ p) (xq : x ≠ q) : U x q := by
  by_contra no
  let C : Set V := {u | u ∉ X ∧ u ≠ q ∧ ¬ U u q}
  have stay (u) (hu : u ∈ univ.erase p) (v) (uv : U u v) (cu : u ∈ C) : v ∈ C := by
    have vx : v ∉ X := by
      intro h
      rcases bd.adj v h u ((m.sym _ _).mp uv) with a | a | a
      · exact cu.1 a
      · exact (mem_erase.mp hu).1 a
      · exact cu.2.1 a
    refine ⟨vx, fun e => cu.2.2 (e ▸ uv), fun vq => none ?_⟩
    exact ⟨u, mem_sdiff.mpr ⟨mem_univ _, cu.1⟩, v, mem_sdiff.mpr ⟨mem_univ _, vx⟩,
      q, mem_sdiff.mpr ⟨mem_univ _, bd.qx⟩, uv, vq, cu.2.1, cu.2.2⟩
  have cut : DisconnectedOn U (univ.erase p) :=
    ⟨C, x, by simp [xp], q, by simp [bd.pq.symm], ⟨hx, xq, no⟩, fun h => h.2.1 rfl,
      fun u hu v hv uv => ⟨stay u hu v uv, stay v hv u ((m.sym _ _).mp uv)⟩⟩
  exact m.miss ((cut_vertex_spectrum U m.sym m.loopless ⟨r, ord⟩ ⟨p, cut⟩ t).mpr
    ⟨(by decide : 2 ≤ 5).trans m.low, m.high.le⟩)

/-- A missing score forces an induced three-vertex path outside X.
No bound on the target by the exterior capacity is required. -/
theorem middle_outside_p3 (m : MissingDegree U t) (ord : PathOrder U univ r)
    (pq : r p + 1 < r q) (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q)
    (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (outside : 3 ≤ (univ \ X).card) : ContainsP3 U (univ \ X) := by
  have bd : Gap.Boundary U X p q :=
    ⟨adj, fun h => (lt_irrefl _ ((inside p).mp h).1),
      fun h => (lt_irrefl _ ((inside q).mp h).2), fun e => by subst q; omega⟩
  have lq := ord.lt q (mem_univ _)
  obtain ⟨z, _, rz⟩ := ord.onto (r p + 1) (pq.trans lq)
  have cut := bd.cut m.sym ⟨z, (inside z).mpr (by omega)⟩ outside
  have bounds : 2 ≤ t ∧ t ≤ cap U univ := ⟨(by decide : 2 ≤ 5).trans m.low, m.high.le⟩
  have first : r p ≠ 0 := fun zero =>
    m.miss ((endpoint_cut_spectrum U m.sym m.loopless ord q p zero cut t).mpr bounds)
  by_contra none
  have close (x y : V) (last : r x + 1 = Fintype.card V) (start : r y = 0) : U x y := by
    rw [card_univ] at lq
    have ny : y ∉ X := fun h => by have := (inside y).mp h; omega
    have nx : x ∉ X := fun h => by have := (inside x).mp h; omega
    have yq := exterior_adj m ord bd none y ny (by rintro rfl; omega) (by rintro rfl; omega)
    by_cases eq : x = q
    · exact (m.sym _ _).mp (eq.symm ▸ yq)
    have xq := exterior_adj m ord bd none x nx (by rintro rfl; omega) eq
    exact by_contra fun xy => none ⟨x, mem_sdiff.mpr ⟨mem_univ _, nx⟩,
      q, mem_sdiff.mpr ⟨mem_univ _, bd.qx⟩, y, mem_sdiff.mpr ⟨mem_univ _, ny⟩,
      xq, (m.sym _ _).mp yq, by rintro rfl; omega, xy⟩
  exact m.miss ((hamiltonian_cut_spectrum U m.sym m.loopless ord close q p cut t).mpr bounds)

end GPInterval.Rank.Pair
