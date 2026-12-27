import GPComponentSplit

/-!
# Placing the two ends of a clique path

If the two attachments can only be reached via the same clique vertex,
deleting that vertex separates the rest of the clique. Otherwise the
chosen neighbours can be placed first and last by two swaps.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
  {X : Finset V} {p q : V} {t : ℕ}

private theorem distinct_contacts (m : MissingDegree U t) (path : HasPath U univ)
    (bd : Gap.Boundary U X p q) (big : 2 ≤ X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ U p x ∧ U y q := by
  have ne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx, xp⟩ := component_touches m path bd ne
  obtain ⟨y, hy, yq⟩ := component_touches m path bd.rev ne
  by_contra no
  have xy : x = y := by_contra fun diff => no ⟨x, hx, y, hy, diff, (m.sym _ _).mp xp, yq⟩
  subst y
  have stay (u : V) (hu : u ∈ univ.erase x) (v : V) (uv : U u v) (ux : u ∈ X) :
      v ∈ X := by
    have diff := (mem_erase.mp hu).1
    rcases bd.adj u ux v uv with h | rfl | rfl
    · exact h
    · exact (no ⟨u, ux, x, hx, diff, (m.sym _ _).mp uv, yq⟩).elim
    exact (no ⟨x, hx, u, ux, diff.symm, (m.sym _ _).mp xp, uv⟩).elim
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (X.erase x).card by
    have := card_erase_add_one hx
    omega)
  have px : p ≠ x := fun eq => bd.px (eq.symm ▸ hx)
  have cut : DisconnectedOn U (univ.erase x) :=
    ⟨↑X, z, by simp [(mem_erase.mp hz).1], p, by simp [px],
      mem_of_mem_erase hz, bd.px,
      fun u hu v hv uv => ⟨stay u hu v uv, stay v hv u ((m.sym _ _).mp uv)⟩⟩
  exact m.miss ((cut_vertex_spectrum U m.sym m.loopless path ⟨x, cut⟩ t).mpr
    ⟨(by decide : 2 ≤ 5).trans m.low, m.high.le⟩)

/-- An order on the clique with the required two attachment edges. -/
theorem clique_bridge (m : MissingDegree U t) (path : HasPath U univ)
    (bd : Gap.Boundary U X p q) (cl : Clique U X) (big : 2 ≤ X.card) :
    ∃ r, PathOrder U X r ∧ (∀ z ∈ X, r z = 0 → U p z) ∧
      ∀ z ∈ X, r z + 1 = X.card → U z q := by
  obtain ⟨x, hx, y, hy, ne, px, yq⟩ := distinct_contacts m path bd big
  let a : Fin X.card := ⟨0, by omega⟩
  let b : Fin X.card := ⟨X.card-1, by omega⟩
  have ab : a ≠ b := fun h => by
    have := congrArg Fin.val h
    dsimp only [a, b] at this
    omega
  let f := X.equivFin.trans (Equiv.swap (X.equivFin ⟨x,hx⟩) a)
  have fx : f ⟨x,hx⟩ = a := Equiv.swap_apply_left _ _
  have fy : a ≠ f ⟨y,hy⟩ := fun h =>
    ne (congrArg Subtype.val (f.injective (fx.trans h)))
  let g := f.trans (Equiv.swap (f ⟨y,hy⟩) b)
  have gx : g ⟨x,hx⟩ = a := by
    rw [show g ⟨x,hx⟩ = Equiv.swap (f ⟨y,hy⟩) b (f ⟨x,hx⟩) from rfl, fx,
      Equiv.swap_apply_of_ne_of_ne fy ab]
  have gy : g ⟨y,hy⟩ = b := Equiv.swap_apply_left _ _
  let r (z : V) := if h : z ∈ X then (g ⟨z,h⟩).val else 0
  have val (z : V) (hz : z ∈ X) : r z = (g ⟨z,hz⟩).val := dite_eq_left hz
  have inj (u : V) (hu : u ∈ X) (v : V) (hv : v ∈ X) (eq : r u = r v) : u = v := by
    rw [val u hu, val v hv] at eq
    exact congrArg Subtype.val (g.injective (Fin.ext eq))
  refine ⟨r, ⟨fun z hz => (val z hz).trans_lt (g ⟨z,hz⟩).isLt, ?_, inj, ?_⟩, ?_, ?_⟩
  · intro j hj
    obtain ⟨⟨z,hz⟩, eq⟩ := g.surjective ⟨j,hj⟩
    exact ⟨z, hz, (val z hz).trans (congrArg Fin.val eq)⟩
  · intro u hu v hv eq
    exact cl u hu v hv (by rintro rfl; omega)
  · intro z hz zero
    rw [inj z hz x hx (zero.trans ((val x hx).trans (congrArg Fin.val gx)).symm)]
    exact px
  intro z hz last
  have endval : r y = X.card-1 := (val y hy).trans (congrArg Fin.val gy)
  rw [inj z hz y hy (by omega)]
  exact yq

end GPInterval.Rank.Pair
