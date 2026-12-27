import GPTopBasic

/-! # Geodesic restrictions on selected interior vertices -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
  {J B S : Finset V} {e : V} {r k : V → ℕ} {t : ℕ}

/-- Selected arcs in J follow the imposed order. -/
theorem Chosen.forward (pick : Chosen U t J B e r k D S) (ctx : Exterior U t J B)
    {x y : V} (hx : x ∈ S ∩ J) (hy : y ∈ S ∩ J) (xy : D x y) : k x ≤ k y := by
  by_contra! lt
  exact (pick.o x y).2.1 xy (pick.early y (inter_subset_right hy) x hx lt
    ((ctx.sym x y).mp ((pick.o x y).1 xy)))

/-- When e is selected, no selected arc leaves its neighbourhood in J. -/
theorem Chosen.no_cross (pick : Chosen U t J B e r k D S) (he : e ∈ B) (es : e ∈ S)
    {x y : V} (hx : x ∈ S ∩ J) (hy : y ∈ S ∩ J)
    (ex : U e x) (ey : ¬ U e y) (xy : D x y) : False :=
  ey ((pick.o e y).1 (general_transitive pick.o pick.gen e es x (inter_subset_left hx)
    y (inter_subset_left hy) (pick.into e he x (inter_subset_right hx) ex) xy))

/-- A three-step walk from e to a selected vertex missing e and all
its neighbours in J cannot pass through another selected vertex. -/
theorem Chosen.no_three (pick : Chosen U t J B e r k D S) (ctx : Exterior U t J B)
    (he : e ∈ B) (es : e ∈ S) {x y : V} (hx : x ∈ S ∩ J) (hy : y ∈ S ∩ J)
    (ne : x ≠ y) (ey : ¬ U e y) (none : ∀ n ∈ J, U e n → ¬ U n y)
    {i j : ℕ} (sum : i + j = 3) (left : Walk D i e x) (right : Walk D j x y) :
    False := by
  have ej := (ctx.mem_compl e).mp he
  have ex' : e ≠ x := fun eq => ej (eq.symm ▸ inter_subset_right hx)
  have ey' : e ≠ y := fun eq => ej (eq.symm ▸ inter_subset_right hy)
  refine pick.gen e es x (inter_subset_left hx) y (inter_subset_left hy) ex' ne ey'
    ⟨i, j, left, right, ?_⟩
  intro l lt walk
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
  · exact ey' walk
  · obtain ⟨w, ew, eq⟩ := walk
    exact ey ((pick.o e y).1 ((show w = y from eq) ▸ ew))
  obtain ⟨n, en, w, nw, eq⟩ := walk
  have un := (pick.o e n).1 en
  have nj : n ∈ J := by
    by_contra outside
    have diff : n ≠ e := fun h => ctx.loopless e (h ▸ un)
    have rest := mem_erase.mpr ⟨diff,(ctx.mem_compl _).mpr outside⟩
    exact (pick.o e n).2.1 en (pick.at_e n rest ((ctx.sym e n).mp un))
  exact none n nj un ((pick.o n y).1 ((show w = y from eq) ▸ nw))

end GPInterval.Rank.Pair.Top
