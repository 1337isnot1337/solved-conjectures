import WildTeamsChoice

/-!
# The fallback quartet with six internal colours

If neither direct choice works, the two blue points labelled Z use
two distinct mixed colours at the root. The remaining mixed colour
determines the second blue point of the fallback quartet.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {R : Finset V} {z a u v b c : V} {Z i j K : C}

private theorem fourth_colour (p : F.MixedPair R z a Z)
    (hi : i ∈ F.mixedTeam R) (hj : j ∈ F.mixedTeam R)
    (iz : i ≠ Z) (jz : j ≠ Z) (ne : i ≠ j) :
    ∃ K ∈ F.mixedTeam R, K ≠ Z ∧ K ≠ i ∧ K ≠ j ∧
      ∀ t ∈ F.mixedTeam R, t = K ∨ t = Z ∨ t = i ∨ t = j := by
  have sub : ({Z,i,j} : Finset C) ⊆ F.mixedTeam R := by
    simp [insert_subset_iff, p.mixed, hi, hj]
  have size : ({Z,i,j} : Finset C).card = 3 := by simp [iz.symm, jz.symm, ne]
  obtain ⟨K, eq⟩ := card_eq_one.mp (show (F.mixedTeam R \ {Z,i,j}).card = 1 by
    rw [card_sdiff_of_subset sub, p.shape.mixed, size])
  obtain ⟨mixed, out⟩ := mem_sdiff.mp (show K ∈ F.mixedTeam R \ {Z,i,j}
    by rw [eq]; exact mem_singleton_self _)
  simp only [mem_insert, mem_singleton, not_or] at out
  refine ⟨K, mixed, out.1, out.2.1, out.2.2, ?_⟩
  intro t ht
  by_cases mem : t ∈ ({Z,i,j} : Finset C)
  · exact Or.inr (by simpa only [mem_insert, mem_singleton] using mem)
  have h := mem_sdiff.mpr ⟨ht, mem⟩
  rw [eq] at h
  exact Or.inl (mem_singleton.mp h)

variable [Fintype V]

/-- With the obstruction fixed, select a blue point labelled K that
does not meet a in the colour of zu. A mixed colour at ab would give
a second obstruction at the same colour of z. -/
private theorem fallback_blue (p : F.MixedPair R z a Z) (nv : Fintype.card V = 16)
    (none : ¬ F.InsideChoice R z a) (lu : F.BlueLabel R u Z)
    (mixed : K ∈ F.mixedTeam R) (kz : K ≠ Z) (ku : K ≠ F.colour z u)
    (cb : c ∉ R) (ac : F.colour a c = K) (eq : F.colour z c = F.colour a u) :
    ∃ b, F.BlueLabel R b K ∧ F.colour a b ∈ F.acrossTeam R := by
  obtain ⟨b, hb⟩ := sdiff_nonempty.mpr
    (show ¬ F.ends Rᶜ K ⊆ {F.mate (F.colour z u) a} by
      intro sub
      have le := card_le_card sub
      rw [p.shape.two_blue nv mixed, card_singleton] at le
      omega)
  obtain ⟨blue, avoid⟩ := mem_sdiff.mp hb
  have l : F.BlueLabel R b K := ⟨mixed, blue⟩
  refine ⟨b, l, across_colour p.shape.size p.red l.blue ?_⟩
  intro m
  have diff : F.colour z u ≠ F.colour a b := fun e => avoid (mem_singleton.mpr
    ((F.edge _ a b (fun f => l.blue (f ▸ p.red))).mp e.symm).symm)
  have same := p.obstruction nv none lu l kz.symm m ku.symm diff
  have bc := F.colour_inj (show z ≠ b from fun e => l.blue (e ▸ p.root))
    (show z ≠ c from fun e => cb (e ▸ p.root)) (same.trans eq.symm)
  exact l.edge p.red ((congrArg (F.colour a) bc).trans ac)

/-- Either the direct choices work or the fallback produces a quartet
with both root-to-blue edges in crossing colours. -/
theorem inside_anchor (nv : Fintype.card V = 16) (h : F.FourMixed R 2) (hz : z ∈ R) :
    ∃ a, F.InsideChoice R z a := by
  obtain ⟨a, Z, p⟩ := h.red_pair hz
  refine ⟨a, ?_⟩
  by_contra none
  obtain ⟨x, y, xy, pair⟩ := card_eq_two.mp (h.two_blue nv p.mixed)
  have lx : F.BlueLabel R x Z := ⟨p.mixed, by rw [pair]; simp⟩
  have ly : F.BlueLabel R y Z := ⟨p.mixed, by rw [pair]; simp⟩
  have xi := (p.remaining nv none lx).2
  have yi := (p.remaining nv none ly).2
  have diff : F.colour z x ≠ F.colour z y := fun eq =>
    xy (F.colour_inj (fun e => lx.blue (e ▸ hz)) (fun e => ly.blue (e ▸ hz)) eq)
  obtain ⟨K, mixed, kz, kx, ky, all⟩ := fourth_colour p xi yi (p.other lx.blue)
    (p.other ly.blue) diff
  let c := F.mate K a
  have cb : c ∉ R := fun inside => kz ((p.reverse.red_cross mixed).mp inside)
  have ac : F.colour a c = K := F.mate_colour _ _
  have am : F.colour a c ∈ F.mixedTeam R := ac.symm ▸ mixed
  obtain ⟨D, lc⟩ := h.blue_label nv cb
  have dz : D ≠ Z := fun eq => none (p.from_mixed nv (eq ▸ lc) am)
  have kd : K ≠ D := fun eq => lc.edge p.red (ac.trans eq)
  obtain ⟨u, lu, ku, ud⟩ : ∃ u, F.BlueLabel R u Z ∧ K ≠ F.colour z u ∧
      F.colour z u ≠ D := by
    by_cases eq : F.colour z x = D
    · exact ⟨y, ly, ky, fun e => diff (eq.trans e.symm)⟩
    exact ⟨x, lx, kx, eq⟩
  have eq := p.obstruction nv none lu lc dz.symm am ud (ac ▸ ku.symm)
  have zc : F.colour z c ∈ F.acrossTeam R := eq.symm ▸ (p.remaining nv none lu).1
  obtain ⟨b, lb, ab⟩ := fallback_blue p nv none lu mixed kz ku cb ac eq
  have zb : F.colour z b ∈ F.acrossTeam R := by
    apply across_colour h.size hz lb.blue
    intro m
    rcases all _ m with e | e | e | e
    · exact lb.edge hz e
    · exact p.other lb.blue e
    · have bx := F.colour_inj (x := z) (y := b) (z := x) (fun e => lb.blue (e ▸ hz)) (fun e => lx.blue (e ▸ hz)) e
      exact kz (lb.unique nv h (bx.symm ▸ lx))
    · have by' := F.colour_inj (x := z) (y := b) (z := y) (fun e => lb.blue (e ▸ hz)) (fun e => ly.blue (e ▸ hz)) e
      exact kz (lb.unique nv h (by'.symm ▸ ly))
  have diag : F.colour z c ≠ F.colour a b := by
    intro bad
    have ub := F.colour_inj (x := a) (y := u) (z := b) (fun e => lu.blue (e ▸ p.red)) (fun e => lb.blue (e ▸ p.red))
      (eq.symm.trans bad)
    exact kz (lb.unique nv h (ub ▸ lu))
  exact none (p.choose nv lb lc kd ab am diag (mixed_ne_across am zb).symm
    (Or.inr ⟨ac.symm, kz, dz, zb, zc⟩))

end WildFour.Factorization
