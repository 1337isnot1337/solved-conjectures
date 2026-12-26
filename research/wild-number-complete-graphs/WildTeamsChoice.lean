import WildTeamsLabels

/-!
# First choices with six internal colours

Take the red mate a of the root in its mixed internal colour Z.
If either blue point labelled Z has a mixed edge to a, there is
a choice of the other blue point by counting at most five exclusions.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype V]
  {F : Factorization V C} {R : Finset V} {z a b c u v : V} {Z B D i : C}

/-- In the first case one blue label is Z. In the fallback case
both edges from the root to the blue points have crossing colours. -/
structure InsideAnchor (F : Factorization V C) (R : Finset V) (z a b c : V)
    (B D : C) : Prop extends F.TeamQuartet R z a b c where
  ac : F.colour a c ∈ F.mixedTeam R
  left : F.BlueLabel R b B
  right : F.BlueLabel R c D
  distinct : B ≠ D
  cases : ((B = F.colour z a ∨ D = F.colour z a) ∧ F.colour z b ≠ D ∧ F.colour z c ≠ B) ∨
    (B = F.colour a c ∧ B ≠ F.colour z a ∧ D ≠ F.colour z a ∧
     F.colour z b ∈ F.acrossTeam R ∧ F.colour z c ∈ F.acrossTeam R)

def InsideChoice (F : Factorization V C) (R : Finset V) (z a : V) : Prop :=
  ∃ b c B D, F.InsideAnchor R z a b c B D

theorem MixedPair.choose (p : F.MixedPair R z a Z) (nv : Fintype.card V = 16)
    (left : F.BlueLabel R b B) (right : F.BlueLabel R c D) (diff : B ≠ D)
    (ab : F.colour a b ∈ F.acrossTeam R) (ac : F.colour a c ∈ F.mixedTeam R)
    (diag : F.colour z c ≠ F.colour a b) (other : F.colour z b ≠ F.colour a c)
    (cases : ((B = Z ∨ D = Z) ∧ F.colour z b ≠ D ∧ F.colour z c ≠ B) ∨
      (B = F.colour a c ∧ B ≠ Z ∧ D ≠ Z ∧
       F.colour z b ∈ F.acrossTeam R ∧ F.colour z c ∈ F.acrossTeam R)) :
    F.InsideChoice R z a := by
  obtain ⟨ne, bc⟩ := left.join right nv p.shape diff
  exact ⟨b, c, B, D, ⟨p.root, p.red, left.blue, right.blue, p.ne, ne,
    p.edge.symm ▸ p.mixed, bc, ab, diag, other⟩, ac, left, right, diff, by rwa [p.edge]⟩

def mixedBlues (F : Factorization V C) (R : Finset V) (a : V) : Finset V :=
  Rᶜ.filter fun x => F.colour a x ∈ F.mixedTeam R

theorem MixedPair.three_blues (p : F.MixedPair R z a Z) : (F.mixedBlues R a).card = 3 := by
  have eq : F.mixedBlues R a =
      ((F.mixedTeam R).erase Z).image (fun i => F.mate i a) := by
    ext x
    constructor
    · intro hx
      obtain ⟨blue, mixed⟩ := mem_filter.mp hx
      have out := mem_compl.mp blue
      exact mem_image.mpr ⟨_, mem_erase.mpr ⟨p.reverse.other out, mixed⟩,
        colour_edge (fun e => out (e ▸ p.red))⟩
    intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨ne, mixed⟩ := mem_erase.mp hi
    exact mem_filter.mpr ⟨mem_compl.mpr (fun h => ne ((p.reverse.red_cross mixed).mp h)),
      by rw [F.mate_colour]; exact mixed⟩
  rw [eq, card_image_of_injOn (F.colour_mate_inj a).injOn,
    card_erase_of_mem p.mixed, p.shape.mixed]

/-- Any mixed edge from a to a point labelled Z can be completed. -/
theorem MixedPair.from_mixed (p : F.MixedPair R z a Z) (nv : Fintype.card V = 16)
    (label : F.BlueLabel R u Z) (au : F.colour a u ∈ F.mixedTeam R) :
    F.InsideChoice R z a := by
  let G := F.colour z u
  let H := F.colour a u
  let A := if G ∈ F.mixedTeam R then F.ends Rᶜ G else {F.mate G a}
  have small : A.card ≤ 2 := by
    unfold A
    split
    · rename_i hm
      exact (p.shape.two_blue nv hm).le
    · rw [card_singleton]; decide
  let X := (F.mixedBlues R a).erase u
  have size : X.card = 2 := by
    have mem : u ∈ F.mixedBlues R a := mem_filter.mpr ⟨mem_compl.mpr label.blue, au⟩
    unfold X
    rw [card_erase_of_mem mem, p.three_blues]
  let bad := insert (F.mate H z) (X ∪ A)
  have few : bad.card ≤ 5 := by
    have := card_union_le X A
    have bound : bad.card ≤ (X ∪ A).card + 1 := card_insert_le _ _
    omega
  have pool : (Rᶜ \ F.ends Rᶜ Z).card = 6 := by
    rw [card_sdiff_of_subset (show F.ends Rᶜ Z ⊆ Rᶜ from filter_subset _ _),
      card_compl, nv, p.shape.size, p.shape.two_blue nv p.mixed]
  obtain ⟨v, hv⟩ := sdiff_nonempty.mpr (show ¬ Rᶜ \ F.ends Rᶜ Z ⊆ bad from
    fun sub => by have := card_le_card sub; omega)
  obtain ⟨hv, safe⟩ := mem_sdiff.mp hv
  obtain ⟨blue, out⟩ := mem_sdiff.mp hv
  have vb := mem_compl.mp blue
  obtain ⟨L, vl⟩ := p.shape.blue_label nv vb
  have ne : L ≠ Z := fun e => out (e ▸ vl.2)
  have vx : v ∉ X := fun h => safe (mem_insert_of_mem (mem_union.mpr (Or.inl h)))
  have va : v ∉ A := fun h => safe (mem_insert_of_mem (mem_union.mpr (Or.inr h)))
  have av := across_colour (F := F) p.shape.size p.red vb (by
    intro mixed
    exact vx (mem_erase.mpr ⟨fun e => out (e.symm ▸ label.2), mem_filter.mpr ⟨blue, mixed⟩⟩))
  have diag : G ≠ F.colour a v := by
    intro e
    by_cases hm : G ∈ F.mixedTeam R
    · exact mixed_ne_across hm av e
    apply va
    unfold A
    rw [ite_eq_right hm, mem_singleton]
    exact ((F.edge G a v (fun e => vb (e ▸ p.red))).mp e.symm).symm
  have other : F.colour z v ≠ H := by
    intro e
    exact safe (mem_insert.mpr (Or.inl ((F.edge H z v (fun f => vb (f ▸ p.root))).mp e).symm))
  have avoid : G ≠ L := by
    rintro rfl
    exact va (by unfold A; rw [ite_eq_left vl.1]; exact vl.2)
  exact p.choose nv vl label ne av au diag other
    (Or.inl ⟨Or.inr rfl, p.other vb, avoid⟩)

/-- If the direct construction fails, both points labelled Z have
a regular crossing colour at a and a mixed colour at the root. -/
theorem MixedPair.remaining (p : F.MixedPair R z a Z) (nv : Fintype.card V = 16)
    (none : ¬ F.InsideChoice R z a) (label : F.BlueLabel R u Z) :
    F.colour a u ∈ F.acrossTeam R ∧ F.colour z u ∈ F.mixedTeam R := by
  have au := across_colour p.shape.size p.red label.blue
    (fun mixed => none (p.from_mixed nv label mixed))
  refine ⟨au, ?_⟩
  by_contra reg
  have zu := across_colour p.shape.size p.root label.blue reg
  have more : ¬ F.mixedBlues R a ⊆ {F.mate (F.colour a u) z} := by
    intro sub
    have bound := card_le_card sub
    rw [p.three_blues, card_singleton] at bound
    omega
  obtain ⟨v, hv⟩ := sdiff_nonempty.mpr more
  obtain ⟨hv, avoid⟩ := mem_sdiff.mp hv
  obtain ⟨blue, mixed⟩ := mem_filter.mp hv
  have vb := mem_compl.mp blue
  obtain ⟨L, vl⟩ := p.shape.blue_label nv vb
  have ne : Z ≠ L := fun e => none (p.from_mixed nv (e.symm ▸ vl) mixed)
  have diag : F.colour z v ≠ F.colour a u := fun e => avoid (mem_singleton.mpr
    ((F.edge _ z v (fun f => vb (f ▸ p.root))).mp e).symm)
  exact none (p.choose nv label vl ne au mixed diag (mixed_ne_across mixed zu).symm
    (Or.inl ⟨Or.inl rfl, (mixed_ne_across vl.1 zu).symm, p.other vb⟩))

/-- In a failed normal choice, the only possible obstruction left
after avoiding the two specified colours is an opposite-edge equality. -/
theorem MixedPair.obstruction (p : F.MixedPair R z a Z) (nv : Fintype.card V = 16)
    (none : ¬ F.InsideChoice R z a) (label : F.BlueLabel R u Z) (other : F.BlueLabel R v D)
    (diff : Z ≠ D) (mixed : F.colour a v ∈ F.mixedTeam R)
    (safe : F.colour z u ≠ D) (distinct : F.colour z u ≠ F.colour a v) :
    F.colour z v = F.colour a u := by
  by_contra diag
  exact none (p.choose nv label other diff (p.remaining nv none label).1 mixed diag distinct
    (Or.inl ⟨Or.inl rfl, safe, p.other other.blue⟩))

end WildFour.Factorization
