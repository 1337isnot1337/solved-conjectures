import WildTeamsPure

/-!
# The exceptional internal label

With six internal colours and four mixed colours, each point has
exactly one internal mate in a mixed colour. A blue point has label i
when it is one of the two blue endpoints of that internal edge.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
  {R : Finset V} {z a b c x y : V} {Z B D i : C}

structure MixedPair (F : Factorization V C) (R : Finset V) (z a : V) (Z : C) : Prop where
  shape : F.FourMixed R 2
  root : z ∈ R
  red : a ∈ R
  ne : z ≠ a
  mixed : Z ∈ F.mixedTeam R
  edge : F.colour z a = Z

theorem MixedPair.za (p : F.MixedPair R z a Z) : F.mate Z z = a :=
  (F.edge _ _ _ p.ne).mp p.edge

theorem MixedPair.az (p : F.MixedPair R z a Z) : F.mate Z a = z := by
  rw [← p.za, F.invol]

theorem MixedPair.reverse (p : F.MixedPair R z a Z) : F.MixedPair R a z Z :=
  ⟨p.shape, p.red, p.root, p.ne.symm, p.mixed, (F.symm _ _).trans p.edge⟩

variable [DecidableEq C]

theorem FourMixed.internal_label (h : F.FourMixed R 2) (hx : x ∈ R) :
    ∃ Z ∈ F.mixedTeam R, F.mate Z x ∈ R := by
  have one : ((F.mixedTeam R).filter (fun i => F.mate i x ∈ R)).card = 1 :=
    h.internal_degree hx
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((F.mixedTeam R).filter
    (fun i => F.mate i x ∈ R)).card by omega)
  exact ⟨i, mem_filter.mp hi⟩

theorem FourMixed.internal_unique (h : F.FourMixed R 2) (hx : x ∈ R)
    (hi : i ∈ F.mixedTeam R) (inside : F.mate i x ∈ R) (hz : Z ∈ F.mixedTeam R)
    (label : F.mate Z x ∈ R) : i = Z := by
  have one : ((F.mixedTeam R).filter (fun i => F.mate i x ∈ R)).card = 1 :=
    h.internal_degree hx
  exact card_le_one.mp one.le _ (mem_filter.mpr ⟨hi, inside⟩) _ (mem_filter.mpr ⟨hz, label⟩)

theorem FourMixed.red_pair (h : F.FourMixed R 2) (hz : z ∈ R) :
    ∃ a Z, F.MixedPair R z a Z := by
  obtain ⟨Z, hi, ha⟩ := h.internal_label hz
  exact ⟨F.mate Z z, Z, h, hz, ha, (F.ne Z z).symm, hi, F.mate_colour Z z⟩

theorem MixedPair.red_cross (p : F.MixedPair R z a Z) (hi : i ∈ F.mixedTeam R) :
    F.mate i z ∈ R ↔ i = Z := by
  have inside : F.mate Z z ∈ R := by rw [p.za]; exact p.red
  exact ⟨fun hm => p.shape.internal_unique p.root hi hm p.mixed inside, fun e => e.symm ▸ inside⟩

omit [DecidableEq C] in
theorem MixedPair.other (p : F.MixedPair R z a Z) (blue : y ∉ R) : F.colour z y ≠ Z := by
  intro eq
  have bad := (F.edge _ z y (fun e => blue (e ▸ p.root))).mp eq
  rw [p.za] at bad
  exact blue (bad ▸ p.red)

variable [Fintype V]

def BlueLabel (F : Factorization V C) (R : Finset V) (y : V) (i : C) : Prop :=
  i ∈ F.mixedTeam R ∧ y ∈ F.ends Rᶜ i

omit [DecidableEq C] in
theorem BlueLabel.blue (l : F.BlueLabel R y i) : y ∉ R := mem_compl.mp (mem_filter.mp l.2).1

omit [DecidableEq C] in
theorem BlueLabel.edge (l : F.BlueLabel R y i) (hx : x ∈ R) : F.colour x y ≠ i := by
  intro eq
  have bad := (F.edge i y x (fun e => l.blue (e.symm ▸ hx))).mp ((F.symm y x).trans eq)
  have hm := (mem_filter.mp l.2).2
  rw [bad] at hm
  exact mem_compl.mp hm hx

omit [DecidableEq C] in
theorem FourMixed.two_blue (h : F.FourMixed R 2) (nv : Fintype.card V = 16)
    (hi : i ∈ F.mixedTeam R) : (F.ends Rᶜ i).card = 2 :=
  (F.team_ends_compl nv h.size i).trans (h.number i hi)

theorem FourMixed.blue_label (h : F.FourMixed R 2) (nv : Fintype.card V = 16)
    (hy : y ∉ R) : ∃ i, F.BlueLabel R y i := by
  obtain ⟨i, hi, inside⟩ := (h.flip nv).internal_label (mem_compl.mpr hy)
  rw [(F.team_swap nv h.size).2.2] at hi
  exact ⟨i, hi, mem_filter.mpr ⟨mem_compl.mpr hy, inside⟩⟩

theorem BlueLabel.unique (l : F.BlueLabel R y i) (nv : Fintype.card V = 16)
    (h : F.FourMixed R 2) (l' : F.BlueLabel R y Z) : i = Z := by
  have swap := (F.team_swap nv h.size).2.2
  exact (h.flip nv).internal_unique (mem_filter.mp l.2).1
    (by rw [swap]; exact l.1) (mem_filter.mp l.2).2
    (by rw [swap]; exact l'.1) (mem_filter.mp l'.2).2

theorem BlueLabel.cross (l : F.BlueLabel R y Z) (nv : Fintype.card V = 16)
    (h : F.FourMixed R 2) (hi : i ∈ F.mixedTeam R) : F.mate i y ∈ R ↔ i ≠ Z := by
  constructor
  · rintro inside rfl
    exact mem_compl.mp (mem_filter.mp l.2).2 inside
  intro ne
  by_contra out
  exact ne (BlueLabel.unique ⟨hi, mem_filter.mpr ⟨mem_compl.mpr l.blue, mem_compl.mpr out⟩⟩ nv h l)

theorem BlueLabel.join (l : F.BlueLabel R b B) (m : F.BlueLabel R c D)
    (nv : Fintype.card V = 16) (h : F.FourMixed R 2) (ne : B ≠ D) :
    b ≠ c ∧ F.colour b c ∈ F.insideTeam R := by
  have bc : b ≠ c := fun e => ne (l.unique nv h (e.symm ▸ m))
  refine ⟨bc, ?_⟩
  rw [← (F.team_swap nv h.size).2.1]
  refine inside_colour (mem_compl.mpr l.blue) (mem_compl.mpr m.blue) bc ?_
  rw [(F.team_swap nv h.size).2.2]
  intro mixed
  have lb : F.colour b c = B := by
    by_contra bad
    have wrong := (l.cross nv h mixed).mpr bad
    rw [colour_edge bc] at wrong
    exact m.blue wrong
  have lc : F.colour b c = D := by
    by_contra bad
    have wrong := (m.cross nv h mixed).mpr bad
    rw [F.symm b c, colour_edge bc.symm] at wrong
    exact l.blue wrong
  exact ne (lb.symm.trans lc)

end WildFour.Factorization
