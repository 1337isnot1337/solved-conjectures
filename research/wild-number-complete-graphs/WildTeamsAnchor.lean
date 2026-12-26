import WildTeamsCounts

/-!
# Choosing the first triple with seven crossing colours

Each point has a unique crossing mate of mixed colour. Its label
is the colour of that edge. We choose two possible red points for
the triple and show a suitable pair of blue points always exists.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
  {R : Finset V} {i : C} {x y : V}

theorem inside_mate (sz : R.card = 8) (hi : i ∈ F.insideTeam R) (hx : x ∈ R) :
    F.mate i x ∈ R := by
  have eq : F.ends R i = R := eq_of_subset_of_card_le (filter_subset _ _)
    (by rw [sz, F.mem_insideTeam.mp hi])
  exact (mem_filter.mp (show x ∈ F.ends R i by rw [eq]; exact hx)).2

theorem across_mate (hi : i ∈ F.acrossTeam R) (hx : x ∈ R) : F.mate i x ∉ R := by
  intro hm
  have pos : 0 < (F.ends R i).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hm⟩⟩
  exact (F.mem_acrossTeam.mp hi).not_gt pos

theorem inside_colour (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y)
    (reg : F.colour x y ∉ F.mixedTeam R) : F.colour x y ∈ F.insideTeam R := by
  apply F.mem_insideTeam.mpr
  by_contra out
  apply reg
  refine F.mem_mixedTeam.mpr ⟨?_, out⟩
  exact (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, by rw [(F.edge _ x y ne).mp rfl]; exact hy⟩⟩).ne'

theorem across_colour (sz : R.card = 8) (hx : x ∈ R) (hy : y ∉ R)
    (reg : F.colour x y ∉ F.mixedTeam R) : F.colour x y ∈ F.acrossTeam R := by
  apply F.mem_acrossTeam.mpr
  by_contra out
  apply reg
  refine F.mem_mixedTeam.mpr ⟨out, ?_⟩
  intro eq
  have hm := inside_mate sz (F.mem_insideTeam.mpr eq) hx
  rw [(F.edge _ x y (fun e => hy (e ▸ hx))).mp rfl] at hm
  exact hy hm

variable [DecidableEq C]

theorem FourMixed.internal_degree {k : ℕ} (h : F.FourMixed R k) (hx : x ∈ R) :
    ((F.mixedTeam R).filter (fun i => F.mate i x ∈ R)).card = if k = 6 then 3 else 1 := by
  have sub : F.insideTeam R ⊆ Eleven.hit F R x :=
    fun _ hi => Eleven.mem_hit.mpr (inside_mate h.size hi hx)
  have eq : (F.mixedTeam R).filter (fun i => F.mate i x ∈ R) =
      Eleven.hit F R x \ F.insideTeam R := by
    ext i
    rw [mem_filter, mem_sdiff, Eleven.mem_hit, F.mem_mixedTeam, F.mem_insideTeam]
    exact ⟨fun hh => ⟨hh.2, hh.1.2⟩, fun hh =>
      ⟨⟨fun e => across_mate (F.mem_acrossTeam.mpr e) hx hh.1, hh.2⟩, hh.1⟩⟩
  rw [eq, card_sdiff_of_subset sub, Eleven.hit_card F hx, h.size, h.inside]
  split <;> rfl

theorem FourMixed.label (h : F.FourMixed R 6) (hx : x ∈ R) :
    ∃ Z ∈ F.mixedTeam R, F.mate Z x ∉ R ∧ ∀ i ∈ F.mixedTeam R, i ≠ Z → F.mate i x ∈ R := by
  have degree := h.internal_degree hx
  have total := card_filter_add_card_filter_not (s := F.mixedTeam R) (fun i => F.mate i x ∈ R)
  rw [degree, h.mixed] at total
  obtain ⟨Z, eq⟩ := card_eq_one.mp (show
    ((F.mixedTeam R).filter (fun i => F.mate i x ∉ R)).card = 1 by simp at total; omega)
  have hz := mem_filter.mp (show Z ∈ (F.mixedTeam R).filter (fun i => F.mate i x ∉ R)
    by rw [eq]; exact mem_singleton_self _)
  refine ⟨Z, hz.1, hz.2, ?_⟩
  intro i hi ne
  by_contra out
  have mem : i ∈ (F.mixedTeam R).filter (fun i => F.mate i x ∉ R) := mem_filter.mpr ⟨hi, out⟩
  rw [eq] at mem
  exact ne (mem_singleton.mp mem)

theorem FourMixed.other_cross (h : F.FourMixed R 6) (hx : x ∈ R)
    (hi : i ∈ F.mixedTeam R) (out : F.mate i x ∉ R)
    (hy : y ∉ R) (ne : F.mate i x ≠ y) : F.colour x y ∈ F.acrossTeam R := by
  obtain ⟨Z, _, _, unique⟩ := h.label hx
  have eq : i = Z := by_contra fun n => out (unique i hi n)
  refine across_colour h.size hx hy ?_
  intro mixed
  have diff : F.colour x y ≠ Z := fun e => ne
    ((F.edge i x y (fun e' => hy (e' ▸ hx))).mp (e.trans eq.symm))
  have wrong := unique _ mixed diff
  rw [(F.edge _ x y (fun e => hy (e ▸ hx))).mp rfl] at wrong
  exact hy wrong


/-- The singleton and the first triple. The exposed colour is that
of ab. Opposite edges have distinct colours. -/
structure TeamQuartet (F : Factorization V C) (R : Finset V) (z a b c : V) : Prop where
  root : z ∈ R
  red : a ∈ R
  blue : b ∉ R
  last : c ∉ R
  red_ne : z ≠ a
  blue_ne : b ≠ c
  za : F.colour z a ∈ F.mixedTeam R
  bc : F.colour b c ∈ F.insideTeam R
  ab : F.colour a b ∈ F.acrossTeam R
  diag : F.colour z c ≠ F.colour a b
  other : F.colour z b ≠ F.colour a c

structure AcrossAnchor (F : Factorization V C) (R : Finset V) (z a b c : V) : Prop
    extends F.TeamQuartet R z a b c where
  zb : F.colour z b ∈ F.mixedTeam R
  zc : F.colour z c ∈ F.acrossTeam R
  ac : F.colour a c ∈ F.acrossTeam R
  diff : F.mate (F.colour z b) a ∈ R
  avoid : F.mate (F.colour z b) c ∉ R

variable {z a b c : V} {Z : C}

private theorem mixed_mates (h : F.FourMixed R 6) (hz : Z ∈ F.mixedTeam R) (x : V) :
    (((F.mixedTeam R).erase Z).image (fun i => F.mate i x)).card = 3 := by
  rw [card_image_of_injOn (F.colour_mate_inj x).injOn, card_erase_of_mem hz, h.mixed]

private theorem first_choices (h : F.FourMixed R 6) (root : z ∈ R)
    (hz : Z ∈ F.mixedTeam R) (out : F.mate Z z ∉ R)
    (unique : ∀ i ∈ F.mixedTeam R, i ≠ Z → F.mate i z ∈ R) :
    ∃ S : Finset V, 2 ≤ S.card ∧ ∀ a ∈ S, a ∈ R ∧ z ≠ a ∧
      F.colour z a ∈ F.mixedTeam R ∧ F.mate Z a ∈ R := by
  let X := ((F.mixedTeam R).erase Z).image (fun i => F.mate i z)
  have inc : X ∪ F.ends R Z ⊆ R.erase z := by
    apply union_subset
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨ne, hm⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨F.ne i z, unique i hm ne⟩
    exact subset_erase.mpr ⟨filter_subset _ _, fun he => out (mem_filter.mp he).2⟩
  have bound := card_le_card inc
  rw [card_erase_of_mem root, h.size] at bound
  have total := card_union_add_card_inter X (F.ends R Z)
  have size : X.card = 3 := mixed_mates h hz z
  rw [size, h.number Z hz] at total
  refine ⟨X ∩ F.ends R Z, by omega, ?_⟩
  intro a ha
  obtain ⟨ax, ae⟩ := mem_inter.mp ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ax
  exact ⟨(mem_filter.mp ae).1, (F.ne _ _).symm, by rw [F.mate_colour]; exact (mem_erase.mp hi).2,
    (mem_filter.mp ae).2⟩

variable [Fintype V]

private theorem last_choice (nv : Fintype.card V = 16) (h : F.FourMixed R 6)
    (root : z ∈ R) (hz : Z ∈ F.mixedTeam R) (out : F.mate Z z ∉ R)
    (ha : a ∈ R) (ne : z ≠ a) (za : F.colour z a ∈ F.mixedTeam R) (diff : F.mate Z a ∈ R) :
    ∃ c, F.AcrossAnchor R z a (F.mate Z z) c := by
  let b := F.mate Z z
  let K := F.colour a b
  have back : F.mate Z b = z := F.invol _ _
  obtain ⟨A, mixed, aout, _⟩ := h.label ha
  let bad := ((F.mixedTeam R).erase Z).image (fun i => F.mate i b)
  let remove := insert (F.mate A a) (insert (F.mate K z) bad)
  have few : remove.card ≤ 5 := by
    have size : bad.card = 3 := mixed_mates h hz b
    have le := card_insert_le (F.mate K z) bad
    have le' := card_insert_le (F.mate A a) (insert (F.mate K z) bad)
    unfold remove
    omega
  have enough : (F.ends Rᶜ Z).card = 6 := (F.team_ends_compl nv h.size Z).trans (h.number _ hz)
  obtain ⟨c, hc⟩ := sdiff_nonempty.mpr (show ¬F.ends Rᶜ Z ⊆ remove from
    fun sub => by have := card_le_card sub; omega)
  obtain ⟨hc, avoid⟩ := mem_sdiff.mp hc
  obtain ⟨blue, safe⟩ := mem_filter.mp hc
  have last := mem_compl.mp blue
  have bb : b ∉ R := out
  have bc : b ≠ c := by
    intro eq
    have eq' : F.mate Z c = z := eq ▸ back
    exact mem_compl.mp safe (eq'.symm ▸ root)
  have inside : F.colour b c ∈ F.insideTeam R := by
    obtain ⟨_, same, mixedSame⟩ := F.team_swap nv h.size
    rw [← same]
    refine inside_colour (mem_compl.mpr bb) blue bc ?_
    rw [mixedSame]
    intro m
    have edge := (F.edge _ b c bc).mp (rfl : F.colour b c = F.colour b c)
    have n : F.colour b c ≠ Z := by
      intro eq
      rw [eq, back] at edge
      exact last (edge ▸ root)
    exact avoid (mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨_, mem_erase.mpr ⟨n, m⟩, edge⟩)))
  have ab : K ∈ F.acrossTeam R := by
    obtain ⟨same, _, mixedSame⟩ := F.team_swap nv h.size
    unfold K
    rw [← same, F.symm a b]
    exact (h.flip nv).other_cross (mem_compl.mpr bb) (by rw [mixedSame]; exact hz)
      (by rw [back]; simp [root]) (by simp [ha]) (back ▸ ne)
  have ac : F.colour a c ∈ F.acrossTeam R := h.other_cross ha mixed aout last
    (fun eq => avoid (mem_insert.mpr (Or.inl eq.symm)))
  have zc := h.other_cross root hz out last bc
  have diag : F.colour z c ≠ K := fun eq => avoid (mem_insert_of_mem
    (mem_insert.mpr (Or.inl ((F.edge _ z c (fun e => last (e ▸ root))).mp eq).symm)))
  have zb : F.colour z b = Z := F.mate_colour _ _
  have other : F.colour z b ≠ F.colour a c := by
    rw [zb]
    intro eq
    exact (F.mem_mixedTeam.mp hz).1 (F.mem_acrossTeam.mp (eq.symm ▸ ac))
  exact ⟨c, ⟨⟨root, ha, bb, last, ne, bc, za, inside, ab, diag, other⟩,
    zb.symm ▸ hz, zc, ac, zb.symm ▸ diff, zb.symm ▸ mem_compl.mp safe⟩⟩

/-- At least two distinct choices of the red point in the first triple. -/
theorem across_anchors (nv : Fintype.card V = 16) (h : F.FourMixed R 6) (root : z ∈ R) :
    ∃ b a a' c c', a ≠ a' ∧ F.AcrossAnchor R z a b c ∧ F.AcrossAnchor R z a' b c' := by
  obtain ⟨Z, hz, out, unique⟩ := h.label root
  obtain ⟨S, many, valid⟩ := first_choices h root hz out unique
  obtain ⟨D, sub, two⟩ := exists_subset_card_eq many
  obtain ⟨a, a', ne, pair⟩ := card_eq_two.mp two
  rw [pair] at sub
  obtain ⟨ha, za, m, diff⟩ := valid a (sub (by simp))
  obtain ⟨ha', za', m', diff'⟩ := valid a' (sub (by simp))
  obtain ⟨c, hc⟩ := last_choice nv h root hz out ha za m diff
  obtain ⟨c', hc'⟩ := last_choice nv h root hz out ha' za' m' diff'
  exact ⟨_, a, a', c, c', ne, hc, hc'⟩

end WildFour.Factorization
