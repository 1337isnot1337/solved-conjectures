import WildTeamsPure

/-!
# Seven crossing colours

Charge the mixed colours according to the quartet and crossing masks,
then combine the two choices of the first red point. The finite table
and the earlier result for at most three mixed colours remain hypotheses.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {R : Finset V} {z a b c : V} {L : Finset (Finset (Finset V))}

private theorem FourMixed.unique_cross (h : F.FourMixed R 6) {x : V} (hx : x ∈ R)
    {Z : C} (mixed : Z ∈ F.mixedTeam R) (out : F.mate Z x ∉ R)
    {i : C} (hi : i ∈ F.mixedTeam R) : F.mate i x ∈ R ↔ i ≠ Z := by
  obtain ⟨A, _, _, unique⟩ := h.label hx
  have eq : Z = A := by_contra fun ne => out (unique Z mixed ne)
  exact ⟨fun inside e => out (e ▸ inside), fun ne => unique i hi (eq ▸ ne)⟩

variable [Fintype V]

/-- The exceptional labels Z and A and the colour E of za are distinct.
They save at least 80, 18 and 80 respectively from the allowance of 168
per mixed colour. -/
theorem AcrossAnchor.mixed_total (q : F.AcrossAnchor R z a b c) (nv : Fintype.card V = 16)
    (h : F.FourMixed R 6) (t : F.TeamTable R z a b c L) :
    (∑ i ∈ F.mixedTeam R, F.newLoss z L (F.colour a b) i) ≤ 494 := by
  obtain ⟨A, mixed, out, _⟩ := h.label q.red
  have A_Z : A ≠ F.colour z b := fun e => out (e.symm ▸ q.diff)
  have Zb : F.mate (F.colour z b) z = b :=
    colour_edge (fun e => q.blue (e ▸ q.root))
  have Bz : F.mate (F.colour z b) b = z := by
    rw [F.symm z b]
    exact colour_edge (fun e => q.blue (e.symm ▸ q.root))
  have Zout : F.mate (F.colour z b) z ∉ R := Zb.symm ▸ q.blue
  have E_Z : F.colour z a ≠ F.colour z b :=
    (h.unique_cross q.root q.zb Zout q.za).mp (by rw [colour_edge q.red_ne]; exact q.red)
  have E_A : F.colour z a ≠ A := by
    apply (h.unique_cross q.red mixed out q.za).mp
    rw [F.symm z a, colour_edge q.red_ne.symm]
    exact q.root
  have blue {i : C} (hi : i ∈ F.mixedTeam R) :
      F.mate i b ∈ R ↔ i = F.colour z b := by
    have swap := (F.team_swap nv h.size).2.2
    have iff := (h.flip nv).unique_cross (mem_compl.mpr q.blue)
      (Z := F.colour z b) (by rw [swap]; exact q.zb)
      (by rw [Bz]; simp [q.root]) (i := i) (by rw [swap]; exact hi)
    simpa only [mem_compl, not_not, ne_eq] using not_congr iff
  have step (i : C) (hi : i ∈ F.mixedTeam R) :
      F.newLoss z L (F.colour a b) i + (if i = F.colour z b then 80 else 0) +
        (if i = F.colour z a then 80 else 0) + (if i = A then 18 else 0) ≤ 168 := by
    have cost := t.cost i (mixed_ne_across hi q.ab)
    simp only [quartetMask, crossingMask, h.number i hi,
      mixed_ne_across hi q.ab, mixed_ne_across hi q.ac, mixed_ne_across hi q.zc,
      mixed_ne_inside hi q.bc, h.unique_cross q.root q.zb Zout hi,
      h.unique_cross q.red mixed out hi, blue hi, ite_false] at cost
    by_cases zz : i = F.colour z b
    · subst i
      simp [E_Z.symm, A_Z.symm, q.avoid, teamCap] at cost ⊢
      omega
    by_cases ee : i = F.colour z a
    · subst i
      by_cases cross : F.mate (F.colour z a) c ∈ R <;>
        simp [E_Z, E_A, cross, teamCap] at cost ⊢ <;> omega
    by_cases aa : i = A
    · subst i
      by_cases cross : F.mate A c ∈ R <;> simp [E_A.symm, A_Z, cross, teamCap] at cost ⊢ <;> omega
    by_cases cross : F.mate i c ∈ R <;> simp [zz, ee, aa, cross, teamCap] at cost ⊢ <;> omega
  have total := sum_le_sum step
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, h.mixed,
    sum_ite_eq', ite_eq_left q.zb, ite_eq_left q.za, ite_eq_left mixed] at total
  omega

/-- A count of distinct surviving partitions for one root. -/
def ManyLayouts (F : Factorization V C) (z : V) (n : ℕ) : Prop :=
  ∃ D : Finset (Finset (Finset V)), n ≤ D.card ∧ ∀ P ∈ D, F.Surviving z P

omit [Fintype C] [DecidableEq C] in
theorem ManyLayouts.winning {n : ℕ} (h : F.ManyLayouts z n)
    (nv : Fintype.card V = 16) (pos : 0 < n) : F.Winning z := by
  obtain ⟨D, size, good⟩ := h
  obtain ⟨P, hp⟩ := card_pos.mp (pos.trans_le size)
  exact F.winning_of_surviving nv (good P hp)

/-- Prior theorem for at most three mixed colours in a balanced split. -/
def FewMixedWins (F : Factorization V C) : Prop :=
  ∀ R : Finset V, R.card = 8 → (F.mixedTeam R).card ≤ 3 → ∀ z, F.Winning z

theorem AcrossAnchor.survivors (q : F.AcrossAnchor R z a b c) (nv : Fintype.card V = 16)
    (h : F.FourMixed R 6) (t : F.TeamTable R z a b c L) :
    ∃ D ⊆ L, 22 ≤ D.card ∧ ∀ P ∈ D, F.Surviving z P := by
  have inside := q.toTeamQuartet.inside_total h.size t
  have across := q.toTeamQuartet.across_total nv h.size t
  have mixed := q.mixed_total nv h t
  have other : F.colour z b ∉ F.acrossTeam R :=
    fun eq => mixed_ne_across q.zb eq rfl
  rw [h.inside, ite_eq_left rfl] at inside
  rw [h.across, ite_eq_left rfl, ite_eq_right other, ite_eq_left q.zc, ite_eq_left q.ac] at across
  apply t.survivors
  rw [F.team_sum R]
  omega

omit [DecidableEq C] [Fintype V] in
private theorem layout_distinct {a' c' : V} (q : F.AcrossAnchor R z a b c)
    (q' : F.AcrossAnchor R z a' b c') (ne : a ≠ a') {P : Finset (Finset V)}
    (p : TeamLayout R z a b c P) (p' : TeamLayout R z a' b c' P) : False := by
  have inc : ({a,b,c} : Finset V) ≠ {a',b,c'} := by
    intro eq
    have mem : a ∈ ({a',b,c'} : Finset V) := eq ▸ (show a ∈ ({a,b,c} : Finset V) by simp)
    have ab : a ≠ b := fun e => q.blue (e ▸ q.red)
    have ac : a ≠ c' := fun e => q'.last (e ▸ q.red)
    simp [ne, ab, ac] at mem
  exact disjoint_left.mp (p.1.separate _ p.2.1 _ p'.2.1 inc) (show b ∈ ({a,b,c} : Finset V) by simp) (by simp)

private theorem four_mixed_red (nv : Fintype.card V = 16) (tables : F.TeamTables 6)
    (h : F.FourMixed R 6) (root : z ∈ R) : F.ManyLayouts z 44 := by
  obtain ⟨b, a, a', c, c', ne, q, q'⟩ := across_anchors nv h root
  obtain ⟨L, t⟩ := tables R h _ _ _ _ q.toTeamQuartet
  obtain ⟨L', t'⟩ := tables R h _ _ _ _ q'.toTeamQuartet
  obtain ⟨D, sub, size, good⟩ := q.survivors nv h t
  obtain ⟨D', sub', size', good'⟩ := q'.survivors nv h t'
  have dis : Disjoint D D' := disjoint_left.mpr fun P hp hp' =>
    layout_distinct q q' ne (t.layout P (sub hp)) (t'.layout P (sub' hp'))
  refine ⟨D ∪ D', by rw [card_union_of_disjoint dis]; omega, ?_⟩
  intro P hp
  exact (mem_union.mp hp).elim (good P) (good' P)

/-- In the four-exception case there are at least 44 distinct
surviving partitions for each prescribed root. -/
theorem seven_across_layouts (nv : Fintype.card V = 16) (tables : F.TeamTables 6)
    (h : F.FourMixed R 6) (z : V) : F.ManyLayouts z 44 := by
  by_cases hz : z ∈ R
  · exact four_mixed_red nv tables h hz
  exact four_mixed_red nv tables (h.flip nv) (mem_compl.mpr hz)

/-- Conditional seven-across theorem. The two inputs are the earlier
three-exception theorem and the finite overlap calculation. -/
theorem seven_across (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (prior : F.FewMixedWins) (tables : F.TeamTables 6) (sz : R.card = 8)
    (many : 7 ≤ (F.acrossTeam R).card) (z : V) : F.Winning z := by
  rcases F.team_cases nc sz (Or.inl many) with few | h | h
  · exact prior R sz few z
  · exact (seven_across_layouts nv tables h z).winning nv (by decide)
  · have low : (F.acrossTeam R).card = 5 := h.across
    omega

end WildFour.Factorization
