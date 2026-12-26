import WildTeamsFallback

/-!
# Charges with six internal colours

In the normal case the extra charge of 166 for ac is also safe when
the colour of ac equals the other blue label. A single bound therefore
handles both possibilities. The fallback is counted separately.
-/

namespace WildFour.Factorization
open Finset

/-- Indicators for the colour of za, the two blue labels, and the
colours of ac, zb and zc. Each mixed appearance at the root saves at
least the 60 units needed for the crossing-colour count. -/
private theorem normal_charge : ∀ z b d h x y : Bool,
    ¬ (b ∧ d) → (z → b ∨ d) → (h → ¬ z ∧ ¬ d) →
    (x ∨ y → ¬ z ∧ ¬ b ∧ ¬ d ∧ ¬ h ∧ ¬ (x ∧ y)) →
    teamCap 1 ((if z then 3 else 0) + (if h then 10 else 0) +
      (if x then 5 else 0) + (if y then 9 else 0))
      ((if z then 0 else 3) + (if b then 0 else 4) + (if d then 0 else 8)) +
      (if z then 128 else 0) + (if b then 90 else 0) + (if d then 90 else 0) +
      (if x then 60 else 0) + (if y then 60 else 0) ≤ 218 + (if h then 166 else 0) := by
  intro z b
  cases z <;> cases b <;> decide +kernel

private theorem fallback_charge : ∀ z b d : Bool, ¬ (b ∧ d) → (z → ¬ b ∧ ¬ d) →
    teamCap 1 ((if z then 3 else 0) + (if b then 10 else 0))
      ((if z then 0 else 3) + (if b then 0 else 4) + (if d then 0 else 8)) +
      (if z then 74 else 0) + (if d then 90 else 0) ≤ 218 + (if b then 26 else 0) := by
  decide +kernel

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype V]
  {F : Factorization V C} {R : Finset V} {z a b c : V} {B D i : C}
  {L : Finset (Finset (Finset V))}

private theorem InsideAnchor.mixed_cost (q : F.InsideAnchor R z a b c B D)
    (nv : Fintype.card V = 16) (h : F.FourMixed R 2) (t : F.TeamTable R z a b c L)
    (hi : i ∈ F.mixedTeam R) :
    F.newLoss z L (F.colour a b) i ≤ teamCap 1
      ((if i = F.colour z a then 3 else 0) + (if i = F.colour a c then 10 else 0) +
        (if i = F.colour z b then 5 else 0) + (if i = F.colour z c then 9 else 0))
      ((if i = F.colour z a then 0 else 3) + (if i = B then 0 else 4) + (if i = D then 0 else 8)) := by
  have p : F.MixedPair R z a (F.colour z a) := ⟨h, q.root, q.red, q.red_ne, q.za, rfl⟩
  have eq : (if i = F.colour z a then 0 else 1) +
      (if i = F.colour z a then 0 else 2) = if i = F.colour z a then 0 else 3 := by
    split <;> rfl
  have cost := t.cost i (mixed_ne_across hi q.ab)
  simp only [quartetMask, crossingMask, h.number i hi, mixed_ne_inside hi q.bc,
    mixed_ne_across hi q.ab, p.red_cross hi, p.reverse.red_cross hi,
    q.left.cross nv h hi, q.right.cross nv h hi, ne_eq, ite_not, ite_false, eq, Nat.add_zero] at cost
  exact cost

private theorem InsideAnchor.normal_step (q : F.InsideAnchor R z a b c B D)
    (nv : Fintype.card V = 16) (h : F.FourMixed R 2) (t : F.TeamTable R z a b c L)
    (normal : (B = F.colour z a ∨ D = F.colour z a) ∧ F.colour z b ≠ D ∧ F.colour z c ≠ B)
    (hi : i ∈ F.mixedTeam R) :
    F.newLoss z L (F.colour a b) i + (if i = F.colour z a then 128 else 0) +
      (if i = B then 90 else 0) + (if i = D then 90 else 0) +
      (if i = F.colour z b then 60 else 0) + (if i = F.colour z c then 60 else 0) ≤
        218 + (if i = F.colour a c then 166 else 0) := by
  have p : F.MixedPair R z a (F.colour z a) := ⟨h, q.root, q.red, q.red_ne, q.za, rfl⟩
  have bound := normal_charge (decide (i = F.colour z a)) (decide (i = B)) (decide (i = D))
    (decide (i = F.colour a c)) (decide (i = F.colour z b)) (decide (i = F.colour z c))
  simp only [decide_eq_true_eq] at bound
  have zb : z ≠ b := fun e => q.blue (e ▸ q.root)
  have zc : z ≠ c := fun e => q.last (e ▸ q.root)
  have ac : a ≠ c := fun e => q.last (e ▸ q.red)
  have diff : F.colour z b ≠ F.colour z c := fun e => q.blue_ne (F.colour_inj zb zc e)
  have diag : F.colour z c ≠ F.colour a c := by
    rw [F.symm z c, F.symm a c]
    exact fun e => q.red_ne (F.colour_inj zc.symm ac.symm e)
  have cost := q.mixed_cost nv h t hi
  have limit := bound (fun e => q.distinct (e.1.symm.trans e.2))
    (fun e => normal.1.imp (fun v => e.trans v.symm) (fun v => e.trans v.symm))
    (by rintro rfl; exact ⟨p.reverse.other q.last, q.right.edge q.red⟩)
    (by
      rintro (rfl | rfl)
      · exact ⟨p.other q.blue, q.left.edge q.root, normal.2.1, q.other, fun e => diff e.2⟩
      · exact ⟨p.other q.last, normal.2.2, q.right.edge q.root, diag, fun e => diff e.1.symm⟩)
  omega


private theorem InsideAnchor.fallback_step (q : F.InsideAnchor R z a b c B D)
    (nv : Fintype.card V = 16) (h : F.FourMixed R 2) (t : F.TeamTable R z a b c L)
    (fallback : B = F.colour a c ∧ B ≠ F.colour z a ∧ D ≠ F.colour z a ∧
      F.colour z b ∈ F.acrossTeam R ∧ F.colour z c ∈ F.acrossTeam R)
    (hi : i ∈ F.mixedTeam R) :
    F.newLoss z L (F.colour a b) i + (if i = F.colour z a then 74 else 0) +
      (if i = D then 90 else 0) ≤ 218 + (if i = B then 26 else 0) := by
  have bound := fallback_charge (decide (i = F.colour z a)) (decide (i = B)) (decide (i = D))
  simp only [decide_eq_true_eq] at bound
  have limit := bound (fun e => q.distinct (e.1.symm.trans e.2))
    (fun e => ⟨fun eq => fallback.2.1 (eq.symm.trans e),
      fun eq => fallback.2.2.1 (eq.symm.trans e)⟩)
  have cost := q.mixed_cost nv h t hi
  rw [← fallback.1, ite_eq_right (mixed_ne_across hi fallback.2.2.2.1),
    ite_eq_right (mixed_ne_across hi fallback.2.2.2.2), Nat.add_zero] at cost
  omega

/-- The common bound is 734 including the charges for root edges
in mixed colours. For the normal case the same argument gives 730. -/
theorem InsideAnchor.mixed_total (q : F.InsideAnchor R z a b c B D)
    (nv : Fintype.card V = 16) (h : F.FourMixed R 2) (t : F.TeamTable R z a b c L) :
    (∑ i ∈ F.mixedTeam R, F.newLoss z L (F.colour a b) i) +
      (if F.colour z b ∈ F.mixedTeam R then 60 else 0) +
      (if F.colour z c ∈ F.mixedTeam R then 60 else 0) ≤ 734 := by
  rcases q.cases with normal | fallback
  · have total := sum_le_sum (s := F.mixedTeam R) fun _ hi => q.normal_step nv h t normal hi
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, h.mixed, sum_ite_eq',
      ite_eq_left q.za, ite_eq_left q.left.1, ite_eq_left q.right.1, ite_eq_left q.ac] at total
    omega
  have total := sum_le_sum (s := F.mixedTeam R) fun _ hi => q.fallback_step nv h t fallback hi
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, h.mixed, sum_ite_eq',
    ite_eq_left q.za, ite_eq_left q.left.1, ite_eq_left q.right.1] at total
  rw [ite_eq_right (show F.colour z b ∉ F.mixedTeam R from
    fun e => mixed_ne_across e fallback.2.2.2.1 rfl),
    ite_eq_right (show F.colour z c ∉ F.mixedTeam R from
    fun e => mixed_ne_across e fallback.2.2.2.2 rfl)]
  omega

omit [Fintype V] in
private theorem root_charge (sz : R.card = 8) (hz : z ∈ R) (blue : b ∉ R) :
    (if F.colour z b ∈ F.mixedTeam R then 60 else 0) +
      (if F.colour z b ∈ F.acrossTeam R then 60 else 0) = 60 := by
  by_cases mixed : F.colour z b ∈ F.mixedTeam R
  · have reg : F.colour z b ∉ F.acrossTeam R := fun reg => mixed_ne_across mixed reg rfl
    rw [ite_eq_left mixed, ite_eq_right reg]
  rw [ite_eq_right mixed, ite_eq_left (across_colour sz hz blue mixed)]

theorem InsideAnchor.survivors (q : F.InsideAnchor R z a b c B D)
    (nv : Fintype.card V = 16) (h : F.FourMixed R 2) (t : F.TeamTable R z a b c L) :
    ∃ D ⊆ L, 26 ≤ D.card ∧ ∀ P ∈ D, F.Surviving z P := by
  have inside := q.toTeamQuartet.inside_total h.size t
  have across := q.toTeamQuartet.across_total nv h.size t
  have mixed := q.mixed_total nv h t
  have ab := root_charge (F := F) h.size q.root q.blue
  have ac := root_charge (F := F) h.size q.root q.last
  have no : F.colour a c ∉ F.acrossTeam R := fun e => mixed_ne_across q.ac e rfl
  rw [h.inside, ite_eq_right (by decide : 2 ≠ 6)] at inside
  rw [h.across, ite_eq_right (by decide : 2 ≠ 6), ite_eq_right no] at across
  apply t.survivors
  rw [F.team_sum R]
  omega

end WildFour.Factorization
