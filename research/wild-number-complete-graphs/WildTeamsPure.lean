import WildTeamsTable

/-!
# Charges for colours meeting only one edge type

For a crossing colour the exposed matching has no new losses, and
the appearances at zb and zc also receive zero charge. The inequalities
retain those terms separately for use with different quartet choices.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
  {R : Finset V} {z a b c : V} {i : C} {L : Finset (Finset (Finset V))}

omit [DecidableEq V] [Fintype C] in
theorem colour_edge (h : z ≠ a) : F.mate (F.colour z a) z = a :=
  (F.edge _ _ _ h).mp rfl

theorem inside_not_cross (sz : R.card = 8) (hi : i ∈ F.insideTeam R)
    (ha : a ∈ R) (hb : b ∉ R) : i ≠ F.colour a b := by
  rintro rfl
  have wrong := inside_mate sz hi ha
  rw [colour_edge (F := F) (z := a) (a := b) (fun e => hb (e ▸ ha))] at wrong
  exact hb wrong

theorem mixed_ne_across {j : C} (hi : i ∈ F.mixedTeam R) (hj : j ∈ F.acrossTeam R) :
    i ≠ j := fun eq => (F.mem_mixedTeam.mp hi).1 (F.mem_acrossTeam.mp (eq.symm ▸ hj))

theorem mixed_ne_inside {j : C} (hi : i ∈ F.mixedTeam R) (hj : j ∈ F.insideTeam R) :
    i ≠ j := fun eq => (F.mem_mixedTeam.mp hi).2 (F.mem_insideTeam.mp (eq.symm ▸ hj))

variable [DecidableEq C]

theorem TeamQuartet.inside_total (q : F.TeamQuartet R z a b c) (sz : R.card = 8)
    (t : F.TeamTable R z a b c L) :
    (∑ i ∈ F.insideTeam R, F.newLoss z L (F.colour a b) i) ≤
      (F.insideTeam R).card * 88 + 92 := by
  have step (i : C) (hi : i ∈ F.insideTeam R) :
      F.newLoss z L (F.colour a b) i ≤ 88 + (if i = F.colour b c then 92 else 0) := by
    have zab := inside_not_cross sz hi q.red q.blue
    have mask : F.crossingMask R z a b c i = 0 := by
      have back (x : V) (hx : x ∉ R) : F.mate i x ∉ R := by
        intro hm
        have bad := inside_mate sz hi hm
        rw [F.invol] at bad
        exact hx bad
      simp [crossingMask, inside_mate sz hi q.root, inside_mate sz hi q.red,
        back _ q.blue, back _ q.last]
    refine (t.cost i zab).trans ?_
    rw [mask, F.mem_insideTeam.mp hi]
    simp only [quartetMask, (mixed_ne_inside q.za hi).symm, zab,
      inside_not_cross sz hi q.red q.last, inside_not_cross sz hi q.root q.blue,
      inside_not_cross sz hi q.root q.last, ite_false]
    split <;> decide
  have total := sum_le_sum step
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, sum_ite_eq', ite_eq_left q.bc] at total
  exact total

variable [Fintype V]

private theorem TeamQuartet.across_step (q : F.TeamQuartet R z a b c)
    (nv : Fintype.card V = 16) (sz : R.card = 8)
    (t : F.TeamTable R z a b c L) (hi : i ∈ F.acrossTeam R) :
    F.newLoss z L (F.colour a b) i + (if i = F.colour a b then 60 else 0) +
      (if i = F.colour z b then 60 else 0) + (if i = F.colour z c then 60 else 0) ≤
      60 + (if i = F.colour a c then 240 else 0) := by
  have zb : z ≠ b := fun e => q.blue (e ▸ q.root)
  have zc : z ≠ c := fun e => q.last (e ▸ q.root)
  have ab : a ≠ b := fun e => q.blue (e ▸ q.red)
  have ac : a ≠ c := fun e => q.last (e ▸ q.red)
  have n1 : F.colour a b ≠ F.colour a c := fun e => q.blue_ne (F.colour_inj ab ac e)
  have n2 : F.colour z b ≠ F.colour z c := fun e => q.blue_ne (F.colour_inj zb zc e)
  have n3 : F.colour a b ≠ F.colour z b := by
    rw [F.symm a b, F.symm z b]
    exact fun e => q.red_ne (F.colour_inj zb.symm ab.symm e.symm)
  have n4 : F.colour a c ≠ F.colour z c := by
    rw [F.symm a c, F.symm z c]
    exact fun e => q.red_ne (F.colour_inj zc.symm ac.symm e.symm)
  by_cases exposed : i = F.colour a b
  · subst i
    simp [newLoss, n1, n3, q.diag.symm]
  have mask : F.crossingMask R z a b c i = 15 := by
    have back (x : V) (hx : x ∉ R) : F.mate i x ∈ R := by
      have other : i ∈ F.acrossTeam Rᶜ := by rw [(F.team_swap nv sz).1]; exact hi
      exact not_not.mp (fun out => across_mate other (mem_compl.mpr hx) (mem_compl.mpr out))
    simp [crossingMask, across_mate hi q.root, across_mate hi q.red, back _ q.blue, back _ q.last]
  have notBC : i ≠ F.colour b c := fun e =>
    (by have h := F.mem_acrossTeam.mp hi
        have k := F.mem_insideTeam.mp q.bc
        rw [e] at h
        omega)
  have use := t.cost i exposed
  rw [mask, F.mem_acrossTeam.mp hi] at use
  simp only [quartetMask, (mixed_ne_across q.za hi).symm, notBC, exposed, ite_false] at use ⊢
  by_cases h : i = F.colour a c
  · simp [h, q.other.symm, n4] at use ⊢
    exact use
  by_cases j : i = F.colour z b
  · simp [j, n2, q.other] at use ⊢
    exact Nat.eq_zero_of_le_zero use
  by_cases k : i = F.colour z c
  · simp [k, n2.symm, n4.symm] at use ⊢
    exact Nat.eq_zero_of_le_zero use
  simp [h, j, k] at use ⊢
  exact use

theorem TeamQuartet.across_total (q : F.TeamQuartet R z a b c) (nv : Fintype.card V = 16)
    (sz : R.card = 8) (t : F.TeamTable R z a b c L) :
    (∑ i ∈ F.acrossTeam R, F.newLoss z L (F.colour a b) i) + 60 +
      (if F.colour z b ∈ F.acrossTeam R then 60 else 0) +
      (if F.colour z c ∈ F.acrossTeam R then 60 else 0) ≤
      (F.acrossTeam R).card * 60 + (if F.colour a c ∈ F.acrossTeam R then 240 else 0) := by
  have total := sum_le_sum (s := F.acrossTeam R) fun _ hi => q.across_step nv sz t hi
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, sum_ite_eq',
    ite_eq_left q.ab] at total
  exact total

end WildFour.Factorization
