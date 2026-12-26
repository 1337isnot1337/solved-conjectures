import WildMixedAnchor

/-!
# Matching the queries to actual colour classes

The role code for a mixed colour uses the two masks in the overlap
table. The multiplicity for the plain crossing role counts exactly the
remaining crossing colours once the exposed and zero-cost ones are removed.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  {F : Factorization V C} {R : Finset V} {z a b c : V}

def mixedCode (F : Factorization V C) (R : Finset V) (z a b c : V) (i : C) : ℕ :=
  256 * ((F.ends R i).card / 2) + 16 * F.quartetMask z a b c i +
    F.crossingMask R z a b c i

def plainAcross (F : Factorization V C) (R : Finset V) (z a b c : V) : Finset C :=
  ((((F.acrossTeam R).erase (F.colour a b)).erase (F.colour a c)).erase
    (F.colour z b)).erase (F.colour z c)

variable [Fintype V]

theorem MixedAnchor.code (q : F.MixedAnchor R z a b c) {i : C}
    (hi : i ∈ F.mixedTeam R) :
    (F.mixedRow R z).role (F.colour z a) b c i = F.mixedCode R z a b c i := by
  have zb : z ≠ b := fun e => q.blue (e ▸ q.root)
  have zc : z ≠ c := fun e => q.last (e ▸ q.root)
  have ne : F.colour z b ≠ F.colour z c := fun e => q.blue_ne (F.colour_inj zb zc e)
  have ab : F.colour z a ≠ F.colour z b :=
    fun e => q.blue (F.colour_inj q.red_ne zb e ▸ q.red)
  have ac : F.colour z a ≠ F.colour z c :=
    fun e => q.last (F.colour_inj q.red_ne zc e ▸ q.red)
  have tag (x : V) (out : x ∉ R) (hx : z ≠ x) :
      (i ∈ (F.mixedRow R z).label z ∧ F.mate i z = x) ↔ i = F.colour z x := by
    exact ⟨fun e => ((F.edge i z x hx).mpr e.2).symm, fun eq =>
      ⟨(row_red q.root).mpr ⟨hi, ((F.edge i z x hx).mp eq.symm).symm ▸ out⟩,
        (F.edge i z x hx).mp eq.symm⟩⟩
  unfold MixedRow.role
  change 256 * ((F.ends R i).card / 2) +
    16 * (if i = F.colour z a then 3 else if i ∈ (F.mixedRow R z).label z ∧
      F.mate i z = b then 5 else if i ∈ (F.mixedRow R z).label z ∧ F.mate i z = c then 9 else 0) +
    ((if i ∈ (F.mixedRow R z).label z then 1 else 0) +
    (if i ∈ (F.mixedRow R z).label (F.mate (F.colour z a) z) then 2 else 0) +
    (if i ∈ (F.mixedRow R z).label b then 4 else 0) +
    (if i ∈ (F.mixedRow R z).label c then 8 else 0)) = _
  simp only [tag b q.blue zb, tag c q.last zc, colour_edge q.red_ne]
  simp only [row_red q.root, row_red q.red, row_blue q.blue, row_blue q.last,
    hi, true_and, ite_not, mixedCode, crossingMask, quartetMask, mixed_ne_inside hi q.bc,
    mixed_ne_across hi q.ab, mixed_ne_across hi q.ac, ite_false, add_zero]
  by_cases za : i = F.colour z a
  · simp [za, ab, ac]
  by_cases first : i = F.colour z b
  · simp [first, ne, ab.symm]
  simp [za, first]

omit [Fintype V] [Fintype C] [DecidableEq V] in
private theorem size_erase (s : Finset C) (i : C) :
    (s.erase i).card = s.card - (if i ∈ s then 1 else 0) := by
  by_cases e : i ∈ s
  · rw [card_erase_of_mem e, ite_eq_left e]
  rw [erase_eq_of_notMem e, ite_eq_right e, Nat.sub_zero]

theorem MixedAnchor.copies (q : F.MixedAnchor R z a b c) (h : F.MiddleTeams R) :
    (F.mixedRow R z).copies b c = (F.plainAcross R z a b c).card := by
  have zb : z ≠ b := fun e => q.blue (e ▸ q.root)
  have zc : z ≠ c := fun e => q.last (e ▸ q.root)
  have ab : a ≠ b := fun e => q.blue (e ▸ q.red)
  have ac : a ≠ c := fun e => q.last (e ▸ q.red)
  have n1 : F.colour a c ≠ F.colour a b := fun e => q.blue_ne (F.colour_inj ab ac e.symm)
  have n2 : F.colour z c ≠ F.colour z b := fun e => q.blue_ne (F.colour_inj zb zc e.symm)
  have n3 : F.colour z b ≠ F.colour a b := by
    rw [F.symm a b, F.symm z b]
    exact fun e => q.red_ne (F.colour_inj zb.symm ab.symm e)
  have n4 : F.colour z c ≠ F.colour a c := by
    rw [F.symm a c, F.symm z c]
    exact fun e => q.red_ne (F.colour_inj zc.symm ac.symm e)
  have plain (x : V) (out : x ∉ R) :
      F.colour z x ∈ F.acrossTeam R ↔ (F.mixedRow R z).plain z x :=
    by
      rw [row_plain q.root out]
      exact ⟨fun ok m => mixed_ne_across m ok rfl, across_colour h.size q.root out⟩
  let S := ((F.acrossTeam R).erase (F.colour a b)).erase (F.colour a c)
  have small : S.card = 4 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨n1, q.ac⟩),
      card_erase_of_mem q.ab, h.across]
  have first : F.colour z b ∈ S ↔ (F.mixedRow R z).plain z b := by
    unfold S
    rw [mem_erase, and_iff_right q.other, mem_erase, and_iff_right n3, plain b q.blue]
  have last : F.colour z c ∈ S.erase (F.colour z b) ↔ (F.mixedRow R z).plain z c := by
    rw [mem_erase, and_iff_right n2]
    unfold S
    rw [mem_erase, and_iff_right n4, mem_erase, and_iff_right q.diag, plain c q.last]
  change _ = ((S.erase (F.colour z b)).erase (F.colour z c)).card
  rw [size_erase, size_erase S, small]
  classical
  change 4 - (if (F.mixedRow R z).plain z b then 1 else 0) -
    (if (F.mixedRow R z).plain z c then 1 else 0) = _
  have compare (p q : Prop) [Decidable p] [Decidable q] (e : p ↔ q) :
      (if p then 1 else 0 : ℕ) = (if q then 1 else 0) := if_congr e rfl rfl
  rw [compare _ _ last, compare _ _ first]

/-- These are precisely the multiplicities priced by the checker. -/
theorem MixedAnchor.multiplicities (q : F.MixedAnchor R z a b c) (h : F.MiddleTeams R) :
    ((F.insideTeam R).erase (F.colour b c)).card = 4 ∧
    2 ≤ (F.plainAcross R z a b c).card ∧ (F.plainAcross R z a b c).card ≤ 4 := by
  rw [card_erase_of_mem q.bc, h.inside, ← q.copies h]
  unfold MixedRow.copies
  split_ifs <;> decide

/-- The local query is exactly the one associated to actual mixed
matching roles and the actual plain crossing multiplicity. -/
theorem MixedAnchor.query (q : F.MixedAnchor R z a b c) (h : F.MiddleTeams R)
    {test : PriceTest} (yes : (F.mixedRow R z).passes test (F.colour z a) b c) :
    test (F.plainAcross R z a b c).card ((F.mixedTeam R).val.map (F.mixedCode R z a b c)) := by
  have eq := Multiset.map_congr (s := (F.mixedTeam R).val) rfl (fun _ hi => q.code hi)
  rw [← q.copies h, ← eq]
  exact yes

end WildFour.Factorization
