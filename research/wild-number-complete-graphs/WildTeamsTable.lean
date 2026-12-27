import WildTeamsAnchor
import WildTeamsPartition

/-!
# Interface to the finite overlap calculation

A family consists of actual partitions. Charge the exposed colour first,
then charge every other colour only for additional failures. The numerical
row bounds and the supply of 1,800 layouts are external inputs.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] (F : Factorization V C)

/-- A fixed first triple, three triples containing a red pair, and
one entirely blue triple. The root is the singleton. -/
def TeamLayout (R : Finset V) (z a b c : V) (P : Finset (Finset V)) : Prop :=
  FiveTriples z P ∧ ({a,b,c} : Finset V) ∈ P ∧
    ∀ T ∈ P, T ≠ {a,b,c} → (T ∩ R).card = 2 ∨ (T ∩ R).card = 0

open scoped Classical in
noncomputable def spoiledLayouts (z : V) (L : Finset (Finset (Finset V))) (i : C) :
    Finset (Finset (Finset V)) := L.filter (fun P => F.Spoiled z P i)

noncomputable def newLoss (z : V) (L : Finset (Finset (Finset V))) (u i : C) : ℕ :=
  (F.spoiledLayouts z L i \ F.spoiledLayouts z L u).card

/-- Weight bits of z, a, b and c are 1, 2, 4 and 8 respectively.
A quartet here has distinct edge colours, so at most one summand is
nonzero. -/
def quartetMask (z a b c : V) (i : C) : ℕ :=
  (if i = F.colour z a then 3 else 0) + (if i = F.colour b c then 12 else 0) +
  (if i = F.colour a b then 6 else 0) + (if i = F.colour a c then 10 else 0) +
  (if i = F.colour z b then 5 else 0) + (if i = F.colour z c then 9 else 0)

/-- Which quartet vertices cross to the other team in this matching? -/
def crossingMask (R : Finset V) (z a b c : V) (i : C) : ℕ :=
  (if F.mate i z ∈ R then 0 else 1) + (if F.mate i a ∈ R then 0 else 2) +
  (if F.mate i b ∈ R then 4 else 0) + (if F.mate i c ∈ R then 8 else 0)

/-- The row parameters are the number of red edges, the quartet mask,
and the crossing mask. Unlisted rows allow the entire family to fail. -/
def teamCap : ℕ → ℕ → ℕ → ℕ
  | 4, 0, 0 => 88
  | 4, 12, 0 => 180
  | 0, 0, 15 => 60
  | 0, 5, 15 | 0, 9, 15 => 0
  | 0, 10, 15 => 300
  | 3, 5, 5 | 3, 3, 0 | 3, 3, 8 => 88
  | 3, 0, 2 => 150
  | 3, 0, 10 => 88
  | 3, 0, 0 => 168
  | 3, 0, 8 => 128
  | 1, 3, 4 | 1, 3, 8 => 0
  | 1, 0, 7 | 1, 0, 11 => 128
  | 1, 10, 11 => 244
  | 1, 10, 15 => 384
  | 1, 0, 15 => 218
  | 1, 5, 15 | 1, 9, 15 | 1, 3, 12 => 144
  | _, _, _ => 1800

/-- The semantic input for one quartet. The exposed matching is the
colour of ab. The row bound applies to each other matching in the
given factorization. -/
structure TeamTable (R : Finset V) (z a b c : V) (L : Finset (Finset (Finset V))) : Prop where
  size : L.card = 1800
  layout : ∀ P ∈ L, TeamLayout R z a b c P
  exposed : (F.spoiledLayouts z L (F.colour a b)).card = 300
  cost : ∀ i, i ≠ F.colour a b →
    F.newLoss z L (F.colour a b) i ≤ teamCap ((F.ends R i).card / 2)
      (F.quartetMask z a b c i) (F.crossingMask R z a b c i)

variable [Fintype C]

/-- Only the mixed pattern under consideration is required. -/
def TeamTables (k : ℕ) : Prop :=
  ∀ R : Finset V, F.FourMixed R k → ∀ z a b c, F.TeamQuartet R z a b c →
    ∃ L, F.TeamTable R z a b c L

variable {F : Factorization V C} {R : Finset V} {z a b c : V} {L : Finset (Finset (Finset V))}

/-- Union bound after removing the common overlap with the exposed colour. -/
theorem TeamTable.survivors (t : F.TeamTable R z a b c L) {n : ℕ}
    (loss : (∑ i, F.newLoss z L (F.colour a b) i) + n ≤ 1500) :
    ∃ D ⊆ L, n ≤ D.card ∧ ∀ P ∈ D, F.Surviving z P := by
  classical
  let X := F.spoiledLayouts z L (F.colour a b)
  let Y (i : C) := F.spoiledLayouts z L i \ X
  let U := X ∪ univ.biUnion Y
  have union : (univ.biUnion Y).card ≤ ∑ i, F.newLoss z L (F.colour a b) i :=
    card_biUnion_le
  have upper : U.card ≤ X.card + (univ.biUnion Y).card := card_union_le _ _
  have exposed : X.card = 300 := t.exposed
  have remain := card_sdiff_add_card_inter L U
  have inter : (L ∩ U).card ≤ U.card := card_le_card inter_subset_right
  have size := t.size
  refine ⟨L \ U, sdiff_subset, by omega, ?_⟩
  intro P hp
  obtain ⟨pl, pu⟩ := mem_sdiff.mp hp
  refine ⟨(t.layout P pl).1, fun i spoiled => ?_⟩
  have out : P ∉ X := fun h => pu (mem_union.mpr (Or.inl h))
  exact pu (mem_union.mpr (Or.inr (mem_biUnion.mpr
    ⟨i, mem_univ _, mem_sdiff.mpr ⟨mem_filter.mpr ⟨pl, spoiled⟩, out⟩⟩)))

omit [DecidableEq C] in
/-- Charge the three disjoint classes separately. -/
theorem team_sum (F : Factorization V C) (R : Finset V) (f : C → ℕ) :
    (∑ i, f i) = (∑ i ∈ F.insideTeam R, f i) + (∑ i ∈ F.acrossTeam R, f i) +
      ∑ i ∈ F.mixedTeam R, f i := by
  unfold insideTeam acrossTeam mixedTeam
  simp only [sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> omega

end WildFour.Factorization
