import WildMixedCode

/-!
# From prices to a surviving layout

The external calculation supplies weights and bounds. For each repeated
regular role, a price for each partner of one vertex bounds the losses
of colours using that partner. We verify the use of distinct partners,
the weighted union bound and the passage to a winning partition.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
  {R : Finset V} {z a b c : V} {L : Finset (Finset (Finset V))}
  {w : Finset (Finset V) → ℕ}

open scoped Classical in
noncomputable def spoiledWeight (F : Factorization V C) (z : V)
    (L : Finset (Finset (Finset V))) (w : Finset (Finset V) → ℕ) (i : C) : ℕ :=
  ∑ P ∈ L, if F.Spoiled z P i then w P else 0

/-- S is the whole regular class. T omits the exposed colours and,
in the crossing class, any further colours incident to zb or zc.
The final condition is the bound by the sum of the largest prices. -/
def PartnerBound (F : Factorization V C) (z : V) (L : Finset (Finset (Finset V)))
    (w : Finset (Finset V) → ℕ) (S T : Finset C) (cap : ℕ) : Prop :=
  (∀ i ∈ S, i ∉ T → F.spoiledWeight z L w i = 0) ∧
  ∃ (x : V) (price : V → ℕ),
    (∀ i ∈ T, F.spoiledWeight z L w i ≤ price (F.mate i x)) ∧
    ∀ D : Finset V, D.card = T.card → ∑ y ∈ D, price y ≤ cap

theorem PartnerBound.sum {S T : Finset C} {cap : ℕ}
    (bound : F.PartnerBound z L w S T cap) (sub : T ⊆ S) :
    ∑ i ∈ S, F.spoiledWeight z L w i ≤ cap := by
  obtain ⟨zero, x, price, le, top⟩ := bound
  have inj := (F.colour_mate_inj x).injOn (s := (T : Set C))
  have total := top (T.image fun i => F.mate i x) (card_image_of_injOn inj)
  rw [sum_image inj] at total
  rw [← sum_subset sub zero]
  exact (sum_le_sum le).trans total

variable [DecidableEq C] [Fintype C]

/-- The finite check produces a family of kept layouts, nonnegative
weights, regular bounds and a bound for each mixed role. The mixed
sum is over colours, counting duplicate roles with multiplicity. -/
def Priced (F : Factorization V C) (R : Finset V) (z a b c : V) : Prop :=
  ∃ (L : Finset (Finset (Finset V))) (w : Finset (Finset V) → ℕ)
    (inside across : ℕ) (cost : ℕ → ℕ),
    (∀ P ∈ L, TeamLayout R z a b c P) ∧
    F.PartnerBound z L w (F.insideTeam R) ((F.insideTeam R).erase (F.colour b c)) inside ∧
    F.PartnerBound z L w (F.acrossTeam R) (F.plainAcross R z a b c) across ∧
    (∀ i ∈ F.mixedTeam R, F.spoiledWeight z L w i ≤ cost (F.mixedCode R z a b c i)) ∧
    inside + across + (∑ i ∈ F.mixedTeam R, cost (F.mixedCode R z a b c i)) < ∑ P ∈ L, w P

/-- External price check on the queried roles of actual quartets.
The roles use the matching masks, independent of the local encoding. -/
def MixedPrices (F : Factorization V C) (test : PriceTest) : Prop :=
  ∀ R, F.MiddleTeams R → ∀ z a b c, F.MixedAnchor R z a b c →
    (((F.insideTeam R).erase (F.colour b c)).card = 4 ∧
      2 ≤ (F.plainAcross R z a b c).card ∧ (F.plainAcross R z a b c).card ≤ 4) →
    test (F.plainAcross R z a b c).card ((F.mixedTeam R).val.map (F.mixedCode R z a b c)) →
    F.Priced R z a b c

omit [DecidableEq C] in
theorem weighted_survivor (layout : ∀ P ∈ L, FiveTriples z P)
    (strict : (∑ i, F.spoiledWeight z L w i) < ∑ P ∈ L, w P) :
    ∃ P ∈ L, F.Surviving z P := by
  classical
  by_contra fail
  apply strict.not_ge
  unfold spoiledWeight
  rw [sum_comm]
  apply sum_le_sum
  intro P hp
  obtain ⟨i, spoiled⟩ : ∃ i, F.Spoiled z P i := by
    by_contra none
    exact fail ⟨P, hp, layout P hp, fun i hi => none ⟨i, hi⟩⟩
  have le := single_le_sum (f := fun j => if F.Spoiled z P j then w P else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [ite_eq_left spoiled] at le
  exact le

theorem Priced.survivor (priced : F.Priced R z a b c) :
    ∃ P, TeamLayout R z a b c P ∧ F.Surviving z P := by
  obtain ⟨L, w, inside, across, cost, layout, inn, out, per, strict⟩ := priced
  have sub : F.plainAcross R z a b c ⊆ F.acrossTeam R := by
    intro i hi
    exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).2).2
  have lt : (∑ i, F.spoiledWeight z L w i) < ∑ P ∈ L, w P := by
    rw [F.team_sum R]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (inn.sum (erase_subset _ _))
      (out.sum sub)) (sum_le_sum per)) strict
  obtain ⟨P, hp, good⟩ := weighted_survivor (fun P hp => (layout P hp).1) lt
  exact ⟨P, layout P hp, good⟩

end WildFour.Factorization
