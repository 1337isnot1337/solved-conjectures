import WildTeamsOrbits

/-!
# The number of distinct winning partitions

The function key reads both seeds from a filling. In the application
the first coordinate is the third vertex in row 9, and the second
coordinate is the ordered triple in row 10.
-/

namespace WildExchange.Teams
open Finset WildFour Cyclic

variable {I S C : Type*} [Fintype C] (F : Factorization Point C)
    (U : Finset I) (G : I → Finset S) (L : I → S → Finset Line)

private theorem convert (x y z : ℕ) (n : 8 ≤ x)
    (density : x * (35000000 * fillings) ≤ unitCost * y)
    (orbits : y ≤ z * 110592) : 120982740480000 ≤ z := by
  have h : fillings = 432081216000 * 110592 := by decide
  rw [h] at density
  unfold unitCost at density
  omega

open scoped Classical in
theorem distinct_wins {T : Point → ℕ} {a : Point}
    (many : 8 ≤ U.card) (A : ∀ i ∈ U, Allocation F (G i) (L i))
    (ordered : ∀ i ∈ U, ∀ s ∈ G i, ∀ P ∈ L i s, Ordered T a P)
    (key : Line → I × S)
    (keys : ∀ i ∈ U, ∀ s ∈ G i, ∀ P ∈ L i s, key P = (i,s)) :
    ∃ Z : Finset Line, (∀ P ∈ Z, P none = none ∧ bad F P = ∅) ∧
      120982740480000 ≤ (Z.image together).card := by
  let X i := (G i).biUnion fun s => wins F (L i s)
  let Z := U.biUnion X
  have mem (i) (hi : i ∈ U) (P) (hp : P ∈ X i) :
      (key P).1 = i ∧ Ordered T a P ∧ bad F P = ∅ := by
    obtain ⟨s,hs,hP⟩ := mem_biUnion.mp hp
    obtain ⟨hl,win⟩ := (mem_wins F _ _).mp hP
    exact ⟨congrArg Prod.fst (keys i hi s hs P hl),ordered i hi s hs P hl,win⟩
  have all (P) (hp : P ∈ Z) : Ordered T a P ∧ bad F P = ∅ := by
    obtain ⟨i,hi,hP⟩ := mem_biUnion.mp hp
    exact (mem i hi P hP).2
  refine ⟨Z,fun P hp => ⟨(all P hp).1.root,(all P hp).2⟩,
    convert U.card Z.card _ many ?_ (distinct_count Z (fun P hp => (all P hp).1))⟩

  have dis : (U : Set I).PairwiseDisjoint X := by
    intro i hi j hj ne
    refine disjoint_left.mpr ?_
    intro P h k
    exact ne ((mem i hi P h).1.symm.trans (mem j hj P k).1)
  unfold Z
  rw [card_biUnion dis,← Nat.nsmul_eq_mul,← sum_const,mul_sum]
  apply sum_le_sum
  intro i hi
  have sep : (G i : Set S).PairwiseDisjoint (fun s => wins F (L i s)) := by
    intro s hs t ht ne
    refine disjoint_left.mpr ?_
    intro P h k
    exact ne (congrArg Prod.snd ((keys i hi s hs P ((mem_wins F _ _).mp h).1).symm.trans
      (keys i hi t ht P ((mem_wins F _ _).mp k).1)))
  unfold X
  rw [card_biUnion sep]
  exact (average F _ _ (A i hi)).1
end WildExchange.Teams
