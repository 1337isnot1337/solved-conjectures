import WildNineAverage
import WildNineCover
import WildNineSpokes

/-!
# Pair-count obstruction on eight ordinary points

Record each collision through an exterior vertex by its three ordinary
points. For an omitted pair Q, compare the six five-sets of the other
ordinary points with this family of triples. The parity comes from counting
each collision of the six-set exactly twice.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
  {O Q : Finset V}

private theorem complement_sum {k l : ℕ} (size : O.card = 8) (kinds : k + l = 8)
    (sub : Q ⊆ O) (f : Finset V → ℕ) :
    (∑ I ∈ (O.powersetCard k).filter (fun I => Q ⊆ I), f (O \ I)) =
      ∑ X ∈ (O \ Q).powersetCard l, f X := by
  refine sum_bij' (fun I _ => O \ I) (fun X _ => O \ X) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro I hI
    obtain ⟨mem, h⟩ := mem_filter.mp hI
    obtain ⟨si, ni⟩ := mem_powersetCard.mp mem
    exact mem_powersetCard.mpr ⟨fun _ ha => mem_sdiff.mpr
      ⟨(mem_sdiff.mp ha).1, fun hq => (mem_sdiff.mp ha).2 (h hq)⟩,
      by rw [card_sdiff_of_subset si]; omega⟩
  · intro X hX
    obtain ⟨sx, nx⟩ := mem_powersetCard.mp hX
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset (sx.trans sdiff_subset)]
      omega
    · exact fun _ hq => mem_sdiff.mpr ⟨sub hq, fun hx => (mem_sdiff.mp (sx hx)).2 hq⟩
  · intro I hI
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp hI).1).1
  · intro X hX
    exact Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hX).1.trans sdiff_subset)

private theorem complement_pair_sum (size : O.card = 8) :
    (∑ Q ∈ O.powersetCard 2, (F.collisions (O \ Q)).card) =
      6 * (F.collisions O).card := by
  have total := complement_sum size (show 2 + 6 = 8 by decide) (empty_subset O)
    (fun X => (F.collisions X).card)
  simp only [empty_subset, filter_true, sdiff_empty, F.collision_sum _ 6 (by decide),
    size, show (8 - 4).choose (6 - 4) = 6 by decide] at total
  exact total

private theorem covered_pair (size : O.card = 8) (pair : Q ∈ O.powersetCard 2)
    {H : Finset (Finset V)}
    (five : ∀ X ⊆ O, X.card = 5 → 2 ≤ (F.collisions X).card)
    (uncovered : ∀ I ∈ O.powersetCard 3, (¬ ∃ T ∈ H, Disjoint T I) →
      3 ≤ (F.collisions (O \ I)).card) :
    9 ≤ (F.collisions (O \ Q)).card +
      ((O.powersetCard 3).filter fun I => Q ⊆ I ∧ ∃ T ∈ H, Disjoint T I).card / 2 := by
  obtain ⟨sub, sz⟩ := mem_powersetCard.mp pair
  have six : (O \ Q).card = 6 := by rw [card_sdiff_of_subset sub, size, sz]
  have bound : (∑ _I ∈ (O.powersetCard 3).filter (fun I => Q ⊆ I), 3) ≤
      ∑ I ∈ (O.powersetCard 3).filter (fun I => Q ⊆ I),
        ((F.collisions (O \ I)).card + if ∃ T ∈ H, Disjoint T I then 1 else 0) := by
    refine sum_le_sum fun I hI => ?_
    have mem := (mem_filter.mp hI).1
    obtain ⟨si, ni⟩ := mem_powersetCard.mp mem
    by_cases hit : ∃ T ∈ H, Disjoint T I
    · have enough := five (O \ I) sdiff_subset (by rw [card_sdiff_of_subset si, size, ni])
      rw [ite_eq_left hit]
      omega
    · rw [ite_eq_right hit, add_zero]
      exact uncovered I mem hit
  rw [sum_add_distrib, ← card_filter, filter_filter,
    complement_sum size (show 3+5=8 by decide) sub (fun _ => 3),
    complement_sum size (show 3+5=8 by decide) sub (fun X => (F.collisions X).card),
    sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard, F.collision_sum _ 5 (by decide), six,
    show Nat.choose (6 - 4) (5 - 4) = 2 by decide, show Nat.choose 6 5 = 6 by decide] at bound
  omega

variable [Fintype V] [DecidableEq C]

/-- If all ordinary and one-exception seven-sets have weight at least
eight and every two-exception seven-set has weight at least seven, then
every colour runs entirely inside the two teams or entirely across. -/
theorem nine_regular (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (size : O.card = 8)
    (one : ∀ S : Finset V, S.card = 7 → (S \ O).card ≤ 1 → 8 ≤ (F.collisions S).card)
    (two : ∀ S : Finset V, S.card = 7 → (S \ O).card = 2 → 7 ≤ (F.collisions S).card) :
    (F.mixedTeam O).card = 0 := by
  obtain ⟨five, mixed, lower⟩ := F.nine_average nv size one two
  rcases F.nine_spoke_family nv nc size with regular | ⟨e, out, H, sub, pos, bound, same⟩
  · exact regular
  have uncovered (I : Finset V) (mem : I ∈ O.powersetCard 3)
      (miss : ¬ ∃ T ∈ H, Disjoint T I) : 3 ≤ (F.collisions (O \ I)).card := by
    rw [← same I mem miss]
    obtain ⟨si, ni⟩ := mem_powersetCard.mp mem
    exact mixed (O \ I) sdiff_subset (by rw [card_sdiff_of_subset si, size, ni]) e out
  have total := sum_le_sum fun Q hQ => F.covered_pair (Q := Q) size hQ five uncovered
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard, size,
    show Nat.choose 8 2 = 28 by decide, sum_add_distrib, F.complement_pair_sum size] at total
  have upper := nine_cover size sub pos (by omega)
  omega

end WildFour.Factorization
