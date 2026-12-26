import WildFiveCollision

/-!
# Seven-sets with few collisions

Count each collision once for each subset containing its four endpoints.
A direct average gives a seven-set of weight at most eight on eleven vertices.
Divisibility of the seven-set surplus in each eight-set gives a sharper
bound on twelve vertices and a structural alternative on eleven.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V]

/-- Complete a fixed set to a k-set by choosing the remaining vertices
from its complement. -/
private theorem completions {A O : Finset V} (sub : A ⊆ O) {k : ℕ} (le : A.card ≤ k) :
    ((O.powersetCard k).filter (fun X => A ⊆ X)).card =
      (O.card - A.card).choose (k - A.card) := by
  rw [← card_sdiff_of_subset sub, ← card_powersetCard]
  refine card_bij (fun X _ => X \ A) ?_ ?_ ?_
  · intro X hX
    obtain ⟨h, ax⟩ := mem_filter.mp hX
    obtain ⟨xo, size⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ xo,
      by rw [card_sdiff_of_subset ax, size]⟩
  · intro X hX Y hY eq
    have ax := (mem_filter.mp hX).2
    have ay := (mem_filter.mp hY).2
    exact (union_sdiff_of_subset ax).symm.trans
      ((congrArg (fun Z => A ∪ Z) eq).trans (union_sdiff_of_subset ay))
  intro Y hY
  obtain ⟨yo, size⟩ := mem_powersetCard.mp hY
  have dis : Disjoint Y A := disjoint_left.mpr (fun _ hy => (mem_sdiff.mp (yo hy)).2)
  refine ⟨Y ∪ A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (yo.trans sdiff_subset) sub,
    by rw [card_union_of_disjoint dis, size, Nat.sub_add_cancel le]⟩, subset_union_right⟩, ?_⟩
  ext x
  simp only [mem_sdiff, mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,
    fun h => ⟨.inl h, (mem_sdiff.mp (yo h)).2⟩⟩

variable [Fintype C] (F : Factorization V C)

/-- Each collision contributes to precisely the k-sets containing its four endpoints. -/
theorem collision_sum (O : Finset V) (k : ℕ) (hk : 4 ≤ k) :
    ∑ X ∈ O.powersetCard k, (F.collisions X).card =
      (O.card - 4).choose (k - 4) * (F.collisions O).card := by
  have inside (X : Finset V) (hx : X ∈ O.powersetCard k) :
      F.collisions X = (F.collisions O).filter (fun p => p.2 ⊆ X) := by
    ext ⟨c, A⟩
    rw [mem_filter, F.mem_collisions, F.mem_collisions]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans (mem_powersetCard.mp hx).1, h.1.2⟩, h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩
  rw [sum_congr rfl (fun X hx => congrArg Finset.card (inside X hx))]
  simp_rw [card_filter]
  rw [sum_comm, mul_comm]
  refine sum_const_nat (m := (O.card - 4).choose (k - 4)) ?_
  rintro ⟨c, A⟩ h
  obtain ⟨⟨sub, size⟩, _⟩ := F.mem_collisions.mp h
  rw [← card_filter, completions sub (by omega), size]

private theorem light_subset {O : Finset V} {k m : ℕ} (hk : 4 ≤ k)
    (upper : (O.card - 4).choose (k - 4) * (F.collisions O).card < O.card.choose k * (m + 1)) :
    ∃ B ⊆ O, B.card = k ∧ (F.collisions B).card ≤ m := by
  by_contra none
  have all : (∑ _ ∈ O.powersetCard k, (m + 1)) ≤
      ∑ B ∈ O.powersetCard k, (F.collisions B).card := by
    apply sum_le_sum
    intro B hB
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hB
    exact Nat.lt_of_not_ge (fun h => none ⟨B, sub, card, h⟩)
  rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ hk] at all
  exact upper.not_ge all

/-- On eleven vertices an upper bound of 80 collisions puts the average
number in a seven-set strictly below nine. -/
theorem seven_of_eleven_bound {O : Finset V} (size : O.card = 11)
    (bound : (F.collisions O).card ≤ 80) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card ≤ 8 := by
  refine F.light_subset (by decide) ?_
  rw [size, show Nat.choose 11 7 = 330 by decide, show Nat.choose (11 - 4) (7 - 4) = 35 by decide]
  omega

/-- If each six-set has weight at least three, every seven-set has
weight at least seven. Each collision survives three vertex deletions. -/
theorem seven_lower_bound {O : Finset V}
    (six : ∀ A ⊆ O, A.card = 6 → 3 ≤ (F.collisions A).card)
    {B : Finset V} (sub : B ⊆ O) (size : B.card = 7) : 7 ≤ (F.collisions B).card := by
  have all : (∑ _ ∈ B.powersetCard 6, (3 : ℕ)) ≤
      ∑ A ∈ B.powersetCard 6, (F.collisions A).card := by
    apply sum_le_sum
    intro A hA
    obtain ⟨ab, card⟩ := mem_powersetCard.mp hA
    exact six A (ab.trans sub) card
  rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ (by decide), size,
    show Nat.choose 7 6 = 7 by decide, show Nat.choose (7 - 4) (6 - 4) = 3 by decide] at all
  omega

private theorem light_nine {O : Finset V} (size : O.card = 12)
    (bound : (F.collisions O).card ≤ 117) :
    ∃ X ⊆ O, X.card = 9 ∧ (F.collisions X).card ≤ 29 := by
  refine F.light_subset (by decide) ?_
  rw [size, show Nat.choose 12 9 = 220 by decide, show Nat.choose (12 - 4) (9 - 4) = 56 by decide]
  omega

/-- Total excess over eight collisions per seven-set. The lower bound
ensures that subtraction in the natural numbers loses no information. -/
private theorem seven_surplus {O : Finset V}
    (seven : ∀ B ⊆ O, B.card = 7 → 8 ≤ (F.collisions B).card) {X : Finset V} (sub : X ⊆ O) :
    (∑ B ∈ X.powersetCard 7, ((F.collisions B).card - 8)) + X.card.choose 7 * 8 =
      (X.card - 4).choose 3 * (F.collisions X).card := by
  have each (B : Finset V) (hB : B ∈ X.powersetCard 7) :
      (F.collisions B).card - 8 + 8 = (F.collisions B).card := by
    obtain ⟨bx, size⟩ := mem_powersetCard.mp hB
    exact Nat.sub_add_cancel (seven B (bx.trans sub) size)
  have total := sum_congr (s₁ := X.powersetCard 7) rfl each
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_powersetCard,
    F.collision_sum _ 7 (by decide)] at total
  exact total

/-- A nine-set of weight at most 29 has total seven-set surplus at most two
if all its seven-sets have weight at least eight. On each eight-subset the
surplus is a multiple of four, hence zero. This would give nine eight-sets
of weight 16, although their total must be divisible by five. -/
theorem nine_lower_bound {O X : Finset V}
    (seven : ∀ B ⊆ O, B.card = 7 → 8 ≤ (F.collisions B).card)
    (sub : X ⊆ O) (card : X.card = 9) : 30 ≤ (F.collisions X).card := by
  by_contra light
  have whole := F.seven_surplus seven sub
  rw [card, show Nat.choose 9 7 = 36 by decide, show Nat.choose (9 - 4) 3 = 10 by decide] at whole
  have each (A : Finset V) (hA : A ∈ X.powersetCard 8) : (F.collisions A).card = 16 := by
    obtain ⟨ax, sizeA⟩ := mem_powersetCard.mp hA
    have part := F.seven_surplus seven (ax.trans sub)
    rw [sizeA, show Nat.choose 8 7 = 8 by decide, show Nat.choose (8 - 4) 3 = 4 by decide] at part
    have le := sum_le_sum_of_subset (f := fun B => (F.collisions B).card - 8)
      (powersetCard_mono (n := 7) ax)
    omega
  have total := sum_const_nat (s := X.powersetCard 8) each
  rw [F.collision_sum X 8 (by decide), card_powersetCard, card,
    show Nat.choose 9 8 = 9 by decide, show Nat.choose (9 - 4) (8 - 4) = 5 by decide] at total
  omega

/-- A twelve-set with at most 117 collisions contains a seven-set of weight at most seven. -/
theorem seven_of_twelve_bound {O : Finset V} (size : O.card = 12)
    (bound : (F.collisions O).card ≤ 117) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card ≤ 7 := by
  by_contra none
  have seven (B : Finset V) (sub : B ⊆ O) (card : B.card = 7) : 8 ≤ (F.collisions B).card :=
    Nat.lt_of_not_ge (fun h => none ⟨B, sub, card, h⟩)
  obtain ⟨X, sub, card, light⟩ := F.light_nine size bound
  have := F.nine_lower_bound seven sub card
  omega

/-- If the total is at most a pointwise lower bound times the number of
subsets, then every subset attains its lower bound. -/
theorem collision_uniform {X : Finset V} {k m : ℕ} (hk : 4 ≤ k)
    (point : ∀ A ⊆ X, A.card = k → m ≤ (F.collisions A).card)
    (upper : (X.card - 4).choose (k - 4) * (F.collisions X).card ≤ X.card.choose k * m) :
    ∀ A ⊆ X, A.card = k → (F.collisions A).card = m := by
  have lo (A : Finset V) (hA : A ∈ X.powersetCard k) :
      (fun _ : Finset V => m) A ≤ (F.collisions A).card :=
    point A (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hA).2
  have total : (∑ _ ∈ X.powersetCard k, m) = ∑ A ∈ X.powersetCard k, (F.collisions A).card := by
    apply le_antisymm (sum_le_sum lo)
    rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ k hk]
    exact upper
  intro A ax size
  exact ((sum_eq_sum_iff_of_le lo).mp total A (mem_powersetCard.mpr ⟨ax, size⟩)).symm

theorem exact_seven {O B : Finset V}
    (six : ∀ A ⊆ O, A.card = 6 → 3 ≤ (F.collisions A).card)
    (sub : B ⊆ O) (card : B.card = 7) (eq : (F.collisions B).card = 7) :
    ∀ A ⊆ B, A.card = 6 → (F.collisions A).card = 3 := by
  refine F.collision_uniform (by decide) (fun A ab size => six A (ab.trans sub) size) ?_
  rw [card, eq]
  decide

variable [Fintype V]

/-- The averaging step in the eleven-vertex rainbow-five argument. -/
theorem seven_of_eleven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 11) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card ≤ 8 :=
  F.seven_of_eleven_bound size (F.collision_bound_eleven nv nc size)

/-- Among any twelve vertices, some seven-set has at most seven collisions. -/
theorem seven_of_twelve (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 12) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card ≤ 7 :=
  F.seven_of_twelve_bound size (F.collision_bound_twelve nv nc size)

/-- If every ordinary six-set has at least three collisions, the seven-set
has exactly seven. Every one of its vertex deletions has exactly three. -/
theorem exact_seven_of_twelve (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 12)
    (six : ∀ A ⊆ O, A.card = 6 → 3 ≤ (F.collisions A).card) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card = 7 ∧
      ∀ A ⊆ B, A.card = 6 → (F.collisions A).card = 3 := by
  obtain ⟨B, sub, card, upper⟩ := F.seven_of_twelve nv nc size
  have eq := upper.antisymm (F.seven_lower_bound six sub card)
  exact ⟨B, sub, card, eq, F.exact_seven six sub card eq⟩

omit [Fintype V] in
/-- In the absence of triples each doubled colour contributes exactly one collision. -/
theorem collisions_eq_doubles {T : Finset V} (ht : F.NoTriple T) :
    (F.collisions T).card = (F.doubles T).card := by
  have point (c : C) : (F.ends T c).card * ((F.ends T c).card - 2) =
      8 * (if (F.ends T c).card = 4 then 1 else 0) := by
    rcases ht c with h | h | h <;> rw [h] <;> decide
  have total := sum_congr (s₁ := univ) rfl (fun c _ => point c)
  rw [← F.collision_mass, ← mul_sum, ← card_filter] at total
  unfold doubles
  omega

omit [Fintype V] in
/-- A six-set with at most two collisions cannot have a colour with three
edges. If it also misses at least two colours, both collisions are forced
and the six-set is a core. -/
theorem six_without_core (nc : Fintype.card C = 15) {T : Finset V} (size : T.card = 6)
    (miss : 2 ≤ (F.missing T).card) (no : ¬ F.Core T) : 3 ≤ (F.collisions T).card := by
  by_contra low
  have ht : F.NoTriple T := by
    intro c
    have bound := card_le_card (show F.ends T c ⊆ T from filter_subset _ _)
    have even := F.endpoints_even T c
    have term := single_le_sum
      (f := fun i => (F.ends T i).card * ((F.ends T i).card - 2))
      (fun _ _ => Nat.zero_le _) (mem_univ c)
    rw [← F.collision_mass] at term
    have excl : (F.ends T c).card ≠ 6 := by
      intro eq
      rw [eq] at term
      omega
    omega
  have relation := F.relation ht
  rw [size, nc] at relation
  have eq := F.collisions_eq_doubles ht
  exact no ⟨size, ht, by omega⟩

/-- The reduction on twelve ordinary vertices, conditional only on the
six-set colour bound and the absence of an ordinary core. -/
theorem no_core_twelve (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 12)
    (miss : ∀ A ⊆ O, A.card = 6 → 2 ≤ (F.missing A).card)
    (no : ∀ A ⊆ O, ¬ F.Core A) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card = 7 ∧
      ∀ A ⊆ B, A.card = 6 → (F.collisions A).card = 3 :=
  F.exact_seven_of_twelve nv nc size (fun A sub card =>
    F.six_without_core nc card (miss A sub card) (no A sub))

end WildFour.Factorization
