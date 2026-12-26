import WildElevenBound

/-!
# Conditional reduction to six winning deletions

`RichSix` records the consequence needed from the prior fourteen-colour
and rainbow-six results. The three fields of `SevenTests` are precisely
the ordinary, tripled-colour and uniform-weight seven-set conclusions.
All four inputs are hypotheses. The finite searches are external.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)

/-- The colours with three matching edges inside the given set. -/
def triples (B : Finset V) : Finset C := univ.filter fun c => (F.ends B c).card = 6

/-- Only the existence of one winner is needed when the fifteen edges
of a six-set use fourteen or fifteen different colours. -/
def RichSix (W : V → Prop) : Prop :=
  ∀ A : Finset V, A.card = 6 → (F.missing A).card ≤ 1 → ∃ x ∈ A, W x

/-- The hypotheses place no bound on the winners outside the seven-set. -/
structure SevenTests (W : V → Prop) : Prop where
  ordinary : ∀ B : Finset V, B.card = 7 → F.NoTriple B →
    ((F.doubles B).card = 6 ∨ ((F.doubles B).card = 7 ∧ ∃ A ⊆ B, F.Core A)) →
    ∃ x ∈ B, W x
  tripled : ∀ B : Finset V, B.card = 7 → (F.triples B).card = 1 →
    (F.doubles B).card = 4 → (F.missing B).card = 0 → (∃ A ⊆ B, F.Core A) →
    ∃ x ∈ B, W x
  uniform : ∀ B : Finset V, B.card = 7 →
    (∀ A ⊆ B, A.card = 6 → (F.collisions A).card = 3) → ∃ x ∈ B, W x

omit [Fintype C] in
private theorem seven_range {B : Finset V} (size : B.card = 7) (c : C) :
    (F.ends B c).card = 0 ∨ (F.ends B c).card = 2 ∨
    (F.ends B c).card = 4 ∨ (F.ends B c).card = 6 := by
  have := F.endpoints_even B c
  have := card_le_card (show F.ends B c ⊆ B from filter_subset _ _)
  omega

/-- Every colour used three times adds two repeated occurrences and
three collisions. A double contributes one of each. -/
theorem seven_counts (nc : Fintype.card C = 15) {B : Finset V} (size : B.card = 7) :
    6 + (F.missing B).card = (F.doubles B).card + 2 * (F.triples B).card ∧
    (F.collisions B).card = (F.doubles B).card + 3 * (F.triples B).card := by
  have usage (c : C) :
      (F.ends B c).card + 2 * (if (F.ends B c).card = 0 then 1 else 0) =
      2 + 2 * (if (F.ends B c).card = 4 then 1 else 0) +
      4 * (if (F.ends B c).card = 6 then 1 else 0) := by
    rcases F.seven_range size c with h | h | h | h <;> rw [h] <;> decide
  have weight (c : C) : (F.ends B c).card * ((F.ends B c).card - 2) =
      8 * (if (F.ends B c).card = 4 then 1 else 0) +
      24 * (if (F.ends B c).card = 6 then 1 else 0) := by
    rcases F.seven_range size c with h | h | h | h <;> rw [h] <;> decide
  have u := sum_congr (s₁ := univ) rfl (fun c _ => usage c)
  have w := sum_congr (s₁ := univ) rfl (fun c _ => weight c)
  rw [sum_add_distrib, F.mass, size, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter, ← card_filter,
    sum_const, nsmul_eq_mul, card_univ, nc] at u
  rw [← F.collision_mass, sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter] at w
  unfold missing doubles triples
  omega

theorem seven_cases (nc : Fintype.card C = 15) {B : Finset V} (size : B.card = 7)
    (low : (F.collisions B).card ≤ 7) :
    (F.NoTriple B ∧ ((F.doubles B).card = 6 ∨ (F.doubles B).card = 7)) ∨
    ((F.triples B).card = 1 ∧ (F.doubles B).card = 4 ∧ (F.missing B).card = 0) := by
  obtain ⟨u, w⟩ := F.seven_counts nc size
  by_cases zero : (F.triples B).card = 0
  · refine Or.inl ⟨?_, by omega⟩
    intro c
    have no : (F.ends B c).card ≠ 6 := fun e =>
      notMem_empty c (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨mem_univ _, e⟩ :
        c ∈ F.triples B))
    have := F.seven_range size c
    omega
  · exact Or.inr (by omega)

/-- The three seven-set tests and the prior six-set results suffice for
a winner in every seven-set of weight at most seven. -/
theorem winner_of_seven (nc : Fintype.card C = 15) {W : V → Prop}
    (rich : F.RichSix W) (tests : F.SevenTests W)
    {B : Finset V} (size : B.card = 7) (low : (F.collisions B).card ≤ 7) :
    ∃ x ∈ B, W x := by
  by_cases core : ∃ A ⊆ B, F.Core A
  · rcases F.seven_cases nc size low with ⟨clean, counts⟩ | ⟨t, a, m⟩
    · exact tests.ordinary B size clean (counts.imp_right fun h => ⟨h, core⟩)
    · exact tests.tripled B size t a m core
  by_contra none
  have six (A : Finset V) (sub : A ⊆ B) (sz : A.card = 6) : 3 ≤ (F.collisions A).card := by
    refine F.six_without_core nc sz ?_ (fun h => core ⟨A, sub, h⟩)
    by_contra small
    obtain ⟨x, hx, win⟩ := rich A sz (by omega)
    exact none ⟨x, sub hx, win⟩
  have eq := low.antisymm (F.seven_lower_bound six (Subset.refl B) size)
  exact none (tests.uniform B size (F.exact_seven six (Subset.refl B) size eq))

variable [Fintype V]

theorem winner_of_eleven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {W : V → Prop} (rich : F.RichSix W) (tests : F.SevenTests W)
    {O : Finset V} (size : O.card = 11) : ∃ x ∈ O, W x := by
  obtain ⟨B, sub, sz, low⟩ := F.seven_of_eleven_strong nv nc size
  obtain ⟨x, hx, win⟩ := F.winner_of_seven nc rich tests sz low
  exact ⟨x, sub hx, win⟩

/-- At most ten vertices can be nonwinners. -/
theorem six_of_tests (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {W : V → Prop} (rich : F.RichSix W) (tests : F.SevenTests W) :
    ∃ D : Finset V, D.card = 6 ∧ ∀ x ∈ D, W x := by
  classical
  let winners := univ.filter W
  have many : 6 ≤ winners.card := by
    by_contra few
    have enough : 11 ≤ winnersᶜ.card := by rw [card_compl, nv]; omega
    obtain ⟨O, sub, size⟩ := exists_subset_card_eq enough
    obtain ⟨x, hx, win⟩ := F.winner_of_eleven nv nc rich tests size
    exact mem_compl.mp (sub hx) (mem_filter.mpr ⟨mem_univ _, win⟩)
  obtain ⟨D, sub, size⟩ := exists_subset_card_eq many
  exact ⟨D, size, fun _ h => (mem_filter.mp (sub h)).2⟩

/-- After deleting p, ten distinct unordered pairs can be made wild.
For each colour, every nontrivial cut of the remaining vertices is
crossed by a matching edge of that colour or by a wild pair. -/
def Winning (p : V) : Prop :=
  ∃ E : Finset (Finset V), E.card = 10 ∧
    (∀ e ∈ E, e.card = 2 ∧ p ∉ e) ∧
    ∀ c : C, ∀ A : Finset V, p ∉ A → A.Nonempty → (univ.erase p \ A).Nonempty →
      ∃ x ∈ A, ∃ y ∈ univ.erase p \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E

/-- Conditional six-deletion theorem. Each deletion can use a different
set of ten wild edges. The input hypotheses concern only one factorization. -/
theorem six_winning_deletions (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (rich : F.RichSix F.Winning) (tests : F.SevenTests F.Winning) :
    ∃ D : Finset V, D.card = 6 ∧ ∀ x ∈ D, F.Winning x :=
  F.six_of_tests nv nc rich tests

end WildFour.Factorization
