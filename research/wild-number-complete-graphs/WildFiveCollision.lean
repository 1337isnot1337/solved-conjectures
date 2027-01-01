import WildFourBase
import Mathlib.Data.Finset.Prod

/-!
# Collision counts in a one-factorization

A collision is a pair of disjoint edges of the same colour. In a matching
the colour and the four endpoints determine both edges uniquely.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)

/-- Colour and four-set of endpoints, retaining different colours on
the same four vertices as different collisions. -/
def collisions (T : Finset V) : Finset (C × Finset V) :=
  (univ ×ˢ T.powersetCard 4).filter fun p => F.ends p.2 p.1 = p.2

theorem mem_collisions {T A : Finset V} {c : C} :
    (c, A) ∈ F.collisions T ↔ (A ⊆ T ∧ A.card = 4) ∧ F.ends A c = A := by
  simp [collisions, mem_powersetCard]

section Matching
omit [Fintype C]

/-- Choose an ordered pair of endpoints from different edges of c. -/
private def roots (c : C) (A : Finset V) : Finset (V × V) :=
  (A ×ˢ A).filter fun p => p.2 ∉ ({p.1, F.mate c p.1} : Finset V)

private theorem mem_roots {c : C} {A : Finset V} {p : V × V} :
    p ∈ F.roots c A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 ≠ p.1 ∧ p.2 ≠ F.mate c p.1 := by
  simp [roots, not_or, and_assoc]

private theorem roots_card {c : C} {A : Finset V} (closed : ∀ x ∈ A, F.mate c x ∈ A) :
    (F.roots c A).card = A.card * (A.card - 2) := by
  unfold roots
  rw [card_filter, sum_product]
  refine sum_const_nat fun x hx => ?_
  change (∑ y ∈ A, if y ∉ ({x, F.mate c x} : Finset V) then 1 else 0) = _
  rw [← card_filter, filter_notMem_eq_sdiff, card_sdiff_of_subset (by
    simp [insert_subset_iff, hx, closed x hx]), card_pair (F.ne c x).symm]

private def block (c : C) (p : V × V) : Finset V :=
  {p.1, F.mate c p.1, p.2, F.mate c p.2}

private theorem block_card {c : C} {A : Finset V} {p : V × V} (hp : p ∈ F.roots c A) :
    (F.block c p).card = 4 := by
  obtain ⟨_, _, ne, out⟩ := (F.mem_roots).mp hp
  have other : p.1 ≠ F.mate c p.2 := fun e => out ((F.invol c p.2).symm.trans
    (congrArg (F.mate c) e.symm))
  simp [block, (F.ne c p.1).symm, (F.ne c p.2).symm, ne.symm, other,
    out.symm, (F.mate_inj c).ne ne.symm]

private theorem closed_iff {c : C} {A : Finset V} :
    F.ends A c = A ↔ ∀ x ∈ A, F.mate c x ∈ A := by
  constructor
  · intro eq x hx
    exact (mem_filter.mp (show x ∈ F.ends A c from eq.symm ▸ hx)).2
  intro h
  exact filter_true_of_mem h

private theorem block_closed (c : C) (p : V × V) :
    F.ends (F.block c p) c = F.block c p := by
  apply F.closed_iff.mpr
  intro x hx
  simp only [block, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [block, F.invol]

private theorem block_subset {c : C} {A : Finset V}
    (closed : ∀ x ∈ A, F.mate c x ∈ A) {p : V × V} (hp : p ∈ F.roots c A) :
    F.block c p ⊆ A := by
  obtain ⟨hx, hy, _⟩ := F.mem_roots.mp hp
  simp [block, insert_subset_iff, hx, hy, closed _ hx, closed _ hy]

/-- Four-subsets covered by two edges of a fixed matching. -/
def pairs (T : Finset V) (c : C) :=
  (T.powersetCard 4).filter fun A => F.ends A c = A

private theorem block_fibre {T A : Finset V} {c : C} (ha : A ∈ F.pairs T c) :
    (F.roots c (F.ends T c)).filter (fun p => F.block c p = A) = F.roots c A := by
  obtain ⟨hA, eq⟩ := mem_filter.mp ha
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hA
  have closed := F.closed_iff.mp eq
  have inc : A ⊆ F.ends T c := fun x hx => mem_filter.mpr ⟨sub hx, sub (closed x hx)⟩
  ext p
  rw [mem_filter]
  constructor
  · rintro ⟨hp, rfl⟩
    exact F.mem_roots.mpr ⟨by simp [block], by simp [block], (F.mem_roots.mp hp).2.2⟩
  intro hp
  obtain ⟨hx, hy, rest⟩ := F.mem_roots.mp hp
  refine ⟨F.mem_roots.mpr ⟨inc hx, inc hy, rest⟩, ?_⟩
  exact eq_of_subset_of_card_le (F.block_subset closed hp) (by rw [size, F.block_card hp])

/-- Choosing an ordered pair of endpoints from different matching edges
counts each collision eight times, with four choices for the first
endpoint and two for the second. -/
theorem pairs_count (T : Finset V) (c : C) :
    8 * (F.pairs T c).card = (F.ends T c).card * ((F.ends T c).card - 2) := by
  have closed (x : V) (hx : x ∈ F.ends T c) : F.mate c x ∈ F.ends T c := by
    obtain ⟨h, m⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m, by rwa [F.invol]⟩
  have maps : Set.MapsTo (F.block c) (F.roots c (F.ends T c) : Set (V × V)) (F.pairs T c) := by
    intro p hp
    have sub : F.block c p ⊆ T := (F.block_subset closed hp).trans (filter_subset _ _)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub, F.block_card hp⟩, F.block_closed c p⟩
  rw [← F.roots_card closed, card_eq_sum_card_fiberwise maps, Nat.mul_comm]
  symm
  apply sum_const_nat
  intro A ha
  obtain ⟨h, eq⟩ := mem_filter.mp ha
  rw [F.block_fibre ha, F.roots_card (F.closed_iff.mp eq), (mem_powersetCard.mp h).2]

end Matching

/-- Sum the ordered-pair count over all colours. No restriction on the
number of edges of any one colour is needed. -/
theorem collision_mass (T : Finset V) :
    8 * (F.collisions T).card = ∑ c, (F.ends T c).card * ((F.ends T c).card - 2) := by
  have card : (F.collisions T).card = ∑ c, (F.pairs T c).card := by
    simp only [collisions, pairs, card_filter, sum_product]
  rw [card, mul_sum]
  exact sum_congr rfl fun c _ => F.pairs_count T c

omit [Fintype C] in
/-- Each matching edge contributes two endpoints. -/
theorem endpoints_even (T : Finset V) (c : C) : (F.ends T c).card % 2 = 0 := by
  induction T using Finset.induction_on with
  | empty => simp [ends]
  | @insert x T hx ih =>
    rw [F.insert_count hx c]
    split <;> omega

omit [Fintype C] in
theorem endpoints_range [Fintype V] (T : Finset V) (c : C) :
    2 * T.card ≤ (F.ends T c).card + Fintype.card V ∧ (F.ends T c).card ≤ T.card := by
  have sub : F.ends T c ⊆ T := filter_subset _ _
  have bound : (T \ F.ends T c).card ≤ Tᶜ.card := by
    apply card_le_card_of_injOn (F.mate c) _ (F.mate_inj c).injOn
    intro x hx
    obtain ⟨h, out⟩ := mem_sdiff.mp hx
    exact mem_compl.mpr (fun m => out (mem_filter.mpr ⟨h, m⟩))
  rw [card_compl] at bound
  have := card_sdiff_add_card_eq_card sub
  have := card_le_univ T
  exact ⟨by omega, card_le_card sub⟩

private theorem collision_linear (T : Finset V) (p q : ℕ)
    (h : ∀ c, (F.ends T c).card * ((F.ends T c).card - 2) + q ≤ p * (F.ends T c).card) :
    8 * (F.collisions T).card + Fintype.card C * q ≤ p * (T.card * (T.card - 1)) := by
  have total := sum_le_sum (s := (univ : Finset C)) fun c _ => h c
  rw [sum_add_distrib, ← F.collision_mass, sum_const_nat (m := q) (fun _ _ => rfl),
    card_univ, ← mul_sum, F.mass] at total
  exact total

variable [Fintype V]

/-- In an eleven-set each colour covers 6, 8 or 10 vertices. The chord
through the endpoint values of n(n−2) gives the total bound 80. -/
theorem collision_bound_eleven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {T : Finset V} (sz : T.card = 11) : (F.collisions T).card ≤ 80 := by
  have total := F.collision_linear T 14 60 (by
    intro c
    have := F.endpoints_range T c
    have := F.endpoints_even T c
    rcases (show (F.ends T c).card = 6 ∨ (F.ends T c).card = 8 ∨
      (F.ends T c).card = 10 by omega) with h | h | h <;> rw [h]
    decide)
  rw [nc, sz] at total
  omega

/-- In a twelve-set each colour covers 8, 10 or 12 vertices. The
corresponding chord gives the total bound 117. -/
theorem collision_bound_twelve (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {T : Finset V} (sz : T.card = 12) : (F.collisions T).card ≤ 117 := by
  have total := F.collision_linear T 18 96 (by
    intro c
    have := F.endpoints_range T c
    have := F.endpoints_even T c
    rcases (show (F.ends T c).card = 8 ∨ (F.ends T c).card = 10 ∨
      (F.ends T c).card = 12 by omega) with h | h | h <;> rw [h]
    decide)
  rw [nc, sz] at total
  omega

end WildFour.Factorization
