import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-!
# Erdős #866: definitions and the lower-bound construction

* `InD pos x` : `x` belongs to the summand domain `D` (`pos = false` : `D = ℤ`,
  `pos = true` : `D = ℤ_{>0}`).
* `Witness pos k A X` : `X` is a set of `k` distinct members of `D` all of whose pairwise
  sums (of distinct members) lie in `A`.
* `Avoids pos k A` : no such witness exists.
* `maxAvoid pos k N` : the largest size of an avoiding subset of `[1,2N]`.
* `T pos k N := maxAvoid pos k N - N + 1` (an integer); `T_spec` proves that it is the least
  integer `t` such that every subset of `[1,2N]` of size at least `N + t` contains all pairwise
  sums of some `k` distinct members of `D` (van Doorn's `g_k`, `h_k`).
* `F pos s n` : the largest size of `B ⊆ [1,n]` with no `s` distinct members of `D` whose
  pairwise sums all lie in `2·B`.
-/

namespace Erdos866PairwiseSums

open Finset

/-- Membership in the summand domain: all integers (`pos = false`) or positive integers. -/
def InD (pos : Bool) (x : ℤ) : Prop := pos = true → 0 < x

/-- `X` consists of `k` distinct members of `D` whose pairwise sums all lie in `A`. -/
def Witness (pos : Bool) (k : ℕ) (A : Finset ℤ) (X : Finset ℤ) : Prop :=
  X.card = k ∧ (∀ x ∈ X, InD pos x) ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ∈ A

/-- `A` contains the pairwise sums of no `k` distinct members of `D`. -/
def Avoids (pos : Bool) (k : ℕ) (A : Finset ℤ) : Prop := ∀ X, ¬ Witness pos k A X

/-- The dilate `2·B = {2b : b ∈ B}`. -/
def dil (B : Finset ℤ) : Finset ℤ := B.image (fun b => 2 * b)

open Classical in
/-- Largest size of a subset of `[1,2N]` avoiding `k` summands. -/
noncomputable def maxAvoid (pos : Bool) (k N : ℕ) : ℕ :=
  ((Icc (1 : ℤ) (2 * N)).powerset.filter (Avoids pos k)).sup card

/-- The threshold `T_k(N)`: least `t` such that every subset of `[1,2N]` of size `≥ N + t`
contains all pairwise sums of some `k` distinct members of `D` (see `T_spec`). -/
noncomputable def T (pos : Bool) (k N : ℕ) : ℤ := (maxAvoid pos k N : ℤ) - N + 1

open Classical in
/-- `F_s(n)`: largest size of `B ⊆ [1,n]` such that no `s` distinct members of `D`
have all pairwise sums in `2·B`. -/
noncomputable def F (pos : Bool) (s n : ℕ) : ℕ :=
  ((Icc (1 : ℤ) n).powerset.filter (fun B => Avoids pos s (dil B))).sup card

lemma avoids_empty (pos : Bool) {k : ℕ} (hk : 2 ≤ k) : Avoids pos k ∅ := by
  rintro X ⟨hc, -, hs⟩
  have : 1 < X.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 this
  exact absurd (hs x hx y hy hxy) (Finset.notMem_empty _)

lemma Avoids.mono {pos : Bool} {k : ℕ} {A A' : Finset ℤ} (h : Avoids pos k A) (hA : A' ⊆ A) :
    Avoids pos k A' := by
  rintro X ⟨hc, hd, hs⟩
  exact h X ⟨hc, hd, fun x hx y hy hxy => hA (hs x hx y hy hxy)⟩

lemma card_le_maxAvoid {pos : Bool} {k N : ℕ} {A : Finset ℤ} (hA : A ⊆ Icc 1 (2 * N))
    (h : Avoids pos k A) : A.card ≤ maxAvoid pos k N := by
  classical
  unfold maxAvoid
  exact Finset.le_sup (f := card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hA, h⟩)

lemma exists_maxAvoid (pos : Bool) {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ A ⊆ Icc (1 : ℤ) (2 * N), Avoids pos k A ∧ A.card = maxAvoid pos k N := by
  classical
  have hne : ((Icc (1 : ℤ) (2 * N)).powerset.filter (Avoids pos k)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, avoids_empty pos hk⟩⟩
  obtain ⟨A, hA, hAc⟩ := Finset.exists_mem_eq_sup _ hne card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  unfold maxAvoid
  convert hAc.symm

lemma card_le_F {pos : Bool} {s n : ℕ} {B : Finset ℤ} (hB : B ⊆ Icc 1 n)
    (h : Avoids pos s (dil B)) : B.card ≤ F pos s n := by
  classical
  unfold F
  exact Finset.le_sup (f := card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB, h⟩)

lemma exists_F (pos : Bool) {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    ∃ B ⊆ Icc (1 : ℤ) n, Avoids pos s (dil B) ∧ B.card = F pos s n := by
  classical
  have hne : ((Icc (1 : ℤ) n).powerset.filter (fun B => Avoids pos s (dil B))).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by
      simpa [dil] using avoids_empty pos hs⟩⟩
  obtain ⟨B, hB, hBc⟩ := Finset.exists_mem_eq_sup _ hne card
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, hB.1, hB.2, ?_⟩
  unfold F
  convert hBc.symm

/-- `T pos k N` is the least integer `t` such that every subset of `[1,2N]` of size at least
`N + t` contains all pairwise sums of some `k` distinct members of `D`. -/
theorem T_spec (pos : Bool) {k : ℕ} (hk : 2 ≤ k) (N : ℕ) (t : ℤ) :
    (∀ A ⊆ Icc (1 : ℤ) (2 * N), (N : ℤ) + t ≤ A.card → ¬ Avoids pos k A) ↔ T pos k N ≤ t := by
  constructor
  · intro h
    obtain ⟨A, hA, hav, hc⟩ := exists_maxAvoid pos hk N
    by_contra hlt
    push Not at hlt
    exact h A hA (by unfold T at hlt; omega) hav
  · intro h A hA hc hav
    have := card_le_maxAvoid hA hav
    unfold T at h
    omega

/-- The odd numbers `1, 3, …, 2N-1`. -/
def odds (N : ℕ) : Finset ℤ := (range N).image (fun i : ℕ => 2 * (i : ℤ) + 1)

lemma mem_odds {N : ℕ} {x : ℤ} : x ∈ odds N ↔ 1 ≤ x ∧ x ≤ 2 * N ∧ x % 2 = 1 := by
  unfold odds
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨((x - 1) / 2).toNat, ?_, ?_⟩ <;> omega

lemma card_odds (N : ℕ) : (odds N).card = N := by
  unfold odds
  rw [card_image_of_injective _ (by intro a b h; simp at h; omega), card_range]

/-! ### The lower bound `F_s(⌈N/2⌉) + 1 ≤ T_{s+2}(N)` -/

/-- The construction `A = {1,3,…,2N-1} ∪ {4b-2 : b ∈ B}`. -/
def lowerSet (N : ℕ) (B : Finset ℤ) : Finset ℤ := odds N ∪ B.image (fun b => 4 * b - 2)

lemma lowerSet_avoids {pos : Bool} {s N : ℕ} {B : Finset ℤ}
    (hB : Avoids pos s (dil B)) : Avoids pos (s + 2) (lowerSet N B) := by
  classical
  rintro X ⟨hc, hd, hs⟩
  have memA : ∀ z ∈ lowerSet N B, z % 2 = 1 ∨ ∃ b ∈ B, z = 4 * b - 2 := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · exact Or.inl (mem_odds.1 h).2.2
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨b, hb, rfl⟩
  -- at most two even summands
  have hev : (X.filter (fun x => x % 2 = 0)).card ≤ 2 := by
    by_contra hlt
    push Not at hlt
    have hmap : ∀ x ∈ X.filter (fun x => x % 2 = 0), x % 4 ∈ ({0, 2} : Finset ℤ) := by
      intro x hx
      have := (Finset.mem_filter.1 hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    obtain ⟨x, hx, y, hy, hxy, hm⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simpa using hlt) hmap
    have hx' := Finset.mem_filter.1 hx
    have hy' := Finset.mem_filter.1 hy
    rcases memA _ (hs x hx'.1 y hy'.1 hxy) with h | ⟨b, -, hb⟩ <;> omega
  have hodd : s ≤ (X.filter (fun x => x % 2 = 1)).card := by
    have := Finset.card_filter_add_card_filter_not (s := X) (fun x => x % 2 = 1)
    have h2 : X.filter (fun x => ¬ x % 2 = 1) = X.filter (fun x => x % 2 = 0) := by
      apply Finset.filter_congr; intro x _; omega
    rw [h2] at this
    omega
  obtain ⟨Y, hYX, hYc⟩ := Finset.exists_subset_card_eq hodd
  have hYodd : ∀ y ∈ Y, y ∈ X ∧ y % 2 = 1 := fun y hy => Finset.mem_filter.1 (hYX hy)
  apply hB (Y.image (fun y => (y + 1) / 2))
  refine ⟨?_, ?_, ?_⟩
  · rw [card_image_of_injOn, hYc]
    intro a ha b hb hab
    have := (hYodd a ha).2; have := (hYodd b hb).2
    simp only at hab
    omega
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    intro hp
    have := hd y (hYodd y hy).1 hp
    omega
  · intro z hz w hw hzw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hw
    have h1 := (hYodd y hy).2
    have h2 := (hYodd y' hy').2
    have hne : y ≠ y' := by rintro rfl; exact hzw rfl
    rcases memA _ (hs y (hYodd y hy).1 y' (hYodd y' hy').1 hne) with h | ⟨b, hb, he⟩
    · omega
    · exact Finset.mem_image.2 ⟨b, hb, by omega⟩

lemma lowerSet_sub {N : ℕ} {B : Finset ℤ} (hB : B ⊆ Icc 1 ((N + 1) / 2 : ℕ)) :
    lowerSet N B ⊆ Icc 1 (2 * N) := by
  intro z hz
  rcases Finset.mem_union.1 hz with h | h
  · have := mem_odds.1 h
    exact Finset.mem_Icc.2 ⟨this.1, this.2.1⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    have := Finset.mem_Icc.1 (hB hb)
    have h2 : ((((N + 1) / 2 : ℕ)) : ℤ) * 2 ≤ N + 1 := by
      have := Nat.div_mul_le_self (N + 1) 2
      exact_mod_cast this
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

lemma card_lowerSet (N : ℕ) (B : Finset ℤ) : (lowerSet N B).card = N + B.card := by
  unfold lowerSet
  rw [card_union_of_disjoint, card_odds, card_image_of_injective _ (by intro a b h; simp at h; omega)]
  rw [Finset.disjoint_left]
  intro z hz hz'
  have := (mem_odds.1 hz).2.2
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hz'
  omega

/-- **General lower bound** (both conventions): for `s ≥ 2`,
`F_s(⌈N/2⌉) + 1 ≤ T_{s+2}(N)`. -/
theorem F_add_one_le_T (pos : Bool) {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    (F pos s ((N + 1) / 2) : ℤ) + 1 ≤ T pos (s + 2) N := by
  obtain ⟨B, hB, hav, hc⟩ := exists_F pos hs ((N + 1) / 2)
  have h := card_le_maxAvoid (lowerSet_sub hB) (lowerSet_avoids (N := N) hav)
  rw [card_lowerSet, hc] at h
  unfold T
  omega

end Erdos866PairwiseSums
