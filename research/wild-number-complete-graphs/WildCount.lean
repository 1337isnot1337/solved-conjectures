import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# From local prices and path costs to six starts

The finite incidence hypotheses are explicit. The interpretation of a path, a slot and
an extension in a one-factorization is the written part of the argument.
-/

namespace WildCount
open Finset

/-- Across the high-scoring extensions, the total charge on each slot is at most
its capacity. This includes the two absent colours as one pooled slot. -/
theorem chargeBound {Y J : Type} (high : Finset Y) (slots : Finset J)
    (charge : Y → J → ℕ) (cap : J → ℕ) (t n : ℕ)
    (cost : ∀ y ∈ high, t ≤ ∑ j ∈ slots, charge y j)
    (capacity : ∀ j ∈ slots, (∑ y ∈ high, charge y j) ≤ cap j)
    (budget : (∑ j ∈ slots, cap j) < (n + 1) * t) :
    high.card ≤ n := by
  have h : high.card * t < (n + 1) * t := calc
    _ = ∑ _ ∈ high, t := by simp
    _ ≤ ∑ y ∈ high, ∑ j ∈ slots, charge y j := sum_le_sum cost
    _ = ∑ j ∈ slots, ∑ y ∈ high, charge y j := sum_comm
    _ ≤ ∑ j ∈ slots, cap j := sum_le_sum capacity
    _ < _ := budget
  by_contra! h'
  exact (not_lt_of_ge (Nat.mul_le_mul_right t h')) h

/-- Summing the lower path bound cancels the centred cost. Each five-set
has the same number of preimages under the map forgetting order and the last vertex. -/
theorem incidences {P X : Type} [DecidableEq X]
    (paths : Finset P) (cores : Finset X) (core : P → X)
    (w : X → ℤ) (cost : P → ℤ) (size : paths.card = 3603600)
    (maps : ∀ p ∈ paths, core p ∈ cores)
    (fibres : ∀ x ∈ cores, (paths.filter fun p => core p = x).card = 1200)
    (centred : ∑ p ∈ paths, cost p = 0)
    (bound : ∀ p ∈ paths, 83978 ≤ cost p + 10000000 * w (core p)) :
    26 ≤ ∑ x ∈ cores, w x := by
  have hw : (∑ p ∈ paths, w (core p)) = 1200 * ∑ x ∈ cores, w x := by
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    calc
      _ = ∑ _ ∈ paths.filter (fun p => core p = x), w x := by
        exact sum_congr rfl fun p hp => congrArg w (mem_filter.mp hp).2
      _ = _ := by simp [fibres x hx]
  have h := sum_le_sum bound
  rw [sum_const, size, sum_add_distrib, centred, ← mul_sum, hw] at h
  norm_num at h
  omega

/-- If all six deletions have at most two doubles then each has exactly two.
Here t counts doubles before deletion and h counts those meeting the root. -/
theorem tight {X : Type} (D : Finset X) (d : X → ℕ) (h t : ℕ)
    (card : D.card = 6) (many : 6 ≤ t) (small : ∀ x ∈ D, d x ≤ 2)
    (hits : ∑ x ∈ D, d x = 2*t + h) :
    h = 0 ∧ t = 6 ∧ ∀ x ∈ D, d x = 2 := by
  have upper := sum_le_sum small
  simp [card] at upper
  refine ⟨by omega, by omega, ?_⟩
  intro x hx
  by_contra ne
  have lt : ∑ y ∈ D, d y < ∑ _ ∈ D, (2 : ℕ) :=
    sum_lt_sum small ⟨x, hx, lt_of_le_of_ne (small x hx) ne⟩
  simp [card] at lt
  omega

/-- An ordinary two-double core can pay one unit per extension. All
other contributing cores pay two. If six cores contribute to a start,
the preceding lemma puts all six in the first class. -/
theorem sixStarts {X Y : Type} [DecidableEq Y]
    (cores : Finset X) (starts : Finset Y) (extensions : X → Finset Y)
    (w fee : X → ℤ)
    (mass : 26 ≤ ∑ x ∈ cores, w x)
    (enough : ∀ x ∈ cores, 2 * w x ≤ (extensions x).card * fee x)
    (maps : ∀ x ∈ cores, extensions x ⊆ starts)
    (maxFee : ∀ x ∈ cores, fee x ≤ 2)
    (mult : ∀ y ∈ starts, (cores.filter fun x => y ∈ extensions x).card ≤ 6)
    (full : ∀ y ∈ starts, (cores.filter fun x => y ∈ extensions x).card = 6 →
      ∀ x ∈ cores, y ∈ extensions x → fee x = 1) :
    6 ≤ starts.card := by
  have bound (y : Y) (hy : y ∈ starts) :
      ∑ x ∈ cores, (if y ∈ extensions x then fee x else 0) ≤ 10 := by
    rw [← sum_filter]
    by_cases he : (cores.filter fun x => y ∈ extensions x).card = 6
    · have h : ∀ x ∈ cores.filter (fun x => y ∈ extensions x), fee x = 1 :=
        fun x hx => full y hy he x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      rw [sum_congr rfl h]
      simp [he]
    · have h : ∀ x ∈ cores.filter (fun x => y ∈ extensions x), fee x ≤ 2 :=
        fun x hx => maxFee x (mem_filter.mp hx).1
      refine (sum_le_sum h).trans ?_
      have := mult y hy
      simp
      omega
  have h : 2 * (∑ x ∈ cores, w x) ≤ (starts.card : ℤ) * 10 := calc
    _ = ∑ x ∈ cores, 2 * w x := mul_sum _ _ _
    _ ≤ ∑ x ∈ cores, (extensions x).card * fee x := sum_le_sum enough
    _ = ∑ x ∈ cores, ∑ y ∈ starts, if y ∈ extensions x then fee x else 0 := by
      refine sum_congr rfl fun x hx => ?_
      have he : starts.filter (· ∈ extensions x) = extensions x := by
        ext y
        exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨maps x hx h, h⟩⟩
      rw [← sum_filter, he]
      simp
    _ = ∑ y ∈ starts, ∑ x ∈ cores, if y ∈ extensions x then fee x else 0 := sum_comm
    _ ≤ ∑ _ ∈ starts, (10 : ℤ) := sum_le_sum bound
    _ = _ := by simp
  omega

/-- Any choice of six exterior vertices includes at least two of the
six mates in a colour absent from the core. -/
theorem twoUses {X : Type} [DecidableEq X] (outside stars mates : Finset X)
    (n : outside.card = 10) (a : stars ⊆ outside) (b : mates ⊆ outside)
    (s : stars.card = 6) (m : mates.card = 6) :
    2 ≤ (stars ∩ mates).card := by
  have h := card_le_card (union_subset a b)
  have eq := card_union_add_card_inter stars mates
  omega

/-- The forced-edge rejection used by the pair search. A proper
colouring at the common endpoint gives an injective colour function. -/
theorem noRepeatedForced {V C : Type} (domain : V → Finset C)
    (colour : V → C) (inj : Function.Injective colour)
    (allowed : ∀ v, colour v ∈ domain v) {x y : V} (ne : x ≠ y) (c : C)
    (hx : domain x = {c}) (hy : domain y = {c}) : False := by
  have left := allowed x
  have right := allowed y
  rw [hx, mem_singleton] at left
  rw [hy, mem_singleton] at right
  exact ne (inj (left.trans right.symm))

/-- The core and k star centres have 6+k points. In a fixed colour,
list each possible internal edge in at least one orientation. An
injective mate map can send at most 10-k points outside. -/
theorem colourCapacity {V : Type} [DecidableEq V] (inside outside : Finset V)
    (k : ℕ) (size : inside.card = 6 + k) (total : inside.card + outside.card = 16)
    (mate : V → V) (inj : Function.Injective mate) (options : Finset (V × V))
    (covers : ∀ x ∈ inside, mate x ∈ outside ∨
      (x, mate x) ∈ options ∨ (mate x, x) ∈ options) :
    k ≤ options.card + 2 := by
  let ends := options.image Prod.fst ∪ options.image Prod.snd
  have bound : ends.card ≤ options.card + options.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have sub : inside.image mate ⊆ outside ∪ ends := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rcases covers x hx with h | h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem Prod.snd h))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem Prod.fst h))
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj] at h
  omega

/-- Incident joins whose allowed colours all lie in a palette cannot
outnumber that palette. This includes the two-colour test. -/
theorem paletteBound {V C : Type} [DecidableEq C] (neighbours : Finset V)
    (palette : Finset C) (colour : V → C) (inj : Set.InjOn colour neighbours)
    (allowed : ∀ x ∈ neighbours, colour x ∈ palette) :
    neighbours.card ≤ palette.card := by
  rw [← card_image_of_injOn inj]
  exact card_le_card (image_subset_iff.mpr allowed)

/-- Select one exterior vertex from every successful six-set. If every
pool of r valid vertices gives a success using only exterior vertices
from that pool, at most r-1 vertices are outside the selected image. -/
theorem manyStarts {X Y : Type} [DecidableEq X] (valid : Finset X)
    (starts : Finset Y) (select : Y → X) (r : ℕ)
    (covers : ∀ pool ⊆ valid, pool.card = r → ∃ y ∈ starts, select y ∈ pool) :
    valid.card < starts.card + r := by
  let used := starts.image select
  have h : (valid \ used).card < r := by
    by_contra! le
    obtain ⟨pool, sub, size⟩ := exists_subset_card_eq le
    obtain ⟨y, hy, sy⟩ := covers pool (sub.trans sdiff_subset) size
    exact (mem_sdiff.mp (sub sy)).2 (mem_image_of_mem select hy)
  have sub : valid ⊆ used ∪ (valid \ used) := by
    intro x hx
    by_cases hu : x ∈ used
    · exact mem_union_left _ hu
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hu⟩)
  exact lt_of_le_of_lt ((card_le_card sub).trans (card_union_le _ _))
    (Nat.add_lt_add_of_le_of_lt card_image_le h)

end WildCount
