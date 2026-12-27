import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Counting projections of a finite relation

A state in the six-coordinate ordering argument bounds a projection by a
product of support sizes and one factor of the alphabet size for each free
coordinate. Here the coordinate type is arbitrary. This module proves the
state transitions and the bound at the full set. The finite search for the
order obstruction and the transfer to hypergraphs are separate arguments.
-/

namespace GeneralizedStars

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Keep the coordinates in `S` and use zero elsewhere. -/
def project (S : Finset V) (t : V → ℕ) : V → ℕ :=
  fun y => if y ∈ S then t y else 0

omit [Fintype V] in
private theorem project_twice {S T : Finset V} (h : S ⊆ T) (t : V → ℕ) :
    project S (project T t) = project S t := by
  funext y
  by_cases hy : y ∈ S
  · simp [project, hy, h hy]
  · simp [project, hy]

variable (R : Finset (V → ℕ))

/-- The conditional support of `x` over each realized projection on `S` has
size at most `d`. Unrealized projections have an empty fiber. -/
def SupportLE (S : Finset V) (x : V) (d : ℕ) : Prop :=
  ∀ p, ((R.filter fun t => project S t = p).image fun t => t x).card ≤ d

/-- The projection bound for a multiset of support costs `L`. -/
def State (n : ℕ) (S : Finset V) (L : Multiset ℕ) : Prop :=
  (R.image (project S)).card ≤ n ^ (S.card - L.card) * L.prod

variable {R} {S T : Finset V} {x : V} {d e n : ℕ} {L : Multiset ℕ}

/-- Larger conditioning sets and larger bounds preserve a support test. -/
theorem SupportLE.mono (h : SupportLE R S x d) (hST : S ⊆ T) (hde : d ≤ e) :
    SupportLE R T x e := by
  intro p
  apply le_trans _ ((h (project S p)).trans hde)
  apply card_le_card
  apply image_mono
  intro t ht
  obtain ⟨hr, he⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hr, by rw [← he, project_twice hST]⟩

/-- Each projected tuple has at most `d` extensions to one more coordinate. -/
theorem SupportLE.extend (h : SupportLE R S x d) :
    (R.image (project (insert x S))).card ≤ (R.image (project S)).card * d := by
  have hf : Set.MapsTo (project S) (R.image (project (insert x S))) (R.image (project S)) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    rw [project_twice (subset_insert x S)]
    exact mem_image_of_mem _ hu
  rw [card_eq_sum_card_fiberwise hf]
  change _ ≤ (R.image (project S)).card • d
  apply sum_le_card_nsmul
  intro p _
  apply le_trans _ (h p)
  apply card_le_card_of_injOn (fun t => t x)
  · intro t ht
    obtain ⟨hm, hp⟩ := mem_filter.mp ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
    rw [project_twice (subset_insert x S)] at hp
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hp⟩, by simp [project]⟩
  · intro t ht u hu he
    obtain ⟨ht, hp⟩ := mem_filter.mp ht
    obtain ⟨hu, hq⟩ := mem_filter.mp hu
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    obtain ⟨w, _, rfl⟩ := mem_image.mp hu
    funext i
    by_cases hi : i = x
    · subst i
      exact he
    by_cases hs : i ∈ S
    · simpa [project, hs] using congrFun (hp.trans hq.symm) i
    · simp [project, hi, hs]

/-- The empty projection has at most one tuple. -/
theorem state_empty (R : Finset (V → ℕ)) (n : ℕ) : State R n ∅ 0 := by
  simp only [State, card_empty, Multiset.card_zero, Nat.sub_zero, pow_zero,
    Multiset.prod_zero, mul_one]
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨u, _, rfl⟩ := mem_image.mp ha
  obtain ⟨v, _, rfl⟩ := mem_image.mp hb
  funext i
  simp [project]

/-- Appending a constrained coordinate adds its support cost to the multiset. -/
theorem State.constrained (s : State R n S L) (hx : x ∉ S) (h : SupportLE R S x d) :
    State R n (insert x S) (d ::ₘ L) := by
  unfold State at *
  rw [card_insert_of_notMem hx, Multiset.card_cons, Nat.add_sub_add_right, Multiset.prod_cons]
  exact h.extend.trans ((Nat.mul_le_mul_right d s).trans_eq (by ac_rfl))

/-- Appending an unrestricted coordinate contributes at most `n`. -/
theorem State.free (s : State R n S L) (hx : x ∉ S) (hl : L.card ≤ S.card)
    (hn : ∀ t ∈ R, t x < n) : State R n (insert x S) L := by
  have h : SupportLE R S x n := by
    intro p
    rw [← card_range n]
    apply card_le_card
    exact image_subset_iff.mpr fun t ht => mem_range.mpr (hn t (mem_filter.mp ht).1)
  unfold State at *
  rw [card_insert_of_notMem hx, show S.card + 1 - L.card = S.card - L.card + 1 by omega,
    pow_succ]
  exact h.extend.trans ((Nat.mul_le_mul_right n s).trans_eq (by ac_rfl))

/-- On the full coordinate set the state bounds the original relation. -/
theorem State.full (s : State R n univ L) :
    R.card ≤ n ^ (Fintype.card V - L.card) * L.prod := by
  have hu : project (univ : Finset V) = id := by
    funext t i
    simp [project]
  simpa [State, hu] using s

end GeneralizedStars
