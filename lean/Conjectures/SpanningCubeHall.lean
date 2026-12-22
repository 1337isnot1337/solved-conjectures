import Conjectures.SpanningCubeLaw
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.InformationTheory.Hamming

/-! # Hall tests for the second placement

The Hall tests are Lemma 3 of Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).
-/

noncomputable section
open scoped Classical
open Finset

namespace SpanningCube

abbrev W (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- The closed ball of radius one, listed without repetition. -/
def ngb (y : W n) : Option (Fin n) → W n
  | none => y
  | some i => Function.update y i (!y i)

lemma ngb_ngb (y : W n) (o : Option (Fin n)) : ngb (ngb y o) o = y := by
  cases o with
  | none => rfl
  | some i => simp [ngb]

lemma ngb_injective (y : W n) : Function.Injective (ngb y) := by
  have h (i : Fin n) : Function.update y i (!y i) ≠ y := fun e => by
    have := congrFun e i
    simp at this
  rintro (_ | i) (_ | j) e
  · rfl
  · exact (h j e.symm).elim
  · exact (h i e).elim
  · by_contra hn
    have ne : i ≠ j := fun e => hn (by rw [e])
    have := congrFun e i
    simp [ngb, Function.update_of_ne ne] at this

lemma dist_ngb (y : W n) (o : Option (Fin n)) : hammingDist y (ngb y o) ≤ 1 := by
  cases o with
  | none => simp [ngb]
  | some i =>
    refine (card_le_card (t := {i}) fun j hj => ?_).trans (card_singleton i).le
    by_contra hn
    simp only [mem_singleton] at hn
    exact (mem_filter.mp hj).2 (by simp [ngb, Function.update_of_ne hn])

/-- The common neighborhood of a tuple of first-side labels. -/
def supp (R : W n → W n → Prop) (g : Option (Fin n) → W n) : Finset (W n) :=
  {v | ∀ o, R (g o) v}

def row (R : W n → W n → Prop) (f : W n → W n) (y : W n) : Finset (W n) :=
  supp R fun o => f (ngb y o)

def cover (R : W n → W n → Prop) {Q : ℕ} (T : Fin Q → Option (Fin n) → W n) : Finset (W n) :=
  univ.biUnion fun j => supp R (T j)

/-- Hall's condition only has to be tested against unions of few lists. -/
theorem representatives {Y V : Type*} [Fintype Y] [Fintype V]
    (hc : Fintype.card Y = Fintype.card V) (H : Y → Finset V) {d q : ℝ} (Q : ℕ) (hq : 0 < q)
    (hqd : q ≤ d) (hQ : (Fintype.card V : ℝ) ≤ Q * q) (h1 : ∀ y, d ≤ #(H y))
    (h2 : ∀ v, d ≤ #{y | v ∈ H y})
    (h3 : ∀ S : Finset Y, S.Nonempty → #S ≤ Q → d ≤ #(S.biUnion H) →
      (#(S.biUnion H) : ℝ) ≤ Fintype.card V - d →
      #{y | (#(H y \ S.biUnion H) : ℝ) < q} ≤ #(S.biUnion H)) :
    ∃ g : Y → V, Function.Injective g ∧ ∀ y, g y ∈ H y := by
  refine (all_card_le_biUnion_card_iff_exists_injective H).mp fun S => ?_
  by_contra bad
  push Not at bad
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    (S.powerset.filter fun C => (#C : ℝ) * q ≤ #(C.biUnion H)) card
    ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hC
  have cap : (#(C.biUnion H) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have full (y : Y) (hy : y ∈ S) : (#(H y \ C.biUnion H) : ℝ) < q := by
    by_contra hn
    push Not at hn
    have hyC : y ∉ C := fun h => by
      rw [sdiff_eq_empty_iff_subset.mpr (subset_biUnion_of_mem H h)] at hn
      simp at hn; linarith
    have := hmax (insert y C) (by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hy hC.1, ?_⟩
      have e : #((insert y C).biUnion H) = #(H y \ C.biUnion H) + #(C.biUnion H) := by
        rw [biUnion_insert, ← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]
      rw [e, card_insert_of_notMem hyC]
      push_cast
      linarith [hC.2])
    rw [card_insert_of_notMem hyC] at this
    omega
  have Cne : C.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨y, hy⟩ := ne
    have := full y hy
    simp only [biUnion_empty, sdiff_empty] at this
    linarith [h1 y]
  have Cq : #C ≤ Q := by
    have : (#C : ℝ) ≤ Q := le_of_mul_le_mul_right (hC.2.trans (cap.trans hQ)) hq
    exact_mod_cast this
  have big : d ≤ #(C.biUnion H) := by
    obtain ⟨y, hy⟩ := Cne
    exact (h1 y).trans (by exact_mod_cast card_le_card (subset_biUnion_of_mem H hy))
  have CS : #(C.biUnion H) ≤ #(S.biUnion H) := card_le_card (biUnion_subset_biUnion_of_subset_left H hC.1)
  have small : (#S : ℝ) ≤ Fintype.card V - d := by
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S.biUnion H := by
      by_contra hn
      push Not at hn
      have : S.biUnion H = univ := eq_univ_of_forall hn
      rw [this, card_univ, ← hc] at bad
      exact absurd (card_le_univ S) (by omega)
    have dis : Disjoint S ({y | v ∈ H y} : Finset Y) := by
      rw [disjoint_left]
      intro y hy hv'
      exact hv (mem_biUnion.mpr ⟨y, hy, (mem_filter.mp hv').2⟩)
    have : #S + #({y | v ∈ H y} : Finset Y) ≤ Fintype.card V := by
      rw [← card_union_of_disjoint dis, ← hc]; exact card_le_univ _
    have : (#S : ℝ) + #({y | v ∈ H y} : Finset Y) ≤ Fintype.card V := by exact_mod_cast this
    linarith [h2 v]
  have test := h3 C Cne Cq big (by
    have : (#(C.biUnion H) : ℝ) ≤ #S := by exact_mod_cast (CS.trans bad.le)
    linarith)
  have : #S ≤ #({y | (#(H y \ C.biUnion H) : ℝ) < q} : Finset Y) :=
    card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, full y hy⟩
  omega

/-- The same tests, with the unions indexed by tuples that do not mention `f`. -/
theorem second_placement (R : W n → W n → Prop) (f : W n → W n) {d q : ℝ} (Q : ℕ) (hq : 0 < q)
    (hqd : q ≤ d) (hQ : (2 : ℝ) ^ n ≤ Q * q) (h1 : ∀ y, d ≤ #(row R f y))
    (h2 : ∀ v, d ≤ #{y | v ∈ row R f y})
    (h3 : ∀ T : Fin Q → Option (Fin n) → W n, d ≤ #(cover R T) →
      (#(cover R T) : ℝ) ≤ 2 ^ n - d →
      #{y | (#(row R f y \ cover R T) : ℝ) < q} ≤ #(cover R T)) :
    ∃ g : Equiv.Perm (W n), ∀ y o, R (f (ngb y o)) (g y) := by
  have cW : (Fintype.card (W n) : ℝ) = 2 ^ n := by simp
  have tests : ∀ S : Finset (W n), S.Nonempty → #S ≤ Q → d ≤ #(S.biUnion (row R f)) →
      (#(S.biUnion (row R f)) : ℝ) ≤ Fintype.card (W n) - d →
      #{y | (#(row R f y \ S.biUnion (row R f)) : ℝ) < q} ≤ #(S.biUnion (row R f)) := by
    intro S hS hSQ a b
    rw [cW] at b
    have : Nonempty S := hS.to_subtype
    obtain ⟨e⟩ : Nonempty (S ↪ Fin Q) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hSQ)
    have hs := Function.invFun_surjective e.injective
    have eq : S.biUnion (row R f) =
        cover R fun j => fun o => f (ngb (Function.invFun e j).val o) := by
      ext v
      simp only [cover, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, hv⟩
        obtain ⟨j, hj⟩ := hs ⟨y, hy⟩
        exact ⟨j, by rw [hj]; exact hv⟩
      · rintro ⟨j, hv⟩
        exact ⟨_, (Function.invFun e j).property, hv⟩
    rw [eq] at a b ⊢
    exact h3 _ a b
  rw [← cW] at hQ
  obtain ⟨g, hg, h⟩ := representatives (Y := W n) (V := W n) rfl (row R f) Q hq hqd hQ h1
    (fun v => by convert h2 v) fun S a b c e => by
      convert tests S a b (by convert c) (by convert e)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),
    fun y o => (mem_filter.mp (h y)).2 o⟩

/-- Every row and column misses at most a fraction `η`. -/
def DenseRel (η : ℝ) (R : W n → W n → Prop) : Prop :=
  (∀ a, (#{b | ¬R a b} : ℝ) ≤ η * 2 ^ n) ∧ ∀ b, (#{a | ¬R a b} : ℝ) ≤ η * 2 ^ n

end SpanningCube
