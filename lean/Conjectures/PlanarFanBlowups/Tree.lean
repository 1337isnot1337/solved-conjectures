import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tree-like cell patterns with many crossings

This file builds, for every `k`, a finite set `tree k` of cells of the integer grid.  It lies in a
square of side `W k = 6 ^ k` and has at most `3 * W k` cells.

* `tree_box`: a square of side `ρ` contains at most `19 * ρ` cells of `tree k`, for every `k`.
* `tree_multiplicity`: every integer function that changes by at most `c` between touching cells
  has `k + 1` different cells of `tree k` whose values lie within `c` of one common integer.

`exists_pattern` adds a row of cells, so that the number of cells equals the side of the square.
The idea goes back to trees of bounded local density and large bandwidth (Chung and Seymour).
-/

namespace PlanarFanBlowups

/-- Two cells touch (or are equal): both coordinates differ by at most one. -/
def Touch (p q : ℤ × ℤ) : Prop := |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- `g` changes by at most `c` between touching cells. -/
def Slow (c : ℤ) (g : ℤ × ℤ → ℤ) : Prop := ∀ p q, Touch p q → |g p - g q| ≤ c

/-- Every slow function that has values on both sides of `y` on `A` comes close to `y` on `A`. -/
def Crosses (A : Set (ℤ × ℤ)) : Prop :=
  ∀ c g, Slow c g → ∀ y, (∃ p ∈ A, g p ≤ y) → (∃ q ∈ A, y ≤ g q) → ∃ x ∈ A, |g x - y| ≤ c

lemma Slow.nonneg {c : ℤ} {g : ℤ × ℤ → ℤ} (h : Slow c g) : 0 ≤ c := by
  have := h (0, 0) (0, 0) (by simp [Touch])
  simpa using this

lemma Slow.shift {c : ℤ} {g : ℤ × ℤ → ℤ} (h : Slow c g) (v : ℤ × ℤ) :
    Slow c (fun p => g (p + v)) := by
  intro p q hpq
  apply h
  simpa [Touch] using hpq

lemma crosses_singleton (p : ℤ × ℤ) : Crosses {p} := by
  rintro c g hg y ⟨_, rfl, h1⟩ ⟨_, rfl, h2⟩
  refine ⟨_, rfl, ?_⟩
  have := hg.nonneg
  exact abs_le.2 ⟨by omega, by omega⟩

lemma Crosses.union {A B : Set (ℤ × ℤ)} (hA : Crosses A) (hB : Crosses B) {z w : ℤ × ℤ}
    (hz : z ∈ A) (hw : w ∈ B) (hzw : Touch z w) : Crosses (A ∪ B) := by
  rintro c g hg y ⟨p, hp, h1⟩ ⟨q, hq, h2⟩
  have hc := abs_le.1 (hg z w hzw)
  have toA : (∃ p ∈ A, g p ≤ y) → (∃ q ∈ A, y ≤ g q) → ∃ x ∈ A ∪ B, |g x - y| ≤ c := fun a b => by
    obtain ⟨x, hx, h⟩ := hA c g hg y a b
    exact ⟨x, Or.inl hx, h⟩
  have toB : (∃ p ∈ B, g p ≤ y) → (∃ q ∈ B, y ≤ g q) → ∃ x ∈ A ∪ B, |g x - y| ≤ c := fun a b => by
    obtain ⟨x, hx, h⟩ := hB c g hg y a b
    exact ⟨x, Or.inr hx, h⟩
  have toz : |g z - y| ≤ c → ∃ x ∈ A ∪ B, |g x - y| ≤ c := fun h => ⟨z, Or.inl hz, h⟩
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact toA ⟨p, hp, h1⟩ ⟨q, hq, h2⟩
  · rcases le_total y (g z) with h | h
    · exact toA ⟨p, hp, h1⟩ ⟨z, hz, h⟩
    · rcases le_total (g w) y with h' | h'
      · exact toB ⟨w, hw, h'⟩ ⟨q, hq, h2⟩
      · exact toz (abs_le.2 ⟨by omega, by omega⟩)
  · rcases le_total (g z) y with h | h
    · exact toA ⟨z, hz, h⟩ ⟨q, hq, h2⟩
    · rcases le_total y (g w) with h' | h'
      · exact toB ⟨p, hp, h1⟩ ⟨w, hw, h'⟩
      · exact toz (abs_le.2 ⟨by omega, by omega⟩)
  · exact toB ⟨p, hp, h1⟩ ⟨q, hq, h2⟩

lemma Crosses.translate {A : Set (ℤ × ℤ)} (hA : Crosses A) (v : ℤ × ℤ) :
    Crosses {p | p - v ∈ A} := by
  rintro c g hg y ⟨p, hp, h1⟩ ⟨q, hq, h2⟩
  obtain ⟨x, hx, h⟩ := hA c _ (hg.shift v) y ⟨p - v, hp, by simpa using h1⟩
    ⟨q - v, hq, by simpa using h2⟩
  exact ⟨x + v, by simpa using hx, h⟩

lemma crosses_row (y : ℤ) (n : ℕ) : Crosses {p | 0 ≤ p.1 ∧ p.1 < n + 1 ∧ p.2 = y} := by
  induction n with
  | zero =>
    convert crosses_singleton (0, y) using 1
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    push_cast
    omega
  | succ n ih =>
    convert ih.union (crosses_singleton ((n : ℤ) + 1, y)) (z := ((n : ℤ), y))
      (w := ((n : ℤ) + 1, y)) (by simp) rfl (by norm_num [Touch]) using 1
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_union]
    push_cast
    omega

lemma crosses_column (x : ℤ) (n : ℕ) : Crosses {p | p.1 = x ∧ 0 ≤ p.2 ∧ p.2 < n + 1} := by
  induction n with
  | zero =>
    convert crosses_singleton (x, 0) using 1
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    push_cast
    omega
  | succ n ih =>
    convert ih.union (crosses_singleton (x, (n : ℤ) + 1)) (z := (x, (n : ℤ)))
      (w := (x, (n : ℤ) + 1)) (by simp) rfl (by norm_num [Touch]) using 1
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_union]
    push_cast
    omega

/-- The side of the square that contains `tree k`. -/
def W (k : ℕ) : ℕ := 6 ^ k

lemma W_pos (k : ℕ) : 0 < W k := by unfold W; positivity

lemma W_succ (k : ℕ) : W (k + 1) = 6 * W k := by unfold W; ring

/-- `tree (k + 1)` has a bottom row of `6 * W k` cells and three translates of `tree k`.  A column
of `W k` cells joins each translate to the bottom row. -/
def tree : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | k + 1 => (Finset.Ico (0 : ℤ) (6 * W k) ×ˢ {0}) ∪
      (Finset.range 3).biUnion fun i =>
        ({2 * (i : ℤ) * W k} ×ˢ Finset.Ico (0 : ℤ) (W k)) ∪
          (tree k).image (· + (2 * (i : ℤ) * W k, (W k : ℤ)))

lemma mem_tree_succ {k : ℕ} {p : ℤ × ℤ} : p ∈ tree (k + 1) ↔
    (0 ≤ p.1 ∧ p.1 < 6 * W k ∧ p.2 = 0) ∨ ∃ i : ℕ, i < 3 ∧
      ((p.1 = 2 * (i : ℤ) * W k ∧ 0 ≤ p.2 ∧ p.2 < W k) ∨
        p - (2 * (i : ℤ) * W k, (W k : ℤ)) ∈ tree k) := by
  obtain ⟨x, y⟩ := p
  simp only [tree, Finset.mem_union, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, and_assoc]
  refine or_congr Iff.rfl (exists_congr fun i => and_congr Iff.rfl (or_congr Iff.rfl ?_))
  constructor
  · rintro ⟨a, ha, h⟩
    rw [← h]; simpa using ha
  · intro h
    exact ⟨_, h, by simp⟩

lemma tree_bounds (k : ℕ) : ∀ p ∈ tree k, 0 ≤ p.1 ∧ p.1 < W k ∧ 0 ≤ p.2 ∧ p.2 < W k := by
  induction k with
  | zero => intro p hp; simp only [tree, Finset.mem_singleton] at hp; subst hp; simp [W]
  | succ k ih =>
    intro p hp
    have hW := W_pos k
    rw [W_succ]; push_cast
    rcases mem_tree_succ.1 hp with h | ⟨i, hi, h | h⟩
    · omega
    · interval_cases i <;> push_cast at h <;> omega
    · have := ih _ h
      simp only [Prod.fst_sub, Prod.snd_sub] at this
      interval_cases i <;> push_cast at this <;> omega

lemma root_mem (k : ℕ) : ((0, 0) : ℤ × ℤ) ∈ tree k := by
  cases k with
  | zero => simp [tree]
  | succ k => exact mem_tree_succ.2 (Or.inl ⟨le_rfl, by have := W_pos k; simpa using this, rfl⟩)

lemma card_tree (k : ℕ) : (tree k).card ≤ 3 * W k := by
  induction k with
  | zero => simp [tree, W]
  | succ k ih =>
    rw [tree, W_succ]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (Finset.Ico (0 : ℤ) (6 * W k) ×ˢ ({0} : Finset ℤ)).card = 6 * W k := by
      rw [Finset.card_product]; simp; omega
    have h2 := Finset.card_biUnion_le_card_mul (Finset.range 3) (fun i =>
        ({2 * (i : ℤ) * W k} ×ˢ Finset.Ico (0 : ℤ) (W k)) ∪
          (tree k).image (· + (2 * (i : ℤ) * W k, (W k : ℤ)))) (W k + 3 * W k) (by
      intro i _
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans ih))
      rw [Finset.card_product]; simp)
    rw [Finset.card_range] at h2
    omega

/-- The square with lower left cell `a` and side `ρ`. -/
def sq (a : ℤ × ℤ) (ρ : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico a.1 (a.1 + ρ) ×ˢ Finset.Ico a.2 (a.2 + ρ)

lemma mem_sq {a p : ℤ × ℤ} {ρ : ℕ} :
    p ∈ sq a ρ ↔ a.1 ≤ p.1 ∧ p.1 < a.1 + ρ ∧ a.2 ≤ p.2 ∧ p.2 < a.2 + ρ := by
  simp [sq, and_assoc]

lemma card_sq (a : ℤ × ℤ) (ρ : ℕ) : (sq a ρ).card = ρ * ρ := by
  simp [sq, Finset.card_product]

lemma card_sq_row (a : ℤ × ℤ) (ρ : ℕ) (y : ℤ) : ((sq a ρ).filter fun p => p.2 = y).card ≤ ρ := by
  have : ((sq a ρ).filter fun p => p.2 = y) ⊆ Finset.Ico a.1 (a.1 + ρ) ×ˢ {y} := by
    intro p hp
    simp only [Finset.mem_filter, mem_sq] at hp
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton]
    exact ⟨⟨hp.1.1, hp.1.2.1⟩, hp.2⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_product]; simp

lemma card_sq_column (a : ℤ × ℤ) (ρ : ℕ) (x : ℤ) :
    ((sq a ρ).filter fun p => p.1 = x).card ≤ ρ := by
  have : ((sq a ρ).filter fun p => p.1 = x) ⊆ {x} ×ˢ Finset.Ico a.2 (a.2 + ρ) := by
    intro p hp
    simp only [Finset.mem_filter, mem_sq] at hp
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton]
    exact ⟨hp.2, hp.1.2.2⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_product]; simp

/-- Auxiliary form of `tree_box`: the tree together with the ray below its root. -/
lemma tree_ray_box (k : ℕ) : ∀ (a : ℤ × ℤ) (ρ : ℕ),
    ((sq a ρ).filter fun p => p ∈ tree k ∨ (p.1 = 0 ∧ p.2 < 0)).card ≤ 19 * ρ := by
  induction k with
  | zero =>
    intro a ρ
    refine (Finset.card_le_card ?_).trans ((card_sq_column a ρ 0).trans (by omega))
    intro p hp
    simp only [Finset.mem_filter, tree, Finset.mem_singleton] at hp ⊢
    refine ⟨hp.1, ?_⟩
    rcases hp.2 with h | h
    · rw [h]
    · exact h.1
  | succ k ih =>
    intro a ρ
    have hW := W_pos k
    rcases lt_or_ge (W k) ρ with hρ | hρ
    · have : ((sq a ρ).filter fun p => p ∈ tree (k + 1) ∨ (p.1 = 0 ∧ p.2 < 0)) ⊆
          tree (k + 1) ∪ (sq a ρ).filter fun p => p.1 = 0 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
        tauto
      refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
      have h1 := card_tree (k + 1)
      have h2 := card_sq_column a ρ 0
      rw [W_succ] at h1
      omega
    · by_cases hex : ∃ p ∈ sq a ρ, ∃ i : ℕ, i < 3 ∧ p - (2 * (i : ℤ) * W k, (W k : ℤ)) ∈ tree k
      · obtain ⟨p, hp, i, hi, hpi⟩ := hex
        have hpb := tree_bounds k _ hpi
        simp only [Prod.fst_sub, Prod.snd_sub] at hpb
        rw [mem_sq] at hp
        set v : ℤ × ℤ := (2 * (i : ℤ) * W k, (W k : ℤ)) with hv
        refine (Finset.card_le_card_of_injOn (fun p => p - v) ?_ ?_).trans (ih (a - v) ρ)
        · intro p' hp'
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_sq] at hp' ⊢
          obtain ⟨hb, h⟩ := hp'
          refine ⟨by simp only [Prod.fst_sub, Prod.snd_sub]; omega, ?_⟩
          rcases h with h | h
          · rcases mem_tree_succ.1 h with h | ⟨j, hj, h | h⟩
            · omega
            · right
              simp only [hv, Prod.fst_sub, Prod.snd_sub]
              interval_cases i <;> interval_cases j <;> push_cast at h hpb ⊢ <;> omega
            · left
              have hb' := tree_bounds k _ h
              simp only [Prod.fst_sub, Prod.snd_sub] at hb'
              have hij : i = j := by
                interval_cases i <;> interval_cases j <;> push_cast at hpb hb' <;> omega
              subst hij
              exact h
          · omega
        · intro x _ y _ h
          simpa using h
      · push Not at hex
        have key : ∃ x0 : ℤ, ((sq a ρ).filter fun p => p ∈ tree (k + 1) ∨ (p.1 = 0 ∧ p.2 < 0)) ⊆
            ((sq a ρ).filter fun p => p.2 = 0) ∪ (sq a ρ).filter fun p => p.1 = x0 := by
          have hcol : ∀ p ∈ sq a ρ, (p ∈ tree (k + 1) ∨ (p.1 = 0 ∧ p.2 < 0)) →
              p.2 = 0 ∨ ∃ i : ℕ, i < 3 ∧ p.1 = 2 * (i : ℤ) * W k := by
            intro p hp h
            rcases h with h | h
            · rcases mem_tree_succ.1 h with h | ⟨j, hj, h | h⟩
              · exact Or.inl h.2.2
              · exact Or.inr ⟨j, hj, h.1⟩
              · exact absurd h (hex p hp j hj)
            · exact Or.inr ⟨0, by omega, by simpa using h.1⟩
          by_cases h0 : ∃ p ∈ sq a ρ, ∃ i : ℕ, i < 3 ∧ p.1 = 2 * (i : ℤ) * W k
          · obtain ⟨p, hp, i, hi, hpi⟩ := h0
            refine ⟨p.1, fun p' hp' => ?_⟩
            rw [Finset.mem_filter] at hp'
            simp only [Finset.mem_union, Finset.mem_filter]
            rcases hcol p' hp'.1 hp'.2 with h | ⟨j, hj, h⟩
            · exact Or.inl ⟨hp'.1, h⟩
            · refine Or.inr ⟨hp'.1, ?_⟩
              have h1 := mem_sq.1 hp
              have h2 := mem_sq.1 hp'.1
              interval_cases i <;> interval_cases j <;> push_cast at h hpi <;> omega
          · refine ⟨0, fun p' hp' => ?_⟩
            rw [Finset.mem_filter] at hp'
            simp only [Finset.mem_union, Finset.mem_filter]
            rcases hcol p' hp'.1 hp'.2 with h | h
            · exact Or.inl ⟨hp'.1, h⟩
            · exact absurd ⟨p', hp'.1, h⟩ h0
        obtain ⟨x0, hx0⟩ := key
        refine (Finset.card_le_card hx0).trans ((Finset.card_union_le _ _).trans ?_)
        have h1 := card_sq_column a ρ x0
        have h2 := card_sq_row a ρ 0
        omega

/-- A square of side `ρ` contains at most `19 * ρ` cells of `tree k`. -/
lemma tree_box (k : ℕ) (a : ℤ × ℤ) (ρ : ℕ) :
    ((sq a ρ).filter fun p => p ∈ tree k).card ≤ 19 * ρ := by
  refine (Finset.card_le_card ?_).trans (tree_ray_box k a ρ)
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, Or.inl hp.2⟩

/-- The `i`-th translate of `tree k` in `tree (k + 1)`, with the column below it. -/
def branch (k i : ℕ) : Set (ℤ × ℤ) :=
  {p | p.1 = 2 * (i : ℤ) * W k ∧ 0 ≤ p.2 ∧ p.2 < W k} ∪
    {p | p - (2 * (i : ℤ) * W k, (W k : ℤ)) ∈ (tree k : Set (ℤ × ℤ))}

/-- The bottom row of `tree (k + 1)`. -/
def spine (k : ℕ) : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.1 < 6 * W k ∧ p.2 = 0}

lemma crosses_spine (k : ℕ) : Crosses (spine k) := by
  have hW := W_pos k
  have := crosses_row 0 (6 * W k - 1)
  convert this using 1
  ext p
  simp only [spine, Set.mem_ofPred_eq]
  omega

lemma crosses_branch {k : ℕ} (h : Crosses (tree k : Set (ℤ × ℤ))) (i : ℕ) :
    Crosses (branch k i) := by
  have hW := W_pos k
  have h1 := crosses_column (2 * (i : ℤ) * W k) (W k - 1)
  have e : (((W k - 1 : ℕ) : ℤ) + 1) = W k := by omega
  rw [e] at h1
  refine h1.union (h.translate (2 * (i : ℤ) * W k, (W k : ℤ)))
    (z := (2 * (i : ℤ) * W k, (W k : ℤ) - 1)) (w := (2 * (i : ℤ) * W k, (W k : ℤ))) ?_ ?_ ?_
  · simp only [Set.mem_ofPred_eq, true_and]; omega
  · simpa [Prod.mk_zero_zero] using root_mem k
  · norm_num [Touch]

lemma crosses_spine_union {k : ℕ} (h : Crosses (tree k : Set (ℤ × ℤ))) {A : Set (ℤ × ℤ)}
    (hA : Crosses A) (hs : spine k ⊆ A) {i : ℕ} (hi : i < 3) : Crosses (A ∪ branch k i) := by
  have hW := W_pos k
  refine hA.union (crosses_branch h i) (z := (2 * (i : ℤ) * W k, 0))
    (w := (2 * (i : ℤ) * W k, 0)) (hs ?_) (Or.inl ?_) (by simp [Touch])
  · simp only [spine, Set.mem_ofPred_eq, and_true]
    interval_cases i <;> push_cast <;> omega
  · simp only [Set.mem_ofPred_eq, true_and]; omega

lemma crosses_tree (k : ℕ) : Crosses (tree k : Set (ℤ × ℤ)) := by
  induction k with
  | zero => simpa [tree] using crosses_singleton (0, 0)
  | succ k ih =>
    have h0 := crosses_spine_union ih (crosses_spine k) subset_rfl (show 0 < 3 by omega)
    have h1 := crosses_spine_union ih h0 Set.subset_union_left (show 1 < 3 by omega)
    have h2 := crosses_spine_union ih h1
      (Set.subset_union_left.trans Set.subset_union_left) (show 2 < 3 by omega)
    convert h2 using 1
    ext p
    rw [Finset.mem_coe, mem_tree_succ]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · interval_cases i
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    · rintro (((h | h) | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨0, by omega, h⟩
      · exact Or.inr ⟨1, by omega, h⟩
      · exact Or.inr ⟨2, by omega, h⟩

/-- Three integers can be sorted. -/
lemma exists_median (y : ℕ → ℤ) : ∃ i j l : ℕ, i < 3 ∧ j < 3 ∧ l < 3 ∧ i ≠ j ∧ l ≠ j ∧
    y i ≤ y j ∧ y j ≤ y l := by
  rcases le_total (y 0) (y 1) with a | a <;> rcases le_total (y 1) (y 2) with b | b <;>
    rcases le_total (y 0) (y 2) with c | c
  · exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, a, b⟩
  · exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, a, b⟩
  · exact ⟨0, 2, 1, by omega, by omega, by omega, by omega, by omega, c, b⟩
  · exact ⟨2, 0, 1, by omega, by omega, by omega, by omega, by omega, c, a⟩
  · exact ⟨1, 0, 2, by omega, by omega, by omega, by omega, by omega, a, c⟩
  · exact ⟨1, 2, 0, by omega, by omega, by omega, by omega, by omega, b, c⟩
  · exact ⟨2, 1, 0, by omega, by omega, by omega, by omega, by omega, b, a⟩
  · exact ⟨2, 1, 0, by omega, by omega, by omega, by omega, by omega, b, a⟩

/-- Every slow function has `k + 1` cells of `tree k` with values close to a common integer. -/
lemma tree_multiplicity (k : ℕ) : ∀ (c : ℤ) (g : ℤ × ℤ → ℤ), Slow c g →
    ∃ (y : ℤ) (S : Finset (ℤ × ℤ)), S ⊆ tree k ∧ S.card = k + 1 ∧ ∀ p ∈ S, |g p - y| ≤ c := by
  induction k with
  | zero =>
    intro c g hg
    refine ⟨g (0, 0), {(0, 0)}, by simp [tree], by simp, ?_⟩
    intro p hp
    rw [Finset.mem_singleton] at hp
    simpa [hp] using hg.nonneg
  | succ k ih =>
    intro c g hg
    have hW := W_pos k
    choose y S hS hcard hval using
      fun i : ℕ => ih c _ (hg.shift (2 * (i : ℤ) * W k, (W k : ℤ)))
    obtain ⟨i, j, l, hi, hj, hl, hij, hlj, h1, h2⟩ := exists_median y
    have hB : Crosses ((spine k ∪ branch k i) ∪ branch k l) :=
      crosses_spine_union (crosses_tree k)
        (crosses_spine_union (crosses_tree k) (crosses_spine k) subset_rfl hi)
        Set.subset_union_left hl
    -- a cell of the `i`-th translate with a value near `y i`
    have near : ∀ i : ℕ, ∃ p, p - (2 * (i : ℤ) * W k, (W k : ℤ)) ∈ tree k ∧ |g p - y i| ≤ c := by
      intro i
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [hcard i]; omega : 0 < (S i).card)
      exact ⟨p + (2 * (i : ℤ) * W k, (W k : ℤ)), by simpa using hS i hp, hval i p hp⟩
    obtain ⟨p, hp, hpy⟩ := near i
    obtain ⟨q, hq, hqy⟩ := near l
    have hpB : p ∈ (spine k ∪ branch k i) ∪ branch k l := Or.inl (Or.inr (Or.inr hp))
    have hqB : q ∈ (spine k ∪ branch k i) ∪ branch k l := Or.inr (Or.inr hq)
    rw [abs_le] at hpy hqy
    obtain ⟨x, hxB, hx⟩ : ∃ x ∈ (spine k ∪ branch k i) ∪ branch k l, |g x - y j| ≤ c := by
      rcases le_total (g p) (y j) with a | a
      · rcases le_total (y j) (g q) with b | b
        · exact hB c g hg (y j) ⟨p, hpB, a⟩ ⟨q, hqB, b⟩
        · exact ⟨q, hqB, abs_le.2 ⟨by omega, by omega⟩⟩
      · exact ⟨p, hpB, abs_le.2 ⟨by omega, by omega⟩⟩
    set v : ℤ × ℤ := (2 * (j : ℤ) * W k, (W k : ℤ)) with hv
    have hxj : x - v ∉ tree k := by
      intro hxt
      have hb := tree_bounds k _ hxt
      simp only [hv, Prod.fst_sub, Prod.snd_sub] at hb
      have other : ∀ i < 3, i ≠ j → x ∈ branch k i → False := by
        intro i hi hij h
        rcases h with h | h
        · simp only [Set.mem_ofPred_eq] at h; omega
        · have hb' := tree_bounds k _ (Finset.mem_coe.1 h)
          simp only [Prod.fst_sub, Prod.snd_sub] at hb'
          interval_cases i <;> interval_cases j <;> push_cast at hb hb' <;> omega
      rcases hxB with (h | h) | h
      · simp only [spine, Set.mem_ofPred_eq] at h; omega
      · exact other i hi hij h
      · exact other l hl hlj h
    have hbranch : ∀ i < 3, branch k i ⊆ (tree (k + 1) : Set (ℤ × ℤ)) := by
      intro i hi z hz
      exact mem_tree_succ.2 (Or.inr ⟨i, hi, hz⟩)
    refine ⟨y j, insert x ((S j).image (· + v)), ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rcases hxB with (h | h) | h
        · exact mem_tree_succ.2 (Or.inl h)
        · exact hbranch i hi h
        · exact hbranch l hl h
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
        exact hbranch j hj (Or.inr (by simpa [hv] using hS j hw))
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (add_left_injective v),
        hcard j]
      intro h
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
      exact hxj (by simpa using hS j hw)
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
        exact hval j w hw

/-- For every `k` there is a set `D` of `N` cells in an `N × N` square such that a square of side
`ρ` contains at most `20 * ρ` cells of `D`, and every slow function has `k` cells of `D` with
values close to a common integer. -/
lemma exists_pattern (k : ℕ) : ∃ (N : ℕ) (D : Finset (ℤ × ℤ)), 0 < N ∧ D.card = N ∧
    (∀ p ∈ D, 0 ≤ p.1 ∧ p.1 < N ∧ 0 ≤ p.2 ∧ p.2 < N) ∧
    (∀ a ρ, ((sq a ρ).filter fun p => p ∈ D).card ≤ 20 * ρ) ∧
    ∀ (c : ℤ) (g : ℤ × ℤ → ℤ), Slow c g →
      ∃ (y : ℤ) (S : Finset (ℤ × ℤ)), S ⊆ D ∧ S.card = k ∧ ∀ p ∈ S, |g p - y| ≤ c := by
  have hW := W_pos k
  have hT := card_tree k
  let R : Finset (ℤ × ℤ) :=
    Finset.Ico (0 : ℤ) ((4 * W k - (tree k).card : ℕ) : ℤ) ×ˢ {(4 * W k - 1 : ℤ)}
  have hR : ∀ p ∈ R, 0 ≤ p.1 ∧ p.1 < 4 * W k ∧ p.2 = 4 * W k - 1 := by
    intro p hp
    simp only [R, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at hp
    omega
  have hdis : Disjoint (tree k) R := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have := tree_bounds k p hp
    have := hR p hp'
    omega
  refine ⟨4 * W k, tree k ∪ R, by omega, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis]
    have : R.card = 4 * W k - (tree k).card := by
      simp only [R, Finset.card_product]; simp
    omega
  · intro p hp
    push_cast
    rcases Finset.mem_union.1 hp with h | h
    · have := tree_bounds k p h; omega
    · have := hR p h; omega
  · intro a ρ
    have : ((sq a ρ).filter fun p => p ∈ tree k ∪ R) ⊆
        ((sq a ρ).filter fun p => p ∈ tree k) ∪
          (sq a ρ).filter fun p => p.2 = 4 * W k - 1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
      rcases hp.2 with h | h
      · exact Or.inl ⟨hp.1, h⟩
      · exact Or.inr ⟨hp.1, (hR p h).2.2⟩
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 := tree_box k a ρ
    have h2 := card_sq_row a ρ (4 * W k - 1)
    omega
  · intro c g hg
    obtain ⟨y, S, hS, hc, hv⟩ := tree_multiplicity k c g hg
    obtain ⟨S', hS', hc'⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by omega)
    exact ⟨y, S', (hS'.trans hS).trans Finset.subset_union_left, hc', fun p hp => hv p (hS' hp)⟩

end PlanarFanBlowups
