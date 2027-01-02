import Conjectures.ChromaticTuranSecondLayer.Witness

/-!
# The path blocks and their joins

A block with `c ≤ 3` exceptional vertices is the rule graph of a path with `c` edges on a fixed list
of vertex types. For `c = 0, 1, 2, 3` this is a single independent part, the pentagon, the
three-part block and the four-part block. Joins of such blocks are admissible.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

/-- A cell is a root on the path `0, 1, 2, 3` with a set of missed edges, or an edge. The edge `e`
joins the roots `e` and `e + 1`. -/
abbrev Cell := (Fin 4 × Finset (Fin 3)) ⊕ Fin 3

/-- The adjacency rule on a path. -/
def cellAdj : Cell → Cell → Prop
  | Sum.inl x, Sum.inl y =>
      ∃ e : Fin 3, min x.1.val y.1.val ≤ e.val ∧ e.val < max x.1.val y.1.val ∧ (e ∈ x.2 ∨ e ∈ y.2)
  | Sum.inl x, Sum.inr e => e ∉ x.2
  | Sum.inr e, Sum.inl x => e ∉ x.2
  | Sum.inr e, Sum.inr e' => e ≠ e'

instance : DecidableRel cellAdj := fun x y => by
  rcases x with x | x <;> rcases y with y | y <;> unfold cellAdj <;> infer_instance

/-- The rule graph of a path. -/
def cellGraph : SimpleGraph Cell where
  Adj := cellAdj
  symm := ⟨by
    rintro (x | x) (y | y) h
    · obtain ⟨e, h1, h2, h3⟩ := h
      exact ⟨e, by rw [min_comm]; exact h1, by rw [max_comm]; exact h2, h3.symm⟩
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (x | x) h
    · obtain ⟨e, h1, h2, -⟩ := h; simp at h1 h2; omega
    · exact h rfl⟩

instance : DecidableRel cellGraph.Adj := fun x y => inferInstanceAs (Decidable (cellAdj x y))

/-- The edges at the root `i` of a path with `c` edges. -/
def ends (c : ℕ) (i : Fin 4) : Finset (Fin 3) :=
  univ.filter fun e => e.val < c ∧ (e.val = i.val ∨ e.val + 1 = i.val)

/-- The ordinary type of a part. -/
def ordCell (c : ℕ) (i : Fin 4) : Cell := Sum.inl (i, ends c i)

/-- The marked types of a part: each occurs exactly once. -/
def marks : ℕ → Finset (Fin 4 × Finset (Fin 3))
  | 0 => ∅
  | 1 => {(0, ∅), (1, ∅)}
  | 2 => {(0, ∅), (1, ∅), (1, {0}), (1, {1}), (2, ∅), (2, {0})}
  | _ => {(0, ∅), (0, {1}), (1, ∅), (1, {0}), (1, {1}), (2, ∅), (2, {1}), (2, {2}),
      (3, ∅), (3, {1})}

/-- The cells of a block with `c` exceptional vertices. -/
def cells (c : ℕ) : Finset Cell :=
  (univ.filter fun i : Fin 4 => i.val ≤ c).image (ordCell c)
    ∪ (marks c).image Sum.inl ∪ (univ.filter fun e : Fin 3 => e.val < c).image Sum.inr

lemma mem_cells_inr {c : ℕ} {e : Fin 3} : Sum.inr e ∈ cells c ↔ e.val < c := by
  simp [cells, ordCell]

lemma mem_cells_inl {c : ℕ} (hc : c ≤ 3) {x : Fin 4 × Finset (Fin 3)} (h : Sum.inl x ∈ cells c) :
    x.1.val ≤ c := by
  have h1 : ∀ c ≤ 3, ∀ x ∈ marks c, x.1.val ≤ c := by
    intro c hc; interval_cases c <;> decide
  simp only [cells, ordCell, mem_union, mem_image, mem_filter, mem_univ, true_and, Sum.inl.injEq,
    exists_eq_right, reduceCtorEq, and_false, exists_false, or_false] at h
  rcases h with ⟨i, hi, rfl⟩ | h
  · exact hi
  · exact h1 c hc x h

section Search

/-- Depth-first search for a proper coloring with `m` colors extending `σ`. -/
def search (m : ℕ) : List Cell → List (Cell × ℕ) → Bool
  | [], _ => true
  | x :: l, σ => (List.range m).any fun a =>
      σ.all (fun q => !(decide (cellAdj x q.1)) || q.2 != a) && search m l ((x, a) :: σ)

lemma search_of_coloring {m : ℕ} (col : Cell → ℕ) (l : List Cell) (σ : List (Cell × ℕ))
    (s : Cell → Prop) (hl : ∀ x ∈ l, s x ∧ col x < m) (hσ : ∀ q ∈ σ, s q.1 ∧ col q.1 = q.2)
    (hcol : ∀ x y, s x → s y → cellAdj x y → col x ≠ col y) : search m l σ = true := by
  induction l generalizing σ with
  | nil => rfl
  | cons x l ih =>
    have hx := hl x (by simp)
    rw [search, List.any_eq_true]
    refine ⟨col x, List.mem_range.2 hx.2, ?_⟩
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun q hq => ?_, ih _ (fun y hy => hl y (by simp [hy])) fun q hq => ?_⟩
    · obtain ⟨h1, h2⟩ := hσ q hq
      by_cases h3 : cellAdj x q.1
      · have h4 := hcol x q.1 hx.1 h1 h3
        rw [h2] at h4
        simp [h3, Ne.symm h4]
      · simp [h3]
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hx.1, rfl⟩
      · exact hσ q hq

/-- The cells to be colored by the search. -/
def todo : ℕ → List Cell
  | 0 => []
  | 1 => [Sum.inr 0, Sum.inl (0, ∅), Sum.inl (1, ∅)]
  | 2 => [Sum.inr 0, Sum.inr 1, Sum.inl (1, ∅), Sum.inl (0, ∅), Sum.inl (2, ∅), Sum.inl (1, {0}),
      Sum.inl (1, {1}), Sum.inl (2, {0})]
  | _ => [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl (1, ∅), Sum.inl (2, ∅), Sum.inl (0, ∅),
      Sum.inl (3, ∅), Sum.inl (1, {0}), Sum.inl (1, {1}), Sum.inl (2, {1}), Sum.inl (2, {2}),
      Sum.inl (0, {1}), Sum.inl (3, {1})]

end Search

lemma search_false : ∀ c ≤ 3, 1 ≤ c →
    search (2 * c) (todo c) ((List.range (c + 1)).map fun i => (ordCell c (Fin.ofNat 4 i), i))
      = false := by
  intro c hc h1
  interval_cases c <;> decide +kernel

end ChromaticTuranSecondLayer
