import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The degree-five local splice for the Favaron–Genest–Kouider problem.
Edges are unordered, and their multiplicities are retained. -/

namespace PrimeExpansion

variable {V W : Type}

/-- Undirected edges of a vertex sequence. -/
def edges : List V → Multiset (Sym2 V)
  | [] | [_] => 0
  | x :: y :: xs => {s(x, y)} + edges (y :: xs)

theorem edges_join (xs : List V) (p : V) (ys : List V) :
    edges (xs ++ p :: ys) = edges (xs ++ [p]) + edges (p :: ys) := by
  induction xs with
  | nil => simp [edges]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edges]
    | cons y zs =>
      simp only [List.cons_append] at ih
      simp only [List.cons_append, edges, ih, add_assoc]

theorem edges_map (f : V → W) (xs : List V) :
    edges (xs.map f) = (edges xs).map (Sym2.map f) := by
  induction xs with
  | nil => simp [edges]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edges]
    | cons y zs =>
      simp only [List.map_cons, edges, Multiset.map_add, Multiset.map_singleton,
        Sym2.map_mk] at ih ⊢
      rw [ih]

abbrev Port := Fin 5

/-- The ten edges, each listed once. -/
def clique : Multiset (Sym2 Port) :=
  {s(0,1), s(0,2), s(0,3), s(0,4), s(1,2), s(1,3), s(1,4), s(2,3), s(2,4), s(3,4)}

/-- Lengths up to and including the edge entering each port. -/
def sizes (a b : Bool) : Port → ℕ :=
  ![5, if a then 3 else 4, if a then 2 else 1,
       if b then 3 else 4, if b then 2 else 1]

/-- List the vertices visited after each port. The endpoint path uses no clique edge. -/
def tailPath : Bool → Bool → Port → List Port
  | false, false => ![[], [2], [3,0,4,1], [4], [2,0,1,3]]
  | false, true  => ![[], [2], [4,3,0,1], [1,4], [0,2,3]]
  | true, false  => ![[], [3,2], [4,0,1], [4], [1,2,0,3]]
  | true, true   => ![[], [0,2], [4,3,1], [0,4], [1,2,3]]

theorem lengths_simple (a b : Bool) (i : Port) :
    sizes a b i + (tailPath a b i).length = 5 ∧ (i :: tailPath a b i).Nodup := by
  revert a b i
  decide

theorem cover (a b : Bool) :
    ∑ i, edges (i :: tailPath a b i) = clique := by
  rw [Fin.sum_univ_five]
  cases a <;> cases b <;> decide

/-- A port labelling can be chosen after the two pairs of lengths are known.
The physical attachments of the old incident edges stay fixed. -/
def stem (σ : Port ≃ W) (xs : Port → List V) (i : Port) : List (V ⊕ W) :=
  (xs i).map Sum.inl ++ [Sum.inr (σ i)]

def extend (σ : Port ≃ W) (xs : Port → List V) (a b : Bool) (i : Port) :
    List (V ⊕ W) :=
  (xs i).map Sum.inl ++ (i :: tailPath a b i).map (fun j => Sum.inr (σ j))

theorem splice (σ : Port ≃ W) (xs : Port → List V) (a b : Bool)
    (h : ∀ i, (xs i).Nodup ∧ (xs i).length = sizes a b i) :
    (∀ i, (extend σ xs a b i).Nodup ∧ (extend σ xs a b i).length = 6) ∧
    (∑ i, edges (extend σ xs a b i)) =
      (∑ i, edges (stem σ xs i)) + clique.map (Sym2.map (fun j => Sum.inr (σ j))) := by
  let ι : Port → V ⊕ W := fun j => Sum.inr (σ j)
  constructor
  · intro i
    obtain ⟨hlen, hs⟩ := lengths_simple a b i
    constructor
    · apply List.nodup_append.mpr
      refine ⟨(h i).1.map Sum.inl_injective, hs.map (Sum.inr_injective.comp σ.injective), ?_⟩
      simp
    · simp only [extend, List.length_append, List.length_map, List.length_cons, (h i).2]
      omega
  · have hj (i : Port) : edges (extend σ xs a b i) = edges (stem σ xs i) +
        (edges (i :: tailPath a b i)).map (Sym2.map ι) := by
      rw [← edges_map]
      exact edges_join ((xs i).map Sum.inl) (ι i) ((tailPath a b i).map ι)
    simp_rw [hj]
    rw [Finset.sum_add_distrib, ← cover a b]
    simp only [Fin.sum_univ_five, Multiset.map_add, ι]

/-- An edge partition expressed by multiset equality. -/
def Partition {I A : Type} [Fintype I] (d : ℕ) (E : Multiset (Sym2 A))
    (p : I → List A) : Prop :=
  (∀ i, (p i).Nodup ∧ (p i).length = d + 1) ∧ ∑ i, edges (p i) = E

/-- All untouched paths can be included without any disjointness assumption on
their vertices. The old incident paths enter as five oriented outside fragments. -/
theorem expansion {I : Type} [Fintype I] (σ : Port ≃ W)
    (xs : Port → List V) (a b : Bool)
    (h : ∀ i, (xs i).Nodup ∧ (xs i).length = sizes a b i)
    (old : I → List V) (ho : ∀ i, (old i).Nodup ∧ (old i).length = 6)
    (E : Multiset (Sym2 (V ⊕ W)))
    (split : E = (∑ i, edges ((old i).map Sum.inl)) +
      (∑ i, edges (stem σ xs i)) + clique.map (Sym2.map (fun j => Sum.inr (σ j)))) :
    ∃ p : I ⊕ Port → List (V ⊕ W), Partition 5 E p := by
  obtain ⟨hs, he⟩ := splice σ xs a b h
  refine ⟨Sum.elim (fun i => (old i).map Sum.inl) (extend σ xs a b), ?_, ?_⟩
  · rintro (i | i)
    · exact ⟨(ho i).1.map Sum.inl_injective, (List.length_map (Sum.inl : V → V ⊕ W)).trans (ho i).2⟩
    · exact hs i
  · rw [Fintype.sum_sum_type, split, add_assoc]
    exact congrArg (_ + ·) he

/-- Counting lemma in every odd degree. A vertex with t internal visits has
2t incident edges from those visits. The total number of endpoint occurrences
is the vertex count by the edge count of a regular path partition. -/
theorem visits {A : Type} [Fintype A] (m : ℕ) (ends inside : A → ℕ)
    (degree : ∀ v, ends v + 2 * inside v = 2 * m + 1)
    (total : ∑ v, ends v = Fintype.card A) (v : A) :
    ends v = 1 ∧ inside v = m := by
  have pos (u : A) : 1 ≤ ends u := by have := degree u; omega
  have one : ends v = 1 := by
    by_contra h
    have lt : ∑ _ : A, (1 : ℕ) < ∑ x, ends x := by
      apply Finset.sum_lt_sum (fun i _ => pos i)
      exact ⟨v, Finset.mem_univ v, by have := pos v; omega⟩
    simp [total] at lt
  exact ⟨one, by have := degree v; omega⟩

#print axioms expansion
#print axioms visits

end PrimeExpansion
