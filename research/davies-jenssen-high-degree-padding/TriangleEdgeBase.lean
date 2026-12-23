import Conjectures.TriangleFreeIndependenceRatio

/-! Induced subgraphs on a fixed ambient type. All counts include only the vertices in S. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

def nb (G : SimpleGraph V) (S : Finset V) (x : V) := S.filter (G.Adj x)
def d (G : SimpleGraph V) (S : Finset V) (x : V) := #(nb G S x)
def e (G : SimpleGraph V) (S : Finset V) := Nat.card (G.induce (S : Set V)).edgeSet
def alpha (G : SimpleGraph V) (S : Finset V) :=
  (S.powerset.filter fun I : Finset V => G.IsIndepSet (I : Set V)).sup Finset.card

/-- At b = 6 this is the edge surplus. We also use b = 5 in the cubic case. -/
def score (G : SimpleGraph V) (b : ℤ) (S : Finset V) : ℤ :=
  e G S + (3 * b - 5) * alpha G S - b * S.card

def deficit (G : SimpleGraph V) (k : ℤ) (S : Finset V) : ℤ :=
  k * S.card - 2 * e G S

def MinDegreeAtLeast (G : SimpleGraph V) (S : Finset V) (k : ℕ) := ∀ x ∈ S, k ≤ d G S x
def MaxDegreeAtMost (G : SimpleGraph V) (S : Finset V) (k : ℕ) := ∀ x ∈ S, d G S x ≤ k

@[simp] theorem mem_nb : y ∈ nb G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

theorem no_tri (ht : G.CliqueFree 3) (a : G.Adj v x) (b : G.Adj v y) :
    ¬ G.Adj x y := fun h => ht _ (is3Clique_triple_iff.mpr ⟨a, b, h⟩)

theorem mono (G : SimpleGraph V) (sub : T ⊆ S) (x : V) : d G T x ≤ d G S x :=
  card_le_card (filter_subset_filter _ sub)

theorem MaxDegreeAtMost.down {k : ℕ} (h : MaxDegreeAtMost G S k) (sub : T ⊆ S) : MaxDegreeAtMost G T k :=
  fun x hx => (mono G sub x).trans (h x (sub hx))

theorem sum_d (G : SimpleGraph V) (S : Finset V) :
    ∑ x ∈ S, d G S x = 2 * e G S :=
  (two_mul_card_edgeSet_induce (G := G) S).symm

theorem d_split (G : SimpleGraph V) (sub : T ⊆ S) (v : V) :
    d G (S \ T) v + d G T v = d G S v := by
  have h : nb G (S \ T) v = nb G S v \ nb G T v := by
    ext x
    simp only [mem_nb, mem_sdiff]
    tauto
  unfold d
  rw [h]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ sub)

theorem lost (sub : T ⊆ S) (hx : x ∈ S) (hn : x ∉ T) (h : G.Adj v x) :
    d G T v < d G S v := by
  have pos : 0 < d G (S \ T) v :=
    Finset.card_pos.mpr ⟨x, mem_nb.mpr ⟨mem_sdiff.mpr ⟨hx, hn⟩, h⟩⟩
  have := d_split G sub v
  omega

theorem swap_d (G : SimpleGraph V) (S T : Finset V) :
    ∑ x ∈ S, d G T x = ∑ y ∈ T, d G S y := by
  simp only [d, nb, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [adj_comm (v := x)]

theorem edges_split (G : SimpleGraph V) (sub : T ⊆ S) :
    e G S + e G T = e G (S \ T) + ∑ x ∈ T, d G S x := by
  have h (U : Finset V) :
      (∑ x ∈ U, d G (S \ T) x) + (∑ x ∈ U, d G T x) = ∑ x ∈ U, d G S x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => d_split G sub x
  have a := h (S \ T)
  have b := h T
  rw [sum_d, swap_d G (S \ T) T] at a
  rw [sum_d] at b
  have c := sum_sdiff (f := d G S) sub
  rw [sum_d] at c
  omega

theorem empty_edges (G : SimpleGraph V) : e G ∅ = 0 := by
  have h := sum_d G ∅
  simp at h
  exact h

theorem empty_score (G : SimpleGraph V) (b : ℤ) : score G b ∅ = 0 := by
  have h : alpha G ∅ = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold alpha
    apply Finset.sup_le
    intro I hi
    simpa using card_le_card (mem_powerset.mp (mem_filter.mp hi).1)
  simp [score, h, empty_edges]

theorem attain (G : SimpleGraph V) (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ alpha G S = I.card := by
  let P := S.powerset.filter fun I : Finset V => G.IsIndepSet (I : Set V)
  have h : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    indep_iff.mpr (by simp)⟩⟩
  obtain ⟨I, hi, eq⟩ := exists_mem_eq_sup P h Finset.card
  exact ⟨I, mem_powerset.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2, eq⟩

theorem alpha_le {I : Finset V} (h : I ⊆ S) (hi : G.IsIndepSet (I : Set V)) :
    I.card ≤ alpha G S := le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h, hi⟩)

theorem d_same (h : T ⊆ S) (hx : ∀ y ∈ S, G.Adj x y → y ∈ T) : d G T x = d G S x := by
  apply le_antisymm (mono G h x)
  exact card_le_card fun y hy => mem_nb.mpr
    ⟨hx y (mem_nb.mp hy).1 (mem_nb.mp hy).2, (mem_nb.mp hy).2⟩

theorem regular_count {k : ℕ} (h : ∀ x ∈ S, d G S x = k) :
    2 * e G S = S.card * k := by
  rw [← sum_d]
  exact sum_const_nat h

theorem sum_bound {k : ℕ} (h : MinDegreeAtLeast G S k) :
    #(nb G S v) * k ≤ ∑ x ∈ nb G S v, d G S x := by
  calc
    _ = ∑ _ ∈ nb G S v, k := by simp
    _ ≤ _ := sum_le_sum fun _ hx => h _ (mem_nb.mp hx).1

end
end TriangleFreeIndependenceRatio.Edge
