import HookGrid

/-!
# The gap cells in coordinates

Represent cells by pairs of natural numbers, so the right and lower
subdiagrams can be counted in one common set.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

def len (a : Shape) (x : ℕ × ℕ) : ℕ :=
  width a x.1 + height a x.2 - (x.1 + x.2 + 1)

def board (a : Shape) (G : Finset ℕ) :=
  (range a.length ×ˢ range (width a 0)).filter
    fun x => x.2 < width a x.1 ∧ len a x ∈ G

variable {a : Shape} {G : Finset ℕ} {p : ℕ}

theorem board_mem (shape : a.Pairwise (· ≥ ·)) {x : ℕ × ℕ} :
    x ∈ board a G ↔ x.2 < width a x.1 ∧ len a x ∈ G := by
  rw [board,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,h⟩⟩
  · exact ((cell_iff shape _ _).mpr h.1).trans_le (height_le _ _)
  exact h.1.trans_le (decreasing shape (Nat.zero_le _))

theorem board_card (shape : a.Pairwise (· ≥ ·)) (G : Finset ℕ) :
    (board a G).card = tally G a := by
  let f (i : ℕ) (j : ℕ) : ℕ := if j < width a i ∧ len a (i,j) ∈ G then 1 else 0
  have e : (board a G).card = ∑ i ∈ range a.length, ∑ j ∈ range (width a 0), f i j := by
    rw [board,card_filter,sum_product]
  rw [e,← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (width a 0), f i j),row_tally]
  apply sum_congr rfl
  intro i _
  have sub : range (width a i.val) ⊆ range (width a 0) := range_mono
    (decreasing shape (Nat.zero_le _))
  rw [← sum_subset sub (f := f i.val) ?_,card_filter]
  · apply sum_congr rfl
    intro j hj
    have inRow := mem_range.mp hj
    have eq : len a (i.val,j) = hook a i j := by
      have := arms shape i inRow
      simp only [len]
      omega
    simp only [f,inRow,true_and,eq]
  intro j _ out
  simp [f,mt mem_range.mpr out]

theorem width_after (a : Shape) (u i : ℕ) :
    width (a.drop u) i = width a (u+i) := by
  simp [width]

theorem height_after (shape : a.Pairwise (· ≥ ·)) (u j : ℕ)
    (cell : u < height a j) : height a j = u + height (a.drop u) j := by
  have t (i) : i < height (a.drop u) j ↔ u+i < height a j := by
    rw [cell_iff (show (a.drop u).Pairwise (· ≥ ·) from shape.drop) _,width_after,cell_iff shape]
  have lo := (t (height a j - u)).not.mpr (by omega)
  have hi := (t (height (a.drop u) j)).not.mp (by omega)
  omega

theorem board_lower (shape : a.Pairwise (· ≥ ·)) (sem : Closed G)
    (bound : ∀ j ∈ G, j ≤ p) (u : ℕ) (mass : p ≤ (a.drop u).sum) :
    G.card ≤ ((board a G).filter fun x => u ≤ x.1).card := by
  have gap := lower (show (a.drop u).Pairwise (· ≥ ·) from shape.drop) sem
  rw [show before G (a.drop u).sum = G from
    filter_eq_self.mpr (fun g hg => (bound g hg).trans mass),
    ← board_card (show (a.drop u).Pairwise (· ≥ ·) from shape.drop)] at gap
  refine gap.trans (card_le_card_of_injOn (fun x => (u+x.1,x.2)) ?_ ?_)
  · intro x hx
    obtain ⟨m,h⟩ := (board_mem (show (a.drop u).Pairwise (· ≥ ·) from shape.drop)).mp hx
    rw [width_after] at m
    refine mem_filter.mpr ⟨(board_mem shape).mpr ⟨m,?_⟩,Nat.le_add_right _ _⟩
    have e := height_after shape u x.2
      (lt_of_le_of_lt (Nat.le_add_right _ _) ((cell_iff shape _ _).mpr m))
    have eq : len a (u+x.1,x.2) = len (a.drop u) x := by
      simp only [len,width_after,e]
      omega
    rwa [eq]
  intro x _ y _ e
  simp only [Prod.mk.injEq,Nat.add_left_cancel_iff] at e
  exact Prod.ext e.1 e.2

theorem board_right (shape : a.Pairwise (· ≥ ·)) (sem : Closed G)
    (bound : ∀ j ∈ G, j ≤ p) (u : ℕ) (mass : p ≤ ((transpose a).drop u).sum) :
    G.card ≤ ((board a G).filter fun x => u ≤ x.2).card := by
  refine (board_lower (order shape) sem bound u mass).trans
    (card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn)
  intro x hx
  obtain ⟨m,h⟩ := mem_filter.mp hx
  obtain ⟨cell,g⟩ := (board_mem (order shape)).mp m
  rw [other shape,cell_iff shape] at cell
  refine mem_filter.mpr ⟨(board_mem shape).mpr ⟨cell,?_⟩,h⟩
  simpa [len,other shape,back shape,add_comm] using g

end HookAudit.Gaps
