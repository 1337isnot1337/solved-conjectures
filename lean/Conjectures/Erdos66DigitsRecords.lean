module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsRecords.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsCounts

/-! Reconstruct the full weighted graph on the actual labels. Each row is
the multiplicity function of a multiset, with the output carry as first
argument. Both input carries are retained in a graph. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Erdos66.Digit

variable {α β γ δ : Type*}

structure Labeled (α β : Type*) extends Block where
  l : ℕ → α
  r : ℕ → β

abbrev Row (α β : Type*) := Bool → α → β → ℕ
abbrev Graph (α β : Type*) := Bool → Row α β

namespace Labeled

def fiber (A : Labeled α β) (u : α) (v : β) : Block where
  q := A.q
  pos := A.pos
  left := A.left.filter (fun x ↦ A.l x = u)
  right := A.right.filter (fun y ↦ A.r y = v)
  left_lt _ h := A.left_lt _ (mem_filter.mp h).1
  right_lt _ h := A.right_lt _ (mem_filter.mp h).1

theorem mem_fiber_left (A : Labeled α β) (u : α) (v : β) (x : ℕ) :
    x ∈ (A.fiber u v).left ↔ x ∈ A.left ∧ A.l x = u := mem_filter

theorem mem_fiber_right (A : Labeled α β) (u : α) (v : β) (x : ℕ) :
    x ∈ (A.fiber u v).right ↔ x ∈ A.right ∧ A.r x = v := mem_filter

def entry (A : Labeled α β) (t : ℕ) : Graph α β :=
  fun h e u v ↦ #((A.fiber u v).pairs t h e)

theorem entry_eq (A : Labeled α β) (t : ℕ) (h e : Bool) (u : α) (v : β) :
    A.entry t h e u v =
      #((A.pairs t h e).filter (fun p ↦ (A.l p.1, A.r p.2) = (u,v))) := by
  unfold entry
  congr 1
  ext p
  rw [mem_filter, Block.mem_pairs, Block.mem_pairs]
  simp only [fiber, mem_filter, Prod.mk.injEq]
  tauto

theorem entry_pos {A : Labeled α β} {t : ℕ} {h e : Bool} {u : α} {v : β} :
    0 < A.entry t h e u v ↔
    ∃ p ∈ A.pairs t h e, A.l p.1 = u ∧ A.r p.2 = v := by
  rw [entry_eq, card_pos]
  simp only [Finset.Nonempty, mem_filter, Prod.mk.injEq]

theorem sum_entries [Fintype α] [Fintype β] (A : Labeled α β) (t : ℕ) (h e : Bool) :
    (∑ u, ∑ v, A.entry t h e u v) = #(A.pairs t h e) := by
  have H := card_eq_sum_card_fiberwise (s := A.pairs t h e)
    (t := (univ : Finset (α × β))) (f := fun p ↦ (A.l p.1, A.r p.2))
    (fun _ _ ↦ mem_univ _)
  rw [Fintype.sum_prod_type] at H
  simp_rw [entry_eq]
  exact H.symm

/-- Record the two ordinary rows and a bit for target zero. -/
def record (A : Labeled α β) (t : ℕ) : Row α β × Row α β × Bool :=
  (A.entry t false, A.entry (adjusted A.q t true) false, decide (t = 0))

def replay (s : Row α β × Row α β × Bool) : Graph α β := fun h e u v ↦
  if h then
    if s.2.2 then (if e then s.2.1 false u v else 0)
    else s.2.1 e u v
  else s.1 e u v

theorem replay_record (A : Labeled α β) (t : ℕ) : replay (A.record t) = A.entry t := by
  funext h e u v
  cases h
  · rfl
  · change _ = #((A.fiber u v).pairs t true e)
    rw [Block.pairs_adjusted]
    cases t <;> cases e <;> simp [record, replay, entry, fiber]

def rows (A : Labeled α β) := (range A.q).image (fun t ↦ A.entry t false)

def graphs (A : Labeled α β) := (range A.q).image A.entry

theorem card_graphs_le_radix (A : Labeled α β) : #A.graphs ≤ A.q :=
  card_image_le.trans_eq (card_range _)

/-- One bit and two ordinary lists suffice, independently of the size
of the label alphabets. -/
theorem card_graphs_le_rows (A : Labeled α β) :
    #A.graphs ≤ #A.rows * (#A.rows * 2) := by
  have H : #A.graphs ≤ #(A.rows ×ˢ (A.rows ×ˢ (univ : Finset Bool))) := by
    refine card_le_card_of_surjOn replay ?_
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
    refine ⟨A.record t, ?_, A.replay_record t⟩
    have ht' := adjusted_lt (mem_range.mp ht) true
    exact mk_mem_product (mem_image_of_mem _ ht)
      (mk_mem_product (mem_image_of_mem _ (mem_range.mpr ht')) (mem_univ _))
  simpa only [card_product, card_univ, Fintype.card_bool] using H

/-- Label the concatenation by the ordered pair of actual digit labels. -/
def join (A : Labeled α β) (B : Labeled γ δ) : Labeled (α × γ) (β × δ) where
  toBlock := A.toBlock.join B.toBlock
  l x := (A.l (x % A.q), B.l (x / A.q))
  r y := (A.r (y % A.q), B.r (y / A.q))

theorem fiber_join (A : Labeled α β) (B : Labeled γ δ) (u : α × γ) (v : β × δ) :
    (A.join B).fiber u v = (A.fiber u.1 v.1).join (B.fiber u.2 v.2) := by
  apply Block.extensionality
  · rfl
  · ext x
    rw [mem_fiber_left]
    change x ∈ packSet A.q A.left B.left ∧ _ ↔ x ∈ packSet _ _ _
    rw [mem_packSet A.left_lt, mem_packSet (A.fiber u.1 v.1).left_lt]
    simp only [mem_fiber_left, join, Prod.ext_iff]
    tauto
  · ext y
    rw [mem_fiber_right]
    change y ∈ packSet A.q A.right B.right ∧ _ ↔ y ∈ packSet _ _ _
    rw [mem_packSet A.right_lt, mem_packSet (A.fiber u.1 v.1).right_lt]
    simp only [mem_fiber_right, join, Prod.ext_iff]
    tauto

def compose (g : Graph α β) (g' : Graph γ δ) : Graph (α × γ) (β × δ) :=
  fun h e u v ↦ ∑ z : Bool, g h z u.1 v.1 * g' z e u.2 v.2

/-- Reconstructing from the two component graphs is an equality of
functions on the unchanged variables, including multiplicities. -/
theorem entry_join (A : Labeled α β) (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) :
    (A.join B).entry (t + A.q*s) = compose (A.entry t) (B.entry s) := by
  funext h e u v
  unfold entry
  rw [fiber_join]
  exact Block.card_join (A.fiber u.1 v.1) (B.fiber u.2 v.2) ht s h e

theorem card_graphs_join (A : Labeled α β) (B : Labeled γ δ) :
    #(A.join B).graphs ≤ #A.graphs * #B.graphs := by
  rw [← card_product]
  refine card_le_card_of_surjOn (fun p ↦ compose p.1 p.2) ?_
  intro g hg
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
  have hn' : n < A.q * B.q := mem_range.mp hn
  have ht := Nat.mod_lt n A.pos
  have hs : n / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by rwa [Nat.mul_comm])
  refine ⟨(A.entry (n % A.q), B.entry (n / A.q)), ?_, ?_⟩
  · exact mk_mem_product (mem_image_of_mem _ (mem_range.mpr ht))
      (mem_image_of_mem _ (mem_range.mpr hs))
  · dsimp only
    rw [← A.entry_join B ht, Nat.mod_add_div]

end Labeled
end Erdos66.Digit
