module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsGraph.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GraphTruncate

/-! Turning a table of ordered multiplicities into a weighted graph.
The maps refer to the original random variables and need be injective
and disjoint only on the two finite sets of labels. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66

structure BipartiteLabels (α β V : Type*) where
  left : Finset α
  right : Finset β
  l : α → V
  r : β → V
  l_inj : Set.InjOn l left
  r_inj : Set.InjOn r right
  sep : ∀ a ∈ left, ∀ b ∈ right, l a ≠ r b

namespace BipartiteLabels

variable {α β V : Type*} (A : BipartiteLabels α β V) (m : α → β → ℕ)

def vertices := A.left.image A.l ∪ A.right.image A.r

def pair (p : α × β) : Finset V := {A.l p.1, A.r p.2}

def active := (A.left ×ˢ A.right).filter (fun p ↦ 0 < m p.1 p.2)

def edges := (A.active m).image A.pair

def weight (e : Finset V) : ℝ :=
  ∑ p ∈ A.left ×ˢ A.right with A.pair p = e, (m p.1 p.2 : ℝ)

theorem l_mem {a : α} (ha : a ∈ A.left) : A.l a ∈ A.vertices :=
  mem_union_left _ (mem_image_of_mem _ ha)

theorem r_mem {b : β} (hb : b ∈ A.right) : A.r b ∈ A.vertices :=
  mem_union_right _ (mem_image_of_mem _ hb)

theorem pair_inj : Set.InjOn A.pair (A.left ×ˢ A.right : Finset (α × β)) := by
  intro x hx y hy h
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  have hl : A.l x.1 ∈ A.pair y := h ▸ (show A.l x.1 ∈ A.pair x by simp [pair])
  have hr : A.r x.2 ∈ A.pair y := h ▸ (show A.r x.2 ∈ A.pair x by simp [pair])
  simp only [pair, mem_insert, mem_singleton] at hl hr
  exact Prod.ext (A.l_inj hx₁ hy₁ (hl.resolve_right (A.sep _ hx₁ _ hy₂)))
    (A.r_inj hx₂ hy₂ (hr.resolve_left (A.sep _ hy₁ _ hx₂).symm))

theorem mem_edges {e : Finset V} :
    e ∈ A.edges m ↔ ∃ a ∈ A.left, ∃ b ∈ A.right, 0 < m a b ∧ {A.l a, A.r b} = e := by
  constructor
  · intro he
    obtain ⟨⟨a,b⟩, hp, h⟩ := mem_image.mp he
    obtain ⟨hp, hm⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact ⟨a,ha,b,hb,hm,h⟩
  · rintro ⟨a,ha,b,hb,hm,h⟩
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mk_mem_product ha hb, hm⟩, h⟩

theorem twoGraph : TwoGraph (A.edges m) A.vertices where
  contained e he := by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := (A.mem_edges m).mp he
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact A.l_mem ha
    · exact A.r_mem hb
  pair e he := by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := (A.mem_edges m).mp he
    exact card_pair (A.sep _ ha _ hb)

theorem weight_pair {a : α} {b : β} (ha : a ∈ A.left) (hb : b ∈ A.right) :
    A.weight m {A.l a, A.r b} = m a b := by
  have H : (A.left ×ˢ A.right).filter (fun p ↦ A.pair p = {A.l a, A.r b}) = {(a,b)} := by
    ext p
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hp,he⟩
      exact A.pair_inj hp (mk_mem_product ha hb) he
    · rintro rfl
      exact ⟨mk_mem_product ha hb, rfl⟩
  rw [weight, H, sum_singleton]

theorem weight_bounds {M : ℝ} (hm : ∀ a ∈ A.left, ∀ b ∈ A.right, (m a b : ℝ) ≤ M) :
    ∀ e ∈ A.edges m, A.weight m e ∈ Set.Icc (1 : ℝ) M := by
  intro e he
  obtain ⟨a, ha, b, hb, h, rfl⟩ := (A.mem_edges m).mp he
  rw [A.weight_pair m ha hb]
  exact ⟨by exact_mod_cast (show 1 ≤ m a b from h), hm a ha b hb⟩

theorem sum_edges (f : Finset V → ℝ) :
    (∑ e ∈ A.edges m, f e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, if 0 < m a b then f {A.l a, A.r b} else 0 := by
  unfold edges active
  rw [sum_image (A.pair_inj.mono (filter_subset _ _)), sum_filter, sum_product]
  rfl

theorem weighted_sum (f : Finset V → ℝ) :
    (∑ e ∈ A.edges m, f e * A.weight m e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, f {A.l a, A.r b} * m a b := by
  rw [A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb]
  by_cases h : 0 < m a b
  · simp [h]
  · simp [Nat.eq_zero_of_not_pos h]

theorem weightedMean (p : V → ℝ) :
    (∑ e ∈ A.edges m, (∏ v ∈ e, p v) * A.weight m e) =
      ∑ a ∈ A.left, ∑ b ∈ A.right, (p (A.l a) * p (A.r b)) * m a b := by
  rw [A.weighted_sum m]
  exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ by rw [prod_pair (A.sep a ha b hb)]

theorem graphWeight_eq (C : Finset V) :
    graphWeight (A.edges m) C (A.weight m) =
      ∑ a ∈ A.left, ∑ b ∈ A.right,
        if A.l a ∈ C ∧ A.r b ∈ C then (m a b : ℝ) else 0 := by
  unfold graphWeight presentEdges
  rw [sum_filter, A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb]
  by_cases h : 0 < m a b
  · simp [h, insert_subset_iff]
  · simp [Nat.eq_zero_of_not_pos h]

end BipartiteLabels
end Erdos66
