module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsDiagonal.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsValid

/-! The one equal column. Ordered label pairs use the same map on both
sides. Discard loops for the random graph and retain both orientations
in the exact table. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Diagonal

variable {α V : Type*} [Fintype α]
variable (l : α → V) (m : α → α → ℕ)

def pair (z : α × α) : Finset V := {l z.1, l z.2}

def active := (univ : Finset (α × α)).filter (fun z ↦ z.1 ≠ z.2 ∧ 0 < m z.1 z.2)

def edges := (active m).image (pair l)

theorem mem_edges {e : Finset V} :
    e ∈ edges l m ↔ ∃ a b, a ≠ b ∧ 0 < m a b ∧ {l a,l b} = e := by
  simp only [edges, active, pair, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
    and_assoc]

theorem twoGraph {S : Finset V} (hl : Function.Injective l) (hs : ∀ u, l u ∈ S) :
    TwoGraph (edges l m) S where
  contained e he := by
    obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
    exact insert_subset (hs u) (singleton_subset_iff.mpr (hs v))
  pair e he := by
    obtain ⟨u,v,h,_,rfl⟩ := (mem_edges l m).mp he
    exact card_pair (hl.ne h)

theorem sum_edges {w : Finset V → ℝ} (hw : ∀ e ∈ edges l m, 0 ≤ w e) :
    (∑ e ∈ edges l m, w e) ≤
      ∑ u, ∑ v, if u ≠ v ∧ 0 < m u v then w {l u, l v} else 0 := by
  have h := sum_image_le_of_nonneg (g := pair l) (s := active m) hw
  rw [active, sum_filter, Fintype.sum_prod_type] at h
  exact h

theorem graphMean_le (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u)) :
    graphMean (edges l m) p ≤ mass (p ∘ l) (p ∘ l) m := by
  unfold graphMean
  refine le_trans (sum_edges l m ?_) ?_
  · intro e he
    obtain ⟨u,v,h,_,rfl⟩ := (mem_edges l m).mp he
    rw [prod_pair (hl.ne h)]
    exact mul_nonneg (hp _) (hp _)
  · refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
    split_ifs with h
    · rw [prod_pair (hl.ne h.1)]
      exact le_mul_of_one_le_right (mul_nonneg (hp u) (hp v))
        (by exact_mod_cast (show 1 ≤ m u v from h.2))
    · exact mul_nonneg (mul_nonneg (hp u) (hp v)) (Nat.cast_nonneg _)

theorem neighbor_at (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u)) (a : α) :
    neighborMass (edges l m) p (l a) ≤
      (∑ v, p (l v) * m a v) + (∑ u, p (l u) * m u a) := by
  let w : Finset V → ℝ := fun e ↦ if l a ∈ e then ∏ t ∈ e.erase (l a), p t else 0
  have hw (e) (he : e ∈ edges l m) : 0 ≤ w e := by
    unfold w
    split
    · obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
      refine prod_nonneg fun t ht ↦ ?_
      have ht' := (mem_erase.mp ht).2
      simp only [mem_insert, mem_singleton] at ht'
      rcases ht' with rfl | rfl <;> exact hp _
    · exact le_rfl
  rw [neighborMass, incidentEdges, sum_filter]
  refine le_trans (sum_edges l m hw) ?_
  calc
    _ ≤ ∑ u, ∑ v, ((if u = a then p (l v) * (m u v : ℝ) else 0) +
          (if v = a then p (l u) * (m u v : ℝ) else 0)) := by
      refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
      have ht (b) : 0 ≤ p (l b) * (m u v : ℝ) := mul_nonneg (hp b) (Nat.cast_nonneg _)
      by_cases h : u ≠ v ∧ 0 < m u v
      · rw [ite_eq_left h]
        have hf (b) := le_mul_of_one_le_right (hp b)
          (show (1:ℝ) ≤ m u v by exact_mod_cast (show 1 ≤ m u v from h.2))
        have hn : l u ∉ ({l v} : Finset V) := fun hh ↦ hl.ne h.1 (mem_singleton.mp hh)
        have hn' : l v ∉ ({l u} : Finset V) := fun hh ↦ hl.ne h.1 (mem_singleton.mp hh).symm
        by_cases hu : u = a
        · subst a
          simpa [w, h.1.symm, erase_insert hn] using hf v
        · by_cases hv : v = a
          · subst a
            rw [pair_comm (l u) (l v)]
            simpa [w, hu, erase_insert hn'] using hf u
          · simp [hu, hv, hl.eq_iff, Ne.symm hu, Ne.symm hv]
      · rw [ite_eq_right h]
        exact add_nonneg (ite_nonneg (ht _) le_rfl) (ite_nonneg (ht _) le_rfl)
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm]
      simp

theorem neighbor_le (hl : Function.Injective l) {p : V → ℝ} (hp : ∀ u, 0 ≤ p (l u))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hh : ∀ a, (∑ v, p (l v) * m a v) + (∑ u, p (l u) * m u a) ≤ Δ) (t : V) :
    neighborMass (edges l m) p t ≤ Δ := by
  by_cases ht : ∃ a, l a = t
  · obtain ⟨a,rfl⟩ := ht
    exact (neighbor_at l m hl hp a).trans (hh a)
  · have hz : incidentEdges (edges l m) t = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he hte
      obtain ⟨u,v,_,_,rfl⟩ := (mem_edges l m).mp he
      simp only [mem_insert, mem_singleton] at hte
      rcases hte with h | h
      · exact ht ⟨u,h.symm⟩
      · exact ht ⟨v,h.symm⟩
    rw [neighborMass, hz, sum_empty]
    exact hΔ

def hits (C : Finset V) := (active m).filter (fun z ↦ pair l z ⊆ C)

theorem mem_hits {C : Finset V} {u v : α} :
    (u,v) ∈ hits l m C ↔ u ≠ v ∧ 0 < m u v ∧ l u ∈ C ∧ l v ∈ C := by
  simp [hits, active, pair, and_assoc, insert_subset_iff]

theorem hits_card (hl : Function.Injective l) (C : Finset V) :
    #(hits l m C) ≤ 2 * #(presentEdges (edges l m) C) := by
  refine card_le_mul_card_image_of_maps_to (f := pair l) ?_ 2 ?_
  · intro z hz
    obtain ⟨ha,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha,hc⟩
  · intro e he
    obtain ⟨a,b,_,_,rfl⟩ := (mem_edges l m).mp (mem_filter.mp he).1
    refine le_trans (card_le_card (t := {(a,b),(b,a)}) ?_) card_le_two
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hh⟩ := mem_filter.mp h
    have hn := ((mem_hits l m).mp hx).1
    have hx' : l x ∈ ({l a,l b} : Finset V) := hh ▸ (show l x ∈ pair l (x,y) by simp [pair])
    have hy' : l y ∈ ({l a,l b} : Finset V) := hh ▸ (show l y ∈ pair l (x,y) by simp [pair])
    simp only [mem_insert, mem_singleton, hl.eq_iff] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all

open ColumnMaps

theorem selected_le (hl : Function.Injective l) (C : Finset V)
    {G : ℝ} (hG : 0 ≤ G) (h : ∀ u v, (m u v : ℝ) ≤ G) :
    mass (selected C ∘ l) (selected C ∘ l) m ≤
      ((∑ u, ∑ v, if u = v then m u v else 0 : ℕ) : ℝ) +
        2 * #(presentEdges (edges l m) C) * G := by
  have hc : ((#(hits l m C) : ℝ) * G) ≤ 2 * #(presentEdges (edges l m) C) * G := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hits_card l m hl C) hG
  refine le_trans ?_ (add_le_add_right hc _)
  change _ ≤ _ + ((_ : ℕ) : ℝ) * G
  rw [← nsmul_eq_mul, ← sum_const, hits, sum_filter, active, sum_filter, Fintype.sum_prod_type]
  simp only [Nat.cast_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  by_cases he : u = v
  · subst v
    by_cases ha : l u ∈ C <;> simp [selected, ha]
  · by_cases hp : 0 < m u v
    · by_cases ha : l u ∈ C <;> by_cases hb : l v ∈ C <;>
        simp [selected, he, hp, pair, ha, hb, insert_subset_iff, h u v]
    · simp [he, Nat.eq_zero_of_not_pos hp]

end Erdos66.Digit.Diagonal
