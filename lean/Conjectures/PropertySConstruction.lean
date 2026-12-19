import Conjectures.PropertySBlocks
import Conjectures.PropertySRows
import Conjectures.PropertySGraphs

/-! # A directed hypergraph on 481 vertices with Property S and without Property B -/

noncomputable section
namespace PropertyS
open Finset

abbrev V := Fin 4 ⊕ (Σ i : Block, Point (size i))
abbrev Selections := ∀ i : Block, Half (size i)
abbrev Ranks := ∀ i : Block, Split (size i)

theorem total_vertices : Fintype.card V = 481 := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Point,Fintype.card_fin]
  decide +kernel

def row (R : Ranks) (k : Key) (S : Selections) : Edge V where
  verts := (extra k).disjSum (univ.sigma fun i => if usesBlock k i then (S i).val else ∅)
  tails := (extraT k).disjSum (univ.sigma fun i => (R i).take (sign k) (quota k i) (S i))

variable {R : Ranks} {k l : Key} {S T : Selections} {i : Block} {x : Point (size i)}

theorem in_block :
    Sum.inr (Sigma.mk i x) ∈ (row R k S).verts ↔ usesBlock k i ∧ x ∈ (S i).val := by
  by_cases h : usesBlock k i <;> simp [row,h]

theorem in_tail :
    Sum.inr (Sigma.mk i x) ∈ (row R k S).tails ↔
      x ∈ (R i).take (sign k) (quota k i) (S i) := by
  simp [row]

theorem tail_vertex (h : Sum.inr (Sigma.mk i x) ∈ (row R k S).tails) :
    usesBlock k i ∧ x ∈ (S i).val := by
  have ht := in_tail.mp h
  have hc := (R i).count (sign k) _ (S i) (quota_le k i)
  have hp := card_pos.mpr ⟨x,ht⟩
  rw [hc] at hp
  refine ⟨?_,(R i).sub _ _ _ ht⟩
  simp only [usesBlock,bne_iff_ne]
  unfold quota at hp
  omega

theorem row_valid (R : Ranks) (k : Key) (S : Selections) :
    Valid (row R k S) (fun n => 3 ≤ n ∧ n ≤ 163) := by
  refine ⟨?_,?_⟩
  · rintro (a|⟨i,x⟩) ha
    · exact inl_mem_disjSum.mpr (extra_sub k (inl_mem_disjSum.mp ha))
    · exact in_block.mpr (tail_vertex ha)
  have hv : (row R k S).verts.card = volume k := by
    simp only [row,card_disjSum,card_sigma,volume]
    congr 1
    apply sum_congr rfl
    intro i _
    split <;> first | exact (S i).property | rfl
  have ht : (row R k S).tails.card = tailCount k := by
    simp only [row,card_disjSum,card_sigma,tailCount]
    congr 1
    exact sum_congr rfl fun i _ => (R i).count _ _ _ (quota_le k i)
  rw [ht,hv]
  exact row_counts k

theorem opposite (hk : sign k = false) (hl : sign l = true)
    (h₁ : Sum.inr (Sigma.mk i x) ∈ (row R k S).tails)
    (h₂ : Sum.inr (Sigma.mk i x) ∈ (row R l T).tails) :
    ∃ y, Sum.inr (Sigma.mk i x) ≠ y ∧ y ∈ (row R k S).verts ∧ y ∈ (row R l T).verts := by
  obtain ⟨hi,hx⟩ := tail_vertex h₁
  obtain ⟨hi',hx'⟩ := tail_vertex h₂
  rcases across k l hk hl i hi hi' with ha|⟨j,hne,hj,hj'⟩
  · by_contra! h
    have he : (S i).val ∩ (T i).val = {x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,hx'⟩))
      intro y hy
      obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
      apply mem_singleton.mpr
      by_contra hne
      exact h (Sum.inr (Sigma.mk i y)) (by simp [Ne.symm hne]) (in_block.mpr ⟨hi,hy₁⟩)
        (in_block.mpr ⟨hi',hy₂⟩)
    have ht := in_tail.mp h₁
    have ht' := in_tail.mp h₂
    rw [hk] at ht
    rw [hl] at ht'
    exact (R i).safe _ _ ha (S i) (T i) x he ht ht'
  · obtain ⟨y,hy,hy'⟩ := majority_meets (sizes_pos j) (S j) (T j)
    exact ⟨Sum.inr (Sigma.mk j y),by simp [hne],in_block.mpr ⟨hj,hy⟩,
      in_block.mpr ⟨hj',hy'⟩⟩

theorem row_safe (R : Ranks) (k l : Key) (S T : Selections) :
    Safe (row R k S) (row R l T) := by
  rintro (a|⟨i,x⟩) h₁ h₂
  · obtain ⟨b,hb,hb₁,hb₂⟩ := extra_safe k l a (inl_mem_disjSum.mp h₁) (inl_mem_disjSum.mp h₂)
    exact ⟨Sum.inl b,by simpa using hb,inl_mem_disjSum.mpr hb₁,inl_mem_disjSum.mpr hb₂⟩
  by_cases he : sign k = sign l
  · obtain ⟨b,hb₁,hb₂⟩ := shared_extra k l he
    exact ⟨Sum.inl b,by simp,inl_mem_disjSum.mpr hb₁,inl_mem_disjSum.mpr hb₂⟩
  cases hk : sign k <;> cases hl : sign l <;> try exact (he (hk.trans hl.symm)).elim
  · exact opposite hk hl h₁ h₂
  · obtain ⟨y,hx,hy',hy⟩ := opposite hl hk h₂ h₁
    exact ⟨y,hx,hy,hy'⟩

theorem majority {m : ℕ} (hm : 0 < m) (c : Point m → Bool) :
    ∃ b, ∃ s : Half m, ∀ x ∈ s.val, c x = b := by
  obtain ⟨b,s,hs,hc⟩ := pigeon c (n := m-1) (by simp [Point]; omega)
  exact ⟨b,⟨s,by omega⟩,hc⟩

theorem hit (R : Ranks) (c : V → Bool) :
    ∃ k S b, ∀ x ∈ (row R k S).verts, c x = b := by
  have h (i : Block) := majority (sizes_pos i) (fun x => c (Sum.inr (Sigma.mk i x)))
  choose d S hs using h
  obtain ⟨k,b,hx,hi⟩ := fits (fun a => c (Sum.inl a)) d
  refine ⟨k,S,b,?_⟩
  rintro (a|⟨i,x⟩) ha
  · exact hx a (inl_mem_disjSum.mp ha)
  · obtain ⟨hu,hv⟩ := in_block.mp ha
    exact (hs i x hv).trans (hi i hu)

theorem counter : Witness V (fun n => 3 ≤ n ∧ n ≤ 163) := by
  let R : Ranks := fun i => Classical.choice (split_exists (size i))
  choose k S b h using hit R
  exact ⟨fun c => row R (k c) (S c),fun c => ⟨row_valid ..,b c,h c⟩,fun c d => row_safe R (k c) (k d) (S c) (S d)⟩

theorem counterexample : Fintype.card V = 481 ∧
    ∃ H : Graph V, H.S ∧ ¬ H.B ∧
      ∀ e ∈ H.edges, (H.heads e).Nonempty ∧ 3 ≤ e.card ∧ e.card ≤ 163 :=
  ⟨total_vertices,realize counter⟩

end PropertyS
