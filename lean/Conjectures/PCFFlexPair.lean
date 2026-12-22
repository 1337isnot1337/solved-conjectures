import Conjectures.PCFFlexTargets

/-! Sum the losses for ordered nonedges. A common outside-list color
also gives slack, so the pair palette need not be cut down to A x. -/

namespace PCF.FirstLaw
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C] {N : V → Finset V}
  {A : V → Finset C} {x : V} {f : V → Option C} {Q : ℕ} {α : ℝ}

theorem joint_bound (lists : ∀ i, (A i).card = Q)
    (hf : Sparse N (N x) f Q α) (i j : V) (hi : i ∈ N x) (hj : j ∈ N x) :
    (Q:ℝ) ≤ (outside N A (N x) f i ∩ outside N A (N x) f j).card +
      (4*α*Q + (A i \ A x).card + (A j \ A x).card) := by
  let L := outside N A (N x) f
  have sub : L i ∪ L j ⊆ A x ∪ (A i \ A x) ∪ (A j \ A x) := by
    intro c hc
    have h : c ∈ A i ∨ c ∈ A j := (mem_union.mp hc).imp
      (fun e => (mem_sdiff.mp e).1) (fun e => (mem_sdiff.mp e).1)
    simp only [mem_union,mem_sdiff]
    tauto
  have hu : (L i ∪ L j).card ≤ Q + (A i \ A x).card + (A j \ A x).card := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_right ((card_union_le _ _).trans (by rw [lists])) _
  have he : ((L i ∪ L j).card:ℝ) + (L i ∩ L j).card = (L i).card + (L j).card :=
    by exact_mod_cast card_union_add_card_inter (L i) (L j)
  have hu' : ((L i ∪ L j).card:ℝ) ≤ Q + ((A i \ A x).card:ℝ) + (A j \ A x).card :=
    by exact_mod_cast hu
  have hl (k : V) (hk : k ∈ N x) : (Q:ℝ) - 2*α*Q ≤ (L k).card := by
    have hh := outside_card N A (N x) f k
    rw [lists] at hh
    exact (sub_le_sub_left (hf k hk) _).trans hh
  change (Q:ℝ) ≤ ((L i ∩ L j).card:ℝ) + _
  linarith only [hl i hi,hl j hj,he,hu']

theorem total_cost (ha : 0 ≤ α) (hs : (N x).card ≤ Q) (A : V → Finset C) :
    ∑ p ∈ gaps N x, (4*α*Q + ((A p.1 \ A x).card:ℝ) + (A p.2 \ A x).card) ≤
      4*α*Q^3 + 2*Q*deficit N A x := by
  let d (i : V) := ((A i \ A x).card:ℝ)
  have sub : gaps N x ⊆ N x ×ˢ N x := by
    intro p hp
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hi,hj⟩
  let n := ((N x).card:ℝ)
  have hn : n ≤ Q := by unfold n; exact_mod_cast hs
  have hd : 0 ≤ deficit N A x := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ p ∈ N x ×ˢ N x, (4*α*Q + d p.1 + d p.2) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by unfold d; positivity
    _ = 4*α*Q*n^2 + 2*n*deficit N A x := by
      simp only [sum_product,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,card_product,Nat.cast_mul]
      unfold n deficit d
      ring
    _ ≤ 4*α*Q*(Q:ℝ)^2 + 2*Q*deficit N A x := by
      have hn' : 0 ≤ n := by unfold n; positivity
      gcongr
    _ = _ := by ring

variable [Fintype C]

theorem pair_count (ha : 0 ≤ α) (hs : (N x).card ≤ Q) (lists : ∀ i, (A i).card = Q)
    (hf : Sparse N (N x) f Q α) :
    (gaps N x).card * (Q:ℝ) ≤
      2 * ∑ c, ((two (gaps N x) (outside N A (N x) f) c).card:ℝ) +
      (4*α*Q^3 + 2*Q*deficit N A x) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (add_le_add (two_card (gaps N x) (outside N A (N x) f)) (total_cost ha hs A))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hi,hj,_⟩ := mem_offDiag.mp (mem_filter.mp hp).1
  exact joint_bound lists hf _ _ hi hj

end
end PCF.FirstLaw
