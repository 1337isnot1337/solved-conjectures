import Conjectures.PerturbedSquaresLimits

/-! The attaining example and total primitivity under o(√X) changes. -/

namespace PerturbedSquares
open Finset
noncomputable section

open Filter
open scoped Topology symmDiff

theorem sharpness : sqs.Nontrivial ∧ ({0,1} : Set ℕ).Nontrivial ∧
    Tendsto (ratio (sums sqs {0,1})) atTop (𝓝 1) := by
  have hq : sqs.Nontrivial := ⟨0,⟨0,rfl⟩,1,⟨1,rfl⟩,by decide⟩
  have hB : ({0,1} : Set ℕ).Nontrivial := ⟨0,by simp,1,by simp,by decide⟩
  refine ⟨hq,hB,tendsto_order.mpr ⟨fun _ h => below_one hq hB h,fun c hc => ?_⟩⟩
  have bound : ∀ X, (errors (sums sqs {0,1}) X).card ≤ size X := by
    intro X
    have hs : errors (sums sqs {0,1}) X ⊆ (cut sqs X).image (· + 1) := by
      intro y hy
      obtain ⟨h,h'⟩ := mem_errors.mp hy
      rcases h' with ⟨⟨a,ha,b,hb,rfl⟩,hn⟩|⟨hs,hn⟩
      · rcases (show b = 0 ∨ b = 1 by simpa using hb) with rfl|rfl
        · exact (hn ha).elim
        exact mem_image.mpr ⟨a,mem_cut.mpr ⟨by omega,ha⟩,rfl⟩
      · exact (hn ⟨y,hs,0,by simp,rfl⟩).elim
    exact (card_le_card hs).trans (card_image_le.trans_eq (card_squares X))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (1/(c-1)))] with x hx h
  have hh := (div_lt_iff₀ (sub_pos.mpr hc)).mp h
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr hx)).mpr
  refine (Nat.cast_le.mpr (bound _)).trans_lt ((size_real hx).2.trans_lt ?_)
  linarith only [hh]

def TotallyPrimitive (S : Set ℕ) : Prop :=
  ∀ A B : Set ℕ, A.Nontrivial → B.Nontrivial →
    ¬ ∀ᶠ n in atTop, n ∈ S ↔ n ∈ sums A B

/-- Either convention for the reference sequence is allowed. -/
theorem primitive_of_eventual_squares {S Q : Set ℕ}
    (hq : ∀ᶠ n in atTop, n ∈ Q ↔ n ∈ sqs)
    (h : Tendsto (fun x : ℝ => ((cut (S ∆ Q) ⌊x⌋₊).card : ℝ) / Real.sqrt x) atTop (𝓝 0)) :
    TotallyPrimitive S := by
  intro A B ha hb he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and hq)
  have bound : ∀ X, (errors (sums A B) X).card ≤ (cut (S ∆ Q) X).card + N := by
    intro X
    have hs : errors (sums A B) X ⊆ cut (S ∆ Q) X ∪ range N := by
      intro y hy
      by_cases hy' : y < N
      · exact mem_union_right _ (mem_range.mpr hy')
      obtain ⟨hr,hq'⟩ := hN _ (le_of_not_gt hy')
      obtain ⟨hh,hy⟩ := mem_errors.mp hy
      apply mem_union_left
      refine mem_cut.mpr ⟨hh,?_⟩
      change y ∈ S ∧ y ∉ Q ∨ y ∈ Q ∧ y ∉ S
      rwa [hr,hq']
    exact (card_le_card hs).trans ((card_union_le _ _).trans_eq (by rw [card_range]))
  obtain ⟨x,hx,hx',hx'',hx'''⟩ := ((below_one ha hb (by norm_num : (1/2 : ℝ) < 1)).and
    ((h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))).and
      ((eventually_gt_atTop (0 : ℝ)).and
        (Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (4*(N : ℝ))))))).exists
  have hp := Real.sqrt_pos.mpr hx''
  have h₁ := (lt_div_iff₀ hp).mp hx
  have h₂ := (div_lt_iff₀ hp).mp hx'
  have h₃ : ((errors (sums A B) ⌊x⌋₊).card : ℝ) ≤
      (cut (S ∆ Q) ⌊x⌋₊).card + (N : ℝ) := by exact_mod_cast bound ⌊x⌋₊
  change 4*(N : ℝ) ≤ Real.sqrt x at hx'''
  linarith only [h₁,h₂,h₃,hx''']

theorem total_primitivity {S : Set ℕ} (h : Tendsto (ratio S) atTop (𝓝 0)) :
    TotallyPrimitive S :=
  primitive_of_eventual_squares (Q := sqs) (Eventually.of_forall fun _ => Iff.rfl) h

theorem yip_conjecture_1_1 {S : Set ℕ}
    (h : Tendsto (fun x : ℝ =>
      ((cut (S ∆ {s : ℕ | 0 < s ∧ s ∈ sqs}) ⌊x⌋₊).card : ℝ) / Real.sqrt x)
      atTop (𝓝 0)) : TotallyPrimitive S := by
  refine primitive_of_eventual_squares ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact and_iff_right hn

end
end PerturbedSquares
