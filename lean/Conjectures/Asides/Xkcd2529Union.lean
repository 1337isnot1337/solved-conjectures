import Conjectures.Asides.Xkcd2529Defects

/-! # A finite bound uniform in the number of marbles -/

namespace MarbleWalk.Blocks
open Finset
open scoped Classical
noncomputable section

variable {N k h : ℕ} {D α u z B ρ : ℝ}

private theorem subset_bound {T : Finset ℕ} (A : Path → Finset ℕ)
    (hs : T ⊆ range (k-1)) (hA : ∀ w, A w ⊆ T) {t y : ℝ} (hy : 0 ≤ y)
    (hp : ∀ S ⊆ T, t ≤ (S.card:ℝ) → chance (N*k) (fun w => S ⊆ A w) ≤ y) :
    chance (N*k) (fun w => t ≤ ((A w).card:ℝ)) ≤ 2^k * y := by
  let U := T.powerset.filter fun S => t ≤ (S.card:ℝ)
  have hc : (U.card:ℝ) ≤ (2:ℝ)^k := by
    have h₁ := card_filter_le T.powerset (fun S => t ≤ (S.card:ℝ))
    rw [card_powerset] at h₁
    have h₂ : T.card ≤ k := (card_le_card hs).trans (by rw [card_range]; omega)
    exact_mod_cast h₁.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h₂)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hy)
  refine chance_union_bound U (fun S w => S ⊆ A w) ?_ ?_
  · intro w _ hw
    exact ⟨A w,mem_filter.mpr ⟨mem_powerset.mpr (hA w),hw⟩,Subset.rfl⟩
  · intro S hS
    obtain ⟨hs',he⟩ := mem_filter.mp hS
    exact hp S (mem_powerset.mp hs') he

private theorem bad_union (hs : Scale N h D) (hk : 0 < k) (ex : Excess N u)
    (hp : chance N (fun w => ¬Good N h D α 0 w) ≤ Real.exp z)
    (hu : 0 ≤ u) (hz : z ≤ 0) (hb : 2*u+ρ*z ≤ -B*ρ) :
    chance (N*k) (fun w => ρ*k ≤ ((badSet N k h D α w).card:ℝ)) ≤
      2^k * Real.exp (-B*(ρ*k)) := by
  refine subset_bound _ Subset.rfl (fun _ => filter_subset _ _) (Real.exp_pos _).le ?_
  intro S hS ht
  apply (many_bad hs hk ex hp hS).trans
  rw [Real.exp_le_exp]
  have he : (k:ℝ) + 1 ≤ 2*k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  linarith [mul_le_mul_of_nonneg_right he hu,mul_le_mul_of_nonpos_right ht hz,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg k)]

private theorem hit_union (hs : Scale N h D) (ha : 0 < α) (hB : 0 < B)
    (he : 1003 ≤ D * α^2 * Real.exp (-B)) (a b : ℕ) :
    chance (N*k) (fun w => ρ*k ≤ ((hitSet N k h D α a b w).card : ℝ)) ≤
      2^k * Real.exp (-B*(ρ*k)) := by
  refine subset_bound (hitSet N k h D α a b) (T := free k a b) (filter_subset _ _) (fun _ => filter_subset _ _)
    (Real.exp_pos _).le ?_
  intro S hS ht
  have e : ((space (N*k)).filter fun w => S ⊆ hitSet N k h D α a b w) =
      allHit N k h D α a b S := by
    ext w
    simp only [allHit,mem_filter]
    refine and_congr_right fun _ => ⟨fun h j hj => (mem_filter.mp (h hj)).2,
      fun h j hj => mem_filter.mpr ⟨hS hj,h j hj⟩⟩
  rw [chance,volume_eq,e,div_le_iff₀ (count_pos _)]
  apply (joint_hits hs ha he (Real.exp_pos _) hS).trans
  apply mul_le_mul_of_nonneg_right _ (count_pos _).le
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hB.le)

/-- No infinite-walk estimate is needed for this finite reduction. -/
theorem upper_reduction (hs : Scale N h D) (hk : 0 < k) (ha : 0 < α)
    (hB : 0 < B) (hr : 0 < ρ) (he : 1003 ≤ D * α^2 * Real.exp (-B))
    (ex : Excess N u) (hp : chance N (fun w => ¬Good N h D α 0 w) ≤ Real.exp z)
    (hu : 0 ≤ u) (hz : z ≤ 0) (hb : 2*u+ρ*z ≤ -B*ρ) :
    chance (N*k) (fun w => 2+2*ρ*k ≤ (maximum N k w : ℝ)) ≤
      (1+(k:ℝ)^2) * 2^k * Real.exp (-B*(ρ*k)) := by
  let A (w : Path) := ρ*k ≤ ((badSet N k h D α w).card:ℝ)
  let H (i : ℕ × ℕ) (w : Path) := ρ*k ≤ ((hitSet N k h D α i.1 i.2 w).card:ℝ)
  let P := range k ×ˢ range k
  have hwit : chance (N*k) (fun w => 2+2*ρ*k ≤ (maximum N k w : ℝ)) ≤
      chance (N*k) (fun w => A w ∨ ∃ i ∈ P, H i w) := by
    refine chance_mono ?_
    intro w hw hm
    have hN : 0 < N := by have := hs.large; unfold margin at this; omega
    have hm' : 2 ≤ maximum N k w := by
      have h₂ : (2:ℝ) ≤ maximum N k w := le_trans (le_add_of_nonneg_right (by positivity)) hm
      exact_mod_cast h₂
    obtain ⟨a,ha',b,hb',bound⟩ := witness hN hw hm' h D α
    have bound' : (maximum N k w : ℝ) ≤
        2 + ((badSet N k h D α w).card:ℝ) + (hitSet N k h D α a b w).card := by
      exact_mod_cast bound
    by_cases h' : A w
    · exact Or.inl h'
    · refine Or.inr ⟨(a,b),mem_product.mpr ⟨ha',hb'⟩,?_⟩
      dsimp only [H]
      unfold A at h'
      linarith
  apply (hwit.trans (chance_union _ _ _)).trans
  have hit := chance_union_bound (n := N*k) (P := fun w => ∃ i ∈ P, H i w)
    P H (fun _ _ e => e) (fun i _ => hit_union (ρ := ρ) hs ha hB he i.1 i.2)
  apply (add_le_add (bad_union hs hk ex hp hu hz hb) hit).trans
  simp only [P,card_product,card_range,Nat.cast_mul]
  exact le_of_eq (by ring)

end
end MarbleWalk.Blocks
