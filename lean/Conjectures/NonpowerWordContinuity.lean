import Conjectures.NonpowerWordRanks

/-! Uniform approximation of continuous ranked tests by sample statistics.
Continuity refers to the product topology. On the compact cube, a single
coordinatewise tolerance works everywhere, in all finite degrees. -/

namespace FerayNonpower

open Equiv Equiv.Perm Filter Topology
open scoped Classical
noncomputable section

def rankCube : Set (ℕ → ℝ) := {x | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1}

theorem compact_rankCube : IsCompact rankCube :=
  isCompact_pi_infinite (s := fun _ : ℕ => Set.Icc (0 : ℝ) 1) fun _ => isCompact_Icc

variable {F : (ℕ → ℝ) → ℝ}

theorem rank_modulus (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ rankCube, ∀ y ∈ rankCube,
      (∀ k, |x k - y k| ≤ δ) → |F x - F y| ≤ ε := by
  by_contra! hn
  let d := fun n : ℕ => (1 : ℝ) / (n + 1)
  choose x hx y hy hxy hbad using fun n => hn (d n) (by unfold d; positivity)
  obtain ⟨a,_,φ,hφ,hx'⟩ := compact_rankCube.tendsto_subseq hx
  have hd : Tendsto (d ∘ φ) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hy' : Tendsto (y ∘ φ) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have h := tendsto_pi_nhds.mp hx' k
    have hl := h.sub hd
    have hu := h.add hd
    rw [sub_zero] at hl
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
    · intro n
      have hle := (abs_sub_le_iff.mp (hxy (φ n) k)).1
      simp only [Function.comp_apply]
      linarith
    · intro n
      exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hxy (φ n) k)).2
  have hz := ((hF.continuousAt.tendsto.comp hx').sub (hF.continuousAt.tendsto.comp hy')).abs
  rw [sub_self, abs_zero] at hz
  obtain ⟨n,hn'⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  exact (hbad (φ n)).not_ge hn'.le

theorem rank_bound (hF : Continuous F) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ rankCube, |F x| ≤ M := by
  obtain ⟨M,hM⟩ := compact_rankCube.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨|M|,abs_nonneg _,fun x hx => (Real.norm_eq_abs _).symm.le.trans
    ((hM x hx).trans (le_abs_self _))⟩

theorem rank_approx_point (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {V C J : Type*} [Fintype V] [Fintype C] [Fintype J]
      (c : V → C) (p : J → V),
      |F (blockRanks (byLabel (c ∘ p))) - F (blockRanks (byLabel c))| ≤
        ε + A * squareError c p := by
  obtain ⟨δ,hδ,hm⟩ := rank_modulus hF hε
  obtain ⟨M,hM,hb⟩ := rank_bound hF
  refine ⟨2 * M / δ ^ 2,by positivity,?_⟩
  intro V C J _ _ _ c p
  have hx : blockRanks (byLabel (c ∘ p)) ∈ rankCube := blockRanks_bounds _
  have hy : blockRanks (byLabel c) ∈ rankCube := blockRanks_bounds _
  by_cases h : squareError c p ≤ δ ^ 2
  · have hp : 0 ≤ squareError c p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (hm _ hx _ hy fun k => (sampled_ranks c p k).trans
      (Real.sqrt_le_iff.mpr ⟨hδ.le,h⟩)).trans (le_add_of_nonneg_right (by positivity))
  · refine (abs_sub _ _).trans ((add_le_add (hb _ hx) (hb _ hy)).trans ?_)
    rw [← two_mul]
    refine le_add_of_nonneg_of_le hε.le ?_
    exact (div_mul_cancel₀ (2*M) (by positivity : δ^2 ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity))

end
end FerayNonpower
