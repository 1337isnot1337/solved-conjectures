module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Compact.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66FullTail
public import Conjectures.Erdos66Bernoulli
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite experiments suffice. Take the failure threshold simultaneously for
all horizons, then pass to one set using agreement on every finite interval. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66

theorem choose_slow {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ j in atTop, P k j) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ᶠ j in atTop, P (a j) j := by
  refine ⟨fun j ↦ Nat.findGreatest (fun k ↦ P k j) j, tendsto_atTop.2 ?_, ?_⟩
  · intro k
    filter_upwards [h k, eventually_ge_atTop k] with j hj hkj
    exact Nat.le_findGreatest (P := fun k ↦ P k j) hkj hj
  · filter_upwards [h 0] with j hj
    exact Nat.findGreatest_spec (P := fun k ↦ P k j) (Nat.zero_le j) hj

theorem cut_eq_on_prefix {A B : Set ℕ} {a b m : ℕ} (hb : b ≤ m)
    (h : ∀ x < m, x ∈ A ↔ x ∈ B) :
    cut (memWeight A) a b = cut (memWeight B) a b := by
  funext x
  unfold cut
  split_ifs with hx
  · simp only [memWeight, h x (hx.2.trans_le hb)]
  · exact rfl

theorem stageGood_local {c : ℝ} {X : ℕ → ℕ} (hX : StrictMono X)
    {A B : Set ℕ} {j : ℕ} {ε : ℝ} (h : ∀ x < X (j+2), x ∈ A ↔ x ∈ B) :
    StageGood c X A j ε ↔ StageGood c X B j ε := by
  unfold StageGood
  dsimp only
  rw [cut_eq_on_prefix le_rfl h, cut_eq_on_prefix (hX.monotone (by omega : j+1 ≤ j+2)) h,
    cut_eq_on_prefix (hX.monotone (by omega : j ≤ j+2)) h]

theorem prefix_compactness {X : ℕ → ℕ} (hX : StrictMono X) {c : ℝ} {e : ℕ → ℝ} {J : ℕ}
    (h : ∀ N : ℕ, ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧
      ∀ j ∈ Ico J N, StageGood c X A j (e j)) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ ∀ᶠ j in atTop, StageGood c X A j (e j) := by
  choose B hpos hgood using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let A := {x | ∀ᶠ N in u, x ∈ B N}
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    obtain ⟨N,hN⟩ := (show ∀ᶠ N in u, x ∈ B N from hx).exists
    exact hpos N x hN
  · filter_upwards [eventually_ge_atTop J] with j hj
    have hmem : ∀ᶠ N in u, ∀ x ∈ range (X (j+2)), x ∈ B N ↔ x ∈ A := by
      apply (eventually_all_finset _).2
      intro x _
      by_cases hx : x ∈ A
      · exact (show ∀ᶠ N in u, x ∈ B N from hx).mono fun _ hn ↦ iff_of_true hn hx
      · have h' : ∀ᶠ N in u, x ∉ B N := Ultrafilter.eventually_not.mpr hx
        exact h'.mono fun _ hn ↦ iff_of_false hn hx
    have ht : ∀ᶠ N in u, j < N := (eventually_gt_atTop j).filter_mono (Ultrafilter.of_le _)
    obtain ⟨N,hN,hN'⟩ := (hmem.and ht).exists
    exact (stageGood_local hX (fun x hx ↦ hN x (mem_range.mpr hx))).mp
      (hgood N j (mem_Ico.mpr ⟨hj,hN'⟩))

theorem exists_avoiding {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} (hs : ∑ x ∈ s, w x = 1)
    {E : Ω → Prop} (h : eventMass s w E < 1) : ∃ x ∈ s, ¬ E x := by
  by_contra! hh
  rw [eventMass, filter_true_of_mem hh, hs] at h
  exact (lt_irrefl _ h)

theorem exists_finite_horizon {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    {E : ℕ → Ω → Prop} {J N : ℕ}
    (h : ∀ j ∈ Ico J N, eventMass s w (E j) ≤ (1/4 : ℝ) * (1/2)^j) :
    ∃ x ∈ s, ∀ j ∈ Ico J N, ¬ E j x := by
  have h₁ : eventMass s w (fun x ↦ ∃ j ∈ Ico J N, E j x) < 1 := by
    refine (eventMass_union_bound hw (Ico J N) E).trans_lt ((sum_le_sum h).trans_lt ?_)
    rw [← mul_sum]
    have h₂ : (∑ j ∈ Ico J N, (1 / 2 : ℝ)^j) ≤ ∑ j ∈ range N, (1 / 2 : ℝ)^j :=
      sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ mem_range.mpr (mem_Ico.mp hm).2)
        fun _ _ _ ↦ by positivity
    linarith [sum_geometric_two_le N]
  obtain ⟨x,hx,hx'⟩ := exists_avoiding hs h₁
  exact ⟨x,hx,fun j hj h' ↦ hx' ⟨j,hj,h'⟩⟩

theorem ordered_limit_of_finite_experiments {Ω : ℕ → Type*}
    {s : ∀ N, Finset (Ω N)} {w : ∀ N, Ω N → ℝ} {A : ∀ N, Ω N → Set ℕ}
    {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    (hw : ∀ N, ∀ ω ∈ s N, 0 ≤ w N ω) (hs : ∀ N, ∑ ω ∈ s N, w N ω = 1)
    (ha : ∀ N, ∀ ω ∈ s N, ∀ x ∈ A N ω, 0 < x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ N > j,
      eventMass (s N) (w N) (fun ω ↦ ¬ StageGood c X (A N ω) j ε) ≤ (1/4 : ℝ) * (1/2)^j) :
    ∃ A : Set ℕ, (∀ x ∈ A, 0 < x) ∧ Tendsto (fun n : ℕ ↦
      (((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / log n) atTop (𝓝 c) := by
  obtain ⟨a,ha₁,ha₂⟩ := choose_slow (fun k : ℕ ↦ h (1/((k:ℝ)+1)) (by positivity))
  let e (j : ℕ) := (1 : ℝ) / ((a j : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp ha₁
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ha₂
  have hfin : ∀ N : ℕ, ∃ B : Set ℕ, (∀ x ∈ B, 0 < x) ∧
      ∀ j ∈ Ico J N, StageGood c X B j (e j) := by
    intro N
    obtain ⟨ω,hω,hω'⟩ := exists_finite_horizon (hw N) (hs N) (J := J) (N := N)
      (E := fun j ω ↦ ¬ StageGood c X (A N ω) j (e j))
      (fun j hj ↦ hJ j (mem_Ico.mp hj).1 N (mem_Ico.mp hj).2)
    exact ⟨A N ω,ha N ω hω, fun j hj ↦ not_not.mp (hω' j hj)⟩
  obtain ⟨B,hB,hB'⟩ := prefix_compactness hX hfin
  refine ⟨B,hB,ordered_limit_of_stage_estimates hc hX hgap ?_⟩
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε),hB'] with j hj hj'
  exact stageGood_mono hj' (le_of_lt hj) ((Nat.succ_pos j).trans_le (hX.id_le _))

end Erdos66
