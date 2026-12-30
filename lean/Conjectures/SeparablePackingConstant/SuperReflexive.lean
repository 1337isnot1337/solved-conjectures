import Conjectures.SeparablePackingConstant.Trees
import Conjectures.SeparablePackingConstant.Reflexive
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Super-reflexive spaces

A real normed space is super-reflexive if every Banach space that is finitely representable in it
is reflexive. An ultrapower of `X` is finitely representable in `X`. If `X` contained separated
trees of every finite depth in one ball, an ultrapower would contain an infinite one, which
is impossible in a reflexive space. With `gammaStar_le_of_no_tree` this proves the first part of
Theorem 2 and of Theorem 3 (2) without Enflo's renorming theorem.
-/

namespace SeparablePackingConstant

open Set Filter Topology L1SumsPackingConstant
open scoped ENNReal

universe u

/-- `Y` is finitely representable in `X`: every finite-dimensional subspace of `Y` embeds into `X`
with distortion at most `1 + ε`, for every `ε > 0`. -/
def FinitelyRepresentable (Y X : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ F : Submodule ℝ Y, FiniteDimensional ℝ F → ∀ ε : ℝ, 0 < ε →
    ∃ T : F →ₗ[ℝ] X, ∀ y, ‖y‖ ≤ ‖T y‖ ∧ ‖T y‖ ≤ (1 + ε) * ‖y‖

/-- `X` is super-reflexive: every Banach space that is finitely representable in `X` is
reflexive. -/
def IsSuperReflexive (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    FinitelyRepresentable Y X → IsReflexiveSpace Y

section ultrapower

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Bounded sequences in `X`. -/
abbrev BSeq := lp (fun _ : ℕ => X) ∞

/-- Bounded sequences that tend to `0` along the ultrafilter. -/
noncomputable def nullSeq : Submodule ℝ (BSeq X) where
  carrier := {x | Tendsto (fun n => ‖x n‖) (hyperfilter ℕ) (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_add_le (x n) (y n)) ?_
    simpa using Tendsto.add hx hy
  smul_mem' := by
    intro c x hx
    have : Tendsto (fun n => ‖c‖ * ‖x n‖) (hyperfilter ℕ) (𝓝 (‖c‖ * 0)) :=
      Tendsto.const_mul _ hx
    simpa [norm_smul] using this

variable {X}

theorem mem_nullSeq {x : BSeq X} :
    x ∈ nullSeq X ↔ Tendsto (fun n => ‖x n‖) (hyperfilter ℕ) (𝓝 0) := Iff.rfl

theorem isClosed_nullSeq : IsClosed (nullSeq X : Set (BSeq X)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  rw [SetLike.mem_coe, mem_nullSeq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm, hxm⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.1 (mem_nullSeq.1 hm)) (ε / 2) (by positivity)] with n hn
  rw [Real.dist_0_eq_abs, abs_norm] at hn ⊢
  have h1 : ‖(x - m) n‖ ≤ ‖x - m‖ := lp.norm_apply_le_norm (by simp) _ n
  rw [dist_eq_norm] at hxm
  have h2 : ‖x n‖ ≤ ‖m n‖ + ‖(x - m) n‖ := by
    have : x n = m n + (x - m) n := by simp
    nth_rw 1 [this]; exact norm_add_le _ _
  linarith

instance : IsClosed (nullSeq X : Set (BSeq X)) := isClosed_nullSeq

variable (X) in
/-- The ultrapower of `X` over a nonprincipal ultrafilter on `ℕ`. -/
abbrev Ultrapower := BSeq X ⧸ nullSeq X

/-- The norm in the ultrapower is the limit of the norms along the ultrafilter. -/
theorem tendsto_norm_mk (x : BSeq X) :
    Tendsto (fun n => ‖x n‖) (hyperfilter ℕ) (𝓝 ‖(Submodule.Quotient.mk x : Ultrapower X)‖) := by
  classical
  obtain ⟨L, -, hL⟩ := exists_ultralimit (F := hyperfilter ℕ) (a := fun n => ‖x n‖) (b := ‖x‖)
    fun n => by rw [abs_norm]; exact lp.norm_apply_le_norm (by simp) x n
  have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun n => norm_nonneg _)
  suffices h : ‖(Submodule.Quotient.mk x : Ultrapower X)‖ = L by rwa [h]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hS : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ‖x n‖ < L + ε :=
      hL.eventually (gt_mem_nhds (by linarith))
    let y : BSeq X := ⟨fun n => if ‖x n‖ < L + ε then x n else 0, by
      refine memℓp_infty ⟨L + ε, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      split_ifs with h
      · exact h.le
      · simp; linarith⟩
    have hyx : (Submodule.Quotient.mk x : Ultrapower X) = Submodule.Quotient.mk y := by
      rw [Submodule.Quotient.eq, mem_nullSeq]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hS] with n hn
      change 0 = ‖x n - (if ‖x n‖ < L + ε then x n else 0)‖
      rw [ite_eq_left hn, sub_self, norm_zero]
    rw [hyx]
    refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
    refine lp.norm_le_of_forall_le (by linarith) fun n => ?_
    simp only [y]
    split_ifs with h
    · exact h.le
    · rw [norm_zero]; linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, hy, hyn⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk x : Ultrapower X) hε
    rw [Submodule.Quotient.eq, mem_nullSeq] at hy
    have h1 : Tendsto (fun n => ‖x n‖ - ‖(y - x) n‖) (hyperfilter ℕ) (𝓝 (L - 0)) := hL.sub hy
    rw [sub_zero] at h1
    refine (le_of_tendsto h1 (Eventually.of_forall fun n => ?_)).trans hyn.le
    have h2 : ‖y n‖ ≤ ‖y‖ := lp.norm_apply_le_norm (by simp) y n
    have h3 : ‖x n‖ ≤ ‖y n‖ + ‖(y - x) n‖ := by
      have : x n = y n - (y - x) n := by simp
      nth_rw 1 [this]; exact norm_sub_le _ _
    linarith

/-- The ultrapower of `X` is finitely representable in `X`. -/
theorem finitelyRepresentable_ultrapower : FinitelyRepresentable (Ultrapower X) X := by
  intro F hF ε hε
  -- a linear lift of the subspace to bounded sequences
  let e := Module.finBasis ℝ F
  choose l hl using fun i => Submodule.Quotient.mk_surjective (nullSeq X) (e i : Ultrapower X)
  let T : F →ₗ[ℝ] BSeq X := e.constr ℝ l
  have hT : ∀ y, (Submodule.Quotient.mk (T y) : Ultrapower X) = y := by
    have : (nullSeq X).mkQ ∘ₗ T = F.subtype := by
      refine e.ext fun i => ?_
      simp [T, hl]
    intro y
    exact congrArg (fun S => S y) this
  let ev : ℕ → BSeq X →ₗ[ℝ] X := fun n =>
    { toFun := fun x => x n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let B := ‖LinearMap.toContinuousLinearMap T‖
  have hB0 : 0 ≤ B := norm_nonneg (LinearMap.toContinuousLinearMap T)
  have hB : ∀ n y, ‖ev n (T y)‖ ≤ B * ‖y‖ := fun n y =>
    (lp.norm_apply_le_norm (by simp) (T y) n).trans
      ((LinearMap.toContinuousLinearMap T).le_opNorm y)
  -- uniform approximation on the unit sphere
  set δ := min (1 / 2) (ε / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  set ρ := δ / (B + 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : F) 1) hρ0
  have hev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ y ∈ t, |‖ev n (T y)‖ - ‖y‖| < ρ := by
    rw [ht.eventually_all]
    intro y _
    have h1 := tendsto_norm_mk (T y)
    rw [hT] at h1
    have h2 := (Metric.tendsto_nhds.1 h1) ρ hρ0
    simp only [Real.dist_eq] at h2
    exact h2
  obtain ⟨n, hn⟩ := hev.exists
  have hunit : ∀ y : F, ‖y‖ = 1 → |‖ev n (T y)‖ - 1| ≤ δ := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov (by simpa using hy))
    rw [Metric.mem_ball, dist_eq_norm] at hyz
    have h1 := hn z hz
    have h2 : |‖ev n (T y)‖ - ‖ev n (T z)‖| ≤ B * ρ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub, ← map_sub]
      exact (hB n _).trans (by gcongr)
    have h3 : |‖y‖ - ‖z‖| ≤ ρ := (abs_norm_sub_norm_le _ _).trans hyz.le
    rw [hy] at h3
    have h4 : (B + 2) * ρ = δ := by rw [hρ]; field_simp
    rw [abs_le] at h2 h3 ⊢
    rw [abs_lt] at h1
    constructor <;> linarith
  have hall : ∀ y : F, (1 - δ) * ‖y‖ ≤ ‖ev n (T y)‖ ∧ ‖ev n (T y)‖ ≤ (1 + δ) * ‖y‖ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 := hunit (‖y‖⁻¹ • y) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'])
    rw [map_smul, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, abs_le] at h1
    constructor
    · rw [← le_div_iff₀ hy0]; linarith
    · rw [← div_le_iff₀ hy0]; linarith
  have h1δ : 0 < 1 - δ := by linarith
  refine ⟨(1 - δ)⁻¹ • (ev n ∘ₗ T), fun y => ?_⟩
  obtain ⟨h1, h2⟩ := hall y
  rw [LinearMap.smul_apply, LinearMap.comp_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg h1δ.le, inv_mul_eq_div]
  refine ⟨by rw [le_div_iff₀ h1δ]; linarith, ?_⟩
  rw [div_le_iff₀ h1δ]
  refine h2.trans ?_
  have : 1 + δ ≤ (1 + ε) * (1 - δ) := by nlinarith
  calc (1 + δ) * ‖y‖ ≤ (1 + ε) * (1 - δ) * ‖y‖ := by gcongr
    _ = _ := by ring

end ultrapower

section trees

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Classical in
/-- The nodes of a tree with root `x`, continued by constants after `N` steps. -/
noncomputable def node (c b : ℝ) (N : ℕ) (x : X) : List Bool → X
  | [] => x
  | a :: s =>
    if h : HasTree c b (N - s.length - 1 + 1) (node c b N x s) then
      node c b N x s + (bif a then (1 : ℝ) else -1) • h.2.choose
    else node c b N x s

theorem node_avg (c b : ℝ) (N : ℕ) (x : X) (s : List Bool) :
    node c b N x (true :: s) + node c b N x (false :: s) = (2 : ℝ) • node c b N x s := by
  simp only [node, Bool.cond_true, Bool.cond_false]
  split_ifs <;> module

theorem node_tree {c b : ℝ} {N : ℕ} {x : X} (h : HasTree c b N x) (s : List Bool) :
    HasTree c b (N - s.length) (node c b N x s) := by
  induction s with
  | nil => simpa [node] using h
  | cons a s ih =>
    simp only [node, List.length_cons]
    split_ifs with h1
    · cases a
      · simpa [Nat.sub_sub, sub_eq_add_neg] using h1.2.choose_spec.2.2
      · simpa [Nat.sub_sub] using h1.2.choose_spec.2.1
    · by_cases hs : s.length < N
      · refine absurd ih ?_
        rwa [show N - s.length = N - s.length - 1 + 1 by omega]
      · rwa [show N - (s.length + 1) = N - s.length by omega]

theorem node_sep {c b : ℝ} {N : ℕ} {x : X} (h : HasTree c b N x) (s : List Bool)
    (hs : s.length < N) :
    2 * c ≤ ‖node c b N x (true :: s) - node c b N x (false :: s)‖ := by
  have h1 := node_tree h s
  rw [show N - s.length = N - s.length - 1 + 1 by omega] at h1
  have e : node c b N x (true :: s) - node c b N x (false :: s) = (2 : ℝ) • h1.2.choose := by
    simp only [node, Bool.cond_true, Bool.cond_false]
    rw [dite_eq_left h1, dite_eq_left h1]
    module
  rw [e, norm_smul, Real.norm_of_nonneg zero_le_two]
  linarith [h1.2.choose_spec.1]

/-- In a super-reflexive space the depth of separated trees in a ball is bounded. -/
theorem IsSuperReflexive.exists_no_tree [CompleteSpace X] (hX : IsSuperReflexive X) {c b : ℝ}
    (hc : 0 < c) :
    ∃ N, ∀ x : X, ¬ HasTree c b N x := by
  by_contra! h
  choose x hx using h
  have hbd : ∀ s N, ‖node c b N (x N) s‖ ≤ b := fun s N => (node_tree (hx N) s).norm_le
  let y : List Bool → BSeq X := fun s => ⟨fun N => node c b N (x N) s, memℓp_infty ⟨b, by
    rintro _ ⟨N, rfl⟩; exact hbd s N⟩⟩
  refine (hX (Ultrapower X) finitelyRepresentable_ultrapower).no_tree
    (x := fun s => Submodule.Quotient.mk (y s)) (b := b) (c := 2 * c) (by positivity) ?_ ?_ ?_
  · intro s
    exact le_of_tendsto (tendsto_norm_mk (y s)) (Eventually.of_forall fun N => hbd s N)
  · intro s
    rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_smul]
    congr 1
    ext N
    exact node_avg c b N (x N) s
  · intro s
    rw [← Submodule.Quotient.mk_sub]
    refine ge_of_tendsto (tendsto_norm_mk _) ?_
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop s.length)] with N hN
    exact node_sep (hx N) s hN

/-- **Theorem 3 (2), first part.** An infinite-dimensional super-reflexive Banach space, of any
density, satisfies `γ*(X) < 2`. -/
theorem IsSuperReflexive.gammaStar_lt_two [CompleteSpace X] (hX : IsSuperReflexive X)
    (hdim : ¬ FiniteDimensional ℝ X) : gammaStar X < 2 := by
  obtain ⟨N, hN⟩ := hX.exists_no_tree (c := 1 / 5) (b := 2) (by norm_num)
  refine (gammaStar_le_of_no_tree hdim hN).trans_lt ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  have : (0 : ℝ) < 1 / (30 * (N + 1)) := by positivity
  linarith

end trees

end SeparablePackingConstant
