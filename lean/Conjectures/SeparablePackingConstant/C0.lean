import Conjectures.SeparablePackingConstant.Reflexive
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.Lattice

/-!
# Copies of `c₀`

This module defines copies of `c₀` and proves the case of the Bessaga–Pełczyński theorem that the
written proof needs: a Banach space with a sequence that is bounded away from `0` and has bounded
finite subset sums contains an isomorphic copy of `c₀`. James' distortion theorem is in the module
`James`.
-/

namespace SeparablePackingConstant

open Set Filter Topology
open scoped ZeroAtInfty

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `X` contains an isomorphic copy of `c₀`: there is a bounded linear map from `c₀` to `X` that is
bounded below. -/
def ContainsC0 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (T : C₀(ℕ, ℝ) →L[ℝ] X) (c : ℝ), 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖T a‖

/-- `u` is equivalent to the unit vector basis of `c₀`, with constants `c` and `C`. -/
def IsC0Seq (c C : ℝ) (u : ℕ → X) : Prop :=
  ∀ (F : Finset ℕ) (a : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ i ∈ F, |a i| ≤ M) →
    ‖∑ i ∈ F, a i • u i‖ ≤ C * M ∧ ∀ k ∈ F, c * |a k| ≤ ‖∑ i ∈ F, a i • u i‖

section equivalence

theorem abs_apply_le_norm (a : C₀(ℕ, ℝ)) (i : ℕ) : |a i| ≤ ‖a‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact a.toBCF.norm_coe_le_norm i

theorem c0_norm_le {a : C₀(ℕ, ℝ)} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |a i| ≤ M) : ‖a‖ ≤ M := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hM).2 h

theorem c0_tendsto (a : C₀(ℕ, ℝ)) : Tendsto a cofinite (𝓝 0) := by
  have := a.zero_at_infty'
  rwa [cocompact_eq_cofinite] at this

/-- A finitely supported sequence as an element of `c₀`. -/
noncomputable def finC0 (F : Finset ℕ) (a : ℕ → ℝ) : C₀(ℕ, ℝ) where
  toFun := fun i => if i ∈ F then a i else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [F.finite_toSet.compl_mem_cofinite] with i hi
    exact (ite_eq_right (fun h => hi h)).symm

theorem finC0_apply (F : Finset ℕ) (a : ℕ → ℝ) (i : ℕ) :
    finC0 F a i = if i ∈ F then a i else 0 := rfl

theorem ContainsC0.exists_seq (h : ContainsC0 X) : ∃ c C, 0 < c ∧ ∃ u : ℕ → X, IsC0Seq c C u := by
  obtain ⟨T, c, hc, hT⟩ := h
  refine ⟨c, ‖T‖, hc, fun i => T (finC0 {i} 1), fun F a M hM ha => ?_⟩
  have e : ∑ i ∈ F, a i • T (finC0 {i} 1) = T (finC0 F a) := by
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    ext j
    have : (∑ i ∈ F, a i • finC0 {i} 1 : C₀(ℕ, ℝ)) j =
        ∑ i ∈ F, (a i • finC0 {i} 1 : C₀(ℕ, ℝ)) j := by
      induction F using Finset.cons_induction with
      | empty => simp
      | cons i F hi ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ZeroAtInftyContinuousMap.add_apply]
        rw [ih fun k hk => ha k (Finset.mem_cons_of_mem hk)]
    rw [this]
    simp [finC0_apply]
  simp only [e]
  refine ⟨(T.le_opNorm _).trans ?_, fun k hk => ?_⟩
  · gcongr
    refine c0_norm_le hM fun i => ?_
    rw [finC0_apply]
    split_ifs with hi
    · exact ha i hi
    · simpa using hM
  · refine le_trans ?_ (hT _)
    gcongr
    have := abs_apply_le_norm (finC0 F a) k
    rwa [finC0_apply, ite_eq_left hk] at this

theorem IsC0Seq.containsC0 [CompleteSpace X] {c C : ℝ} (hc : 0 < c) {u : ℕ → X}
    (h : IsC0Seq c C u) : ContainsC0 X := by
  have hsum : ∀ a : C₀(ℕ, ℝ), Summable fun i => a i • u i := by
    intro a
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hC : 0 < |C| + 1 := by positivity
    have h1 : ∀ᶠ i in cofinite, |a i| < ε / (|C| + 1) := by
      have := (Metric.tendsto_nhds.1 (c0_tendsto a)) (ε / (|C| + 1)) (by positivity)
      simpa [Real.dist_eq] using this
    refine ⟨h1.toFinset, fun t ht => ?_⟩
    have h2 := (h t a (ε / (|C| + 1)) (by positivity) fun i hi => by
      by_contra! hlt
      exact Finset.disjoint_left.1 ht hi (h1.mem_toFinset.2 (by simpa using hlt.le))).1
    refine h2.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hC]
    nlinarith [le_abs_self C]
  let T : C₀(ℕ, ℝ) →ₗ[ℝ] X :=
    { toFun := fun a => ∑' i, a i • u i
      map_add' := fun a b => by
        rw [← (hsum a).tsum_add (hsum b)]
        exact tsum_congr fun i => add_smul _ _ _
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← (hsum a).tsum_const_smul r]
        exact tsum_congr fun i => by rw [← smul_assoc]; rfl }
  have hT : ∀ a, ‖T a‖ ≤ C * ‖a‖ := fun a =>
    le_of_tendsto (hsum a).hasSum.norm (Eventually.of_forall fun F =>
      (h F a ‖a‖ (norm_nonneg _) fun i _ => abs_apply_le_norm a i).1)
  refine ⟨T.mkContinuous C hT, c, hc, fun a => ?_⟩
  change c * ‖a‖ ≤ ‖T a‖
  rw [← le_div_iff₀' hc]
  refine c0_norm_le (by positivity) fun k => ?_
  rw [le_div_iff₀' hc]
  refine ge_of_tendsto (hsum a).hasSum.norm ?_
  filter_upwards [eventually_ge_atTop {k}] with F hF
  exact (h F a ‖a‖ (norm_nonneg _) fun i _ => abs_apply_le_norm a i).2 k
    (hF (Finset.mem_singleton_self k))

end equivalence

/-- Bounded sequences of functionals have weak* limits along ultrafilters. -/
theorem exists_dual_limit (F : Ultrafilter ℕ) {f : ℕ → StrongDual ℝ X} {B : ℝ}
    (hB : ∀ i, ‖f i‖ ≤ B) :
    ∃ g : StrongDual ℝ X, ‖g‖ ≤ B ∧ ∀ x, Tendsto (fun i => f i x) F (𝓝 (g x)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  choose L hLb hL using fun x : X => exists_ultralimit (F := F) (a := fun i => f i x)
    (b := B * ‖x‖) fun i => ((f i).le_opNorm x).trans (by gcongr; exact hB i)
  let g : X →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun x y => tendsto_nhds_unique (hL (x + y))
        (((hL x).add (hL y)).congr fun i => ((f i).map_add x y).symm)
      map_smul' := fun c x => tendsto_nhds_unique (hL (c • x))
        (((hL x).const_mul c).congr fun i => ((f i).map_smul c x).symm) }
  exact ⟨g.mkContinuous B hLb, g.mkContinuous_norm_le hB0 hLb, hL⟩

section bessaga

variable {w : ℕ → X} {C : ℝ}

/-- Bounded subset sums give weak unconditional summability. -/
theorem sum_abs_le (hC : ∀ I : Finset ℕ, ‖∑ i ∈ I, w i‖ ≤ C) (f : StrongDual ℝ X)
    (I : Finset ℕ) : ∑ i ∈ I, |f (w i)| ≤ 2 * C * ‖f‖ := by
  have h : ∀ J : Finset ℕ, |∑ i ∈ J, f (w i)| ≤ C * ‖f‖ := fun J => by
    rw [← map_sum, mul_comm]
    exact (f.le_opNorm _).trans (by gcongr; exact hC J)
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => 0 ≤ f (w i))]
  have h1 : ∑ i ∈ I with 0 ≤ f (w i), |f (w i)| = ∑ i ∈ I with 0 ≤ f (w i), f (w i) :=
    Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ I with ¬ 0 ≤ f (w i), |f (w i)| = -∑ i ∈ I with ¬ 0 ≤ f (w i), f (w i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_neg (not_le.1 (Finset.mem_filter.1 hi).2)
  rw [h1, h2]
  have h3 := (abs_le.1 (h (I.filter fun i => 0 ≤ f (w i)))).2
  have h4 := (abs_le.1 (h (I.filter fun i => ¬ 0 ≤ f (w i)))).1
  linarith

theorem sum_half_pow_le (S : Finset ℕ) : ∑ j ∈ S, ((1 : ℝ) / 2) ^ (j + 1) ≤ 1 := by
  have h : ∑' j : ℕ, ((1 : ℝ) / 2) ^ (j + 1) = 1 := by
    simp_rw [pow_succ]; rw [tsum_mul_right, tsum_geometric_two]; norm_num
  refine (Summable.sum_le_tsum S (fun _ _ => by positivity) ?_).trans h.le
  simp_rw [pow_succ]; exact summable_geometric_two.mul_right _

/-- **Bessaga–Pełczyński, the case used here.** A sequence that is bounded away from `0` and has
bounded finite subset sums has a subsequence equivalent to the unit vector basis of `c₀`. -/
theorem exists_c0_subseq {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, ρ ≤ ‖w i‖)
    (hC : ∀ I : Finset ℕ, ‖∑ i ∈ I, w i‖ ≤ C) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ IsC0Seq (ρ / 4) (2 * C) (w ∘ n) := by
  classical
  choose f hf hfw using fun i => exists_dual_vector'' ℝ (w i)
  simp only [RCLike.ofReal_real_eq_id, id] at hfw
  obtain ⟨f₀, hf₀, hlim⟩ := exists_dual_limit (hyperfilter ℕ) hf
  set g : ℕ → StrongDual ℝ X := fun i => f i - f₀ with hg
  have hg2 : ∀ i, ‖g i‖ ≤ 2 := fun i => (norm_sub_le _ _).trans (by linarith [hf i])
  have hsum : ∀ h : StrongDual ℝ X, Summable fun i => |h (w i)| := fun h =>
    summable_of_sum_le (fun _ => abs_nonneg _) (sum_abs_le hC h)
  have hsmall : ∀ᶠ i in atTop, |f₀ (w i)| < ρ / 4 := by
    have h1 := (hsum f₀).tendsto_atTop_zero
    exact h1.eventually (gt_mem_nhds (by positivity))
  have htail : ∀ x, ∀ᶠ y in atTop, ∀ F : Finset ℕ, (∀ i ∈ F, y ≤ i) →
      ∑ i ∈ F, |g x (w i)| ≤ ρ / 16 := by
    intro x
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (hsum (g x)) (ρ / 16) (by positivity)
    filter_upwards [eventually_gt_atTop (s.sup id)] with y hy F hF
    have h1 := hs F (Finset.disjoint_left.2 fun i hi hi' => by
      have h2 : i ≤ s.sup id := Finset.le_sup (f := id) hi'
      have := hF i hi
      omega)
    exact (le_abs_self _).trans h1.le
  obtain ⟨n, hnP, hnr⟩ := exists_seq_of_forall_finset_exists (α := ℕ)
    (fun i => |f₀ (w i)| < ρ / 4)
    (fun x y => x < y ∧ |g y (w x)| ≤ ρ / 16 * (1 / 2) ^ (x + 1) ∧
      ∀ F : Finset ℕ, (∀ i ∈ F, y ≤ i) → ∑ i ∈ F, |g x (w i)| ≤ ρ / 16) (by
    intro s _
    have h1 : ∀ᶠ y in (hyperfilter ℕ : Filter ℕ), ∀ x ∈ s,
        x < y ∧ |g y (w x)| ≤ ρ / 16 * (1 / 2) ^ (x + 1) ∧
        ∀ F : Finset ℕ, (∀ i ∈ F, y ≤ i) → ∑ i ∈ F, |g x (w i)| ≤ ρ / 16 := by
      refine (Filter.eventually_all_finset s).2 fun x _ => ?_
      have h2 := (Metric.tendsto_nhds.1 (hlim (w x))) (ρ / 16 * (1 / 2) ^ (x + 1)) (by positivity)
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop x), h2,
        Nat.hyperfilter_le_atTop (htail x)] with y hy1 hy2 hy3
      exact ⟨hy1, by rw [Real.dist_eq] at hy2; exact hy2.le, hy3⟩
    obtain ⟨y, hy1, hy2⟩ := ((hsmall.filter_mono Nat.hyperfilter_le_atTop).and h1).exists
    exact ⟨y, hy1, hy2⟩)
  have hmono : StrictMono n := fun i j hij => (hnr i j hij).1
  refine ⟨n, hmono, fun F a M hM ha => ⟨?_, ?_⟩⟩
  · obtain ⟨h, hh, hhx⟩ := exists_dual_vector'' ℝ (∑ i ∈ F, a i • (w ∘ n) i)
    simp only [RCLike.ofReal_real_eq_id, id] at hhx
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ∅)
    rw [← hhx, map_sum]
    calc ∑ i ∈ F, h (a i • (w ∘ n) i) ≤ ∑ i ∈ F, M * |h (w (n i))| := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [map_smul, smul_eq_mul]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (ha i hi) (abs_nonneg _)
      _ = M * ∑ i ∈ F.image n, |h (w i)| := by
          rw [← Finset.mul_sum, Finset.sum_image fun i _ j _ hij => hmono.injective hij]
      _ ≤ M * (2 * C * 1) := by
          gcongr
          exact (sum_abs_le hC h _).trans (by gcongr)
      _ = 2 * C * M := by ring
  · intro k₀ hk₀
    -- it suffices to treat a coefficient of largest absolute value
    obtain ⟨k, hk, hmax⟩ := F.exists_max_image (fun i => |a i|) ⟨k₀, hk₀⟩
    refine le_trans (mul_le_mul_of_nonneg_left (hmax k₀ hk₀) (by positivity)) ?_
    have hdiag : ρ * (3 / 4) ≤ g (n k) (w (n k)) := by
      have h1 := (abs_lt.1 (hnP k)).2
      have h2 : g (n k) (w (n k)) = ‖w (n k)‖ - f₀ (w (n k)) := by
        simp only [hg]; rw [sub_apply, hfw]
      rw [h2]; linarith [hw (n k)]
    have hoff : ∑ j ∈ F.erase k, |g (n k) (w (n j))| ≤ ρ / 8 := by
      rw [← Finset.sum_filter_add_sum_filter_not (F.erase k) (fun j => j < k)]
      have h1 : ∑ j ∈ F.erase k with j < k, |g (n k) (w (n j))| ≤ ρ / 16 := by
        calc _ ≤ ∑ j ∈ F.erase k with j < k, ρ / 16 * (1 / 2) ^ (j + 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              refine (hnr j k (Finset.mem_filter.1 hj).2).2.1.trans ?_
              have : ((1 : ℝ) / 2) ^ (n j + 1) ≤ (1 / 2) ^ (j + 1) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
                  have := hmono.le_apply (x := j); omega)
              gcongr
          _ ≤ ρ / 16 * 1 := by
              rw [← Finset.mul_sum]; gcongr; exact sum_half_pow_le _
          _ = ρ / 16 := mul_one _
      have h2 : ∑ j ∈ F.erase k with ¬ j < k, |g (n k) (w (n j))| ≤ ρ / 16 := by
        rw [← Finset.sum_image (f := fun i => |g (n k) (w i)|) (g := n)
          fun i _ j _ hij => hmono.injective hij]
        refine (hnr k (k + 1) (Nat.lt_succ_self k)).2.2 _ fun i hi => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
        have := (Finset.mem_erase.1 hj1).1
        exact hmono.monotone (by omega)
      linarith
    have h1 : |g (n k) (∑ i ∈ F, a i • (w ∘ n) i)| ≤ 2 * ‖∑ i ∈ F, a i • (w ∘ n) i‖ :=
      ((g (n k)).le_opNorm _).trans (by gcongr; exact hg2 _)
    have h2 : g (n k) (∑ i ∈ F, a i • (w ∘ n) i) =
        a k * g (n k) (w (n k)) + ∑ j ∈ F.erase k, a j * g (n k) (w (n j)) := by
      rw [map_sum, ← Finset.add_sum_erase F _ hk]
      simp
    have h3 : |∑ j ∈ F.erase k, a j * g (n k) (w (n j))| ≤ |a k| * (ρ / 8) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ j ∈ F.erase k, |a k| * |g (n k) (w (n j))| := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hmax j (Finset.mem_of_mem_erase hj)) (abs_nonneg _)
        _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
    have h4 : |a k| * (ρ * (3 / 4)) ≤ |a k * g (n k) (w (n k))| := by
      rw [abs_mul]; gcongr; exact hdiag.trans (le_abs_self _)
    have h5 := abs_sub_abs_le_abs_sub (a k * g (n k) (w (n k)))
      (-∑ j ∈ F.erase k, a j * g (n k) (w (n j)))
    rw [abs_neg, sub_neg_eq_add, ← h2] at h5
    have h6 : 0 ≤ |a k| * ρ := by positivity
    linarith

theorem containsC0_of_bounded_sums [CompleteSpace X] {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, ρ ≤ ‖w i‖)
    (hC : ∀ I : Finset ℕ, ‖∑ i ∈ I, w i‖ ≤ C) : ContainsC0 X := by
  obtain ⟨n, -, h⟩ := exists_c0_subseq hρ hw hC
  exact h.containsC0 (by positivity)

end bessaga

end SeparablePackingConstant
