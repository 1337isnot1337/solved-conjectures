import Conjectures.PeriodicDecompositionSemigroups.Mean
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Scalar functions on the half-line

This file contains Lemma 2 (`lemma_2`) and Lemma 3 (`lemma_3`) of the written proof, for real or
complex functions on the half-line `ℝ≥0`.
-/

open Filter Topology Set
open scoped NNReal

namespace PeriodicDecompositionSemigroups

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Bounded uniformly continuous functions on the half-line. -/
def IsBUC (g : ℝ≥0 → 𝕜) : Prop :=
  UniformContinuous g ∧ ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C

/-- Translation by `s` on functions on the half-line. -/
def shift (𝕜 : Type*) [RCLike 𝕜] (s : ℝ≥0) : Module.End 𝕜 (ℝ≥0 → 𝕜) where
  toFun g t := g (t + s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The difference operator `Δ_s g (t) = g (t + s) - g t`. -/
def diff (𝕜 : Type*) [RCLike 𝕜] (s : ℝ≥0) : Module.End 𝕜 (ℝ≥0 → 𝕜) :=
  shift 𝕜 s - 1

@[simp] lemma shift_apply (s : ℝ≥0) (g : ℝ≥0 → 𝕜) (t : ℝ≥0) : shift 𝕜 s g t = g (t + s) := rfl

@[simp] lemma diff_apply (s : ℝ≥0) (g : ℝ≥0 → 𝕜) (t : ℝ≥0) :
    diff 𝕜 s g t = g (t + s) - g t := rfl

/-- The supremum norm of a function on the half-line. -/
noncomputable def supNorm (g : ℝ≥0 → 𝕜) : ℝ := ⨆ t, ‖g t‖

/-- `ω(g, s)`, the supremum norm of `Δ_s g`. -/
noncomputable def omega (g : ℝ≥0 → 𝕜) (s : ℝ≥0) : ℝ := ⨆ t, ‖diff 𝕜 s g t‖

lemma totallyBounded_range_of_norm_le {a : ℕ → 𝕜} {C : ℝ} (h : ∀ k, ‖a k‖ ≤ C) :
    TotallyBounded (range a) := by
  refine (isCompact_closedBall (0 : 𝕜) C).totallyBounded.subset ?_
  rintro _ ⟨k, rfl⟩
  simpa using h k

lemma norm_uMean_sub_le {a b : ℕ → 𝕜} {C D ε : ℝ} (ha : ∀ k, ‖a k‖ ≤ C) (hb : ∀ k, ‖b k‖ ≤ D)
    (h : ∀ k, ‖a k - b k‖ ≤ ε) : ‖uMean a - uMean b‖ ≤ ε := by
  rw [← uMean_sub (totallyBounded_range_of_norm_le ha) (totallyBounded_range_of_norm_le hb)]
  exact norm_uMean_le (totallyBounded_range_of_norm_le h) h

/-! ### Lemma 2 -/

/-- The bounded uniformly continuous functions as a subspace of all functions. -/
def bucSubmodule (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (ℝ≥0 → 𝕜) where
  carrier := {g | IsBUC g}
  zero_mem' := ⟨uniformContinuous_const, 0, fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    exact ⟨hf.add hg, C + D, fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hD t))⟩
  smul_mem' := by
    rintro c g ⟨hg, C, hC⟩
    refine ⟨hg.const_smul c, ‖c‖ * C, fun t => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg c)

/-- The generalized mean of `g` along the arithmetic progression `t, t + s, t + 2 s, ...`. -/
noncomputable def meanAlong (s : ℝ≥0) (g : ℝ≥0 → 𝕜) (t : ℝ≥0) : 𝕜 :=
  uMean fun k : ℕ => g (t + k * s)

/-- **Lemma 2.** A bounded uniformly continuous function on the half-line that is annihilated by
the product of the difference operators with steps `t_1, ..., t_n` is a sum of bounded uniformly
continuous functions with the periods `t_1, ..., t_n`. -/
theorem lemma_2 {n : ℕ} (t : Fin n → ℝ≥0) {g : ℝ≥0 → 𝕜} (hg : IsBUC g)
    (h : (List.ofFn fun j => diff 𝕜 (t j)).prod g = 0) :
    ∃ G : Fin n → ℝ≥0 → 𝕜, (∀ j, IsBUC (G j) ∧ diff 𝕜 (t j) (G j) = 0) ∧ g = ∑ j, G j := by
  have hA : ∀ j, ∀ v ∈ bucSubmodule 𝕜, shift 𝕜 (t j) v ∈ bucSubmodule 𝕜 := by
    rintro j v ⟨hv, C, hC⟩
    have h1 : UniformContinuous fun s : ℝ≥0 => s + t j :=
      Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε, hε, fun a b hab => by
        simpa [NNReal.dist_eq] using hab⟩
    have h2 : UniformContinuous (shift 𝕜 (t j) v) := hv.comp h1
    exact ⟨h2, C, fun s => hC _⟩
  have hP : ∀ j, ∀ v ∈ bucSubmodule 𝕜, meanAlong (t j) v ∈ bucSubmodule 𝕜 := by
    rintro j v ⟨hv, C, hC⟩
    refine ⟨?_, C, fun s => norm_uMean_le (totallyBounded_range_of_norm_le fun k => hC _)
      fun k => hC _⟩
    rw [Metric.uniformContinuous_iff] at hv ⊢
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hv (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun a b hab => ?_⟩
    rw [dist_eq_norm]
    refine (norm_uMean_sub_le (ε := ε / 2) (fun k => hC _) (fun k => hC _) fun k => ?_).trans_lt
      (half_lt_self hε)
    rw [← dist_eq_norm]
    exact (hd (by simpa [NNReal.dist_eq] using hab)).le
  have hcomm : ∀ i j, ∀ v ∈ bucSubmodule 𝕜, meanAlong (t i) (shift 𝕜 (t j) v - v)
      = shift 𝕜 (t j) (meanAlong (t i) v) - meanAlong (t i) v := by
    rintro i j v ⟨-, C, hC⟩
    funext s
    change uMean (fun k : ℕ => v (s + k * t i + t j) - v (s + k * t i)) = _
    rw [uMean_sub (totallyBounded_range_of_norm_le fun k => hC _)
      (totallyBounded_range_of_norm_le fun k => hC _)]
    simp only [meanAlong, Pi.sub_apply, shift_apply, add_right_comm]
  have hfix : ∀ j, ∀ v ∈ bucSubmodule 𝕜, shift 𝕜 (t j) v = v → meanAlong (t j) v = v := by
    rintro j v - hfix
    have h1 : ∀ s, v (s + t j) = v s := fun s => congrFun hfix s
    have h2 : ∀ (k : ℕ) s, v (s + k * t j) = v s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro s
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h1, ih]
    funext s
    simp only [meanAlong, h2, uMean_const]
  have hker : ∀ j, ∀ v ∈ bucSubmodule 𝕜,
      shift 𝕜 (t j) (meanAlong (t j) v) = meanAlong (t j) v := by
    rintro j v ⟨-, C, hC⟩
    funext s
    have := uMean_succ (a := fun k : ℕ => v (s + k * t j))
      (totallyBounded_range_of_norm_le fun k => hC _)
    simp only [meanAlong, shift_apply]
    rw [← this]
    congr 1
    funext k
    congr 1
    push_cast
    ring
  rw [List.ofFn_eq_map] at h
  obtain ⟨f, hf, hfg⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (mem_iSup_of_prod_eq_zero (bucSubmodule 𝕜) (fun j => shift 𝕜 (t j))
      (fun j => meanAlong (t j)) hA hP hcomm hfix hker (List.finRange n) g hg h)
  refine ⟨f, fun j => ⟨(hf j).2, (hf j).1⟩, ?_⟩
  rw [← hfg, Finsupp.sum_fintype _ _ fun _ => rfl]

/-! ### Extension of periodic functions to the line -/

lemma exists_periodic_extension {g : ℝ≥0 → 𝕜} (hg : UniformContinuous g) {p : ℝ≥0} (hp : 0 < p)
    (hper : ∀ t, g (t + p) = g t) :
    ∃ G : ℝ → 𝕜, UniformContinuous G ∧ Function.Periodic G p ∧ ∀ t : ℝ≥0, G t = g t := by
  have hp' : (0 : ℝ) < p := hp
  have h1 : ∀ (k : ℕ) t, g (t + k * p) = g t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro s
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
  have h2 : ∀ (x : ℝ) (a b : ℕ), a ≤ b → 0 ≤ x + a * p →
      g (x + b * p).toNNReal = g (x + a * p).toNNReal := by
    intro x a b hab ha
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [← h1 m (x + a * p).toNNReal]
    congr 1
    ext
    have hm : (0 : ℝ) ≤ m * p := by positivity
    rw [NNReal.coe_add, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ (by push_cast; linarith)]
    push_cast
    ring
  let G : ℝ → 𝕜 := fun x => g (x + (⌈|x| / p⌉₊ : ℕ) * p).toNNReal
  have h3 : ∀ x : ℝ, 0 ≤ x + (⌈|x| / p⌉₊ : ℕ) * p := by
    intro x
    have := (div_le_iff₀ hp').1 (Nat.le_ceil (|x| / p))
    linarith [neg_abs_le x]
  have h4 : ∀ (x : ℝ) (k : ℕ), 0 ≤ x + k * p → G x = g (x + k * p).toNNReal := by
    intro x k hk
    rcases le_total k ⌈|x| / p⌉₊ with h | h
    · exact h2 x _ _ h hk
    · exact (h2 x _ _ h (h3 x)).symm
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [Metric.uniformContinuous_iff] at hg ⊢
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hg ε hε
    refine ⟨δ, hδ, fun x y hxy => ?_⟩
    have hx : 0 ≤ x + (max ⌈|x| / p⌉₊ ⌈|y| / p⌉₊ : ℕ) * p :=
      (h3 x).trans (by gcongr; exact le_max_left _ _)
    have hy : 0 ≤ y + (max ⌈|x| / p⌉₊ ⌈|y| / p⌉₊ : ℕ) * p :=
      (h3 y).trans (by gcongr; exact le_max_right _ _)
    rw [h4 x _ hx, h4 y _ hy]
    apply hd
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy]
    simpa [Real.dist_eq] using hxy
  · intro x
    have h5 : 0 ≤ x + ((⌈|x| / p⌉₊ + 1 : ℕ) : ℝ) * p := by
      push_cast
      linarith [h3 x]
    rw [h4 x _ h5, h4 (x + p) ⌈|x| / p⌉₊ (by linarith [h3 x])]
    congr 2
    push_cast
    ring
  · intro t
    rw [h4 t 0 (by simp)]
    simp

/-! ### Means of periodic functions along an incommensurable progression -/

/-- A continuous function with two incommensurable periods is constant. -/
lemma eq_of_two_periods {X : Type*} [TopologicalSpace X] [T2Space X] {h : ℝ → X}
    (hc : Continuous h) {p q : ℝ} (hp : Function.Periodic h p) (hq : Function.Periodic h q)
    (hpq : Irrational (p / q)) (x : ℝ) : h x = h 0 := by
  let S : AddSubgroup ℝ :=
    { carrier := {c | Function.Periodic h c}
      zero_mem' := by intro x; simp
      add_mem' := fun ha hb => ha.add_period hb
      neg_mem' := fun ha => ha.neg }
  have h1 : IsClosed (S : Set ℝ) := by
    have : (S : Set ℝ) = ⋂ x, {c | h (x + c) = h x} := by
      ext c
      simp [S, Function.Periodic]
    rw [this]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  have h2 : AddSubgroup.closure {p, q} ≤ S := by
    rw [AddSubgroup.closure_le]
    rintro _ (rfl | rfl)
    exacts [hp, hq]
  have h3 : Dense (S : Set ℝ) := (dense_addSubgroupClosure_pair_iff.2 hpq).mono h2
  have h4 : x ∈ (S : Set ℝ) := by
    rw [← h1.closure_eq]
    exact h3 x
  simpa using h4 0

/-- The form of Weyl's theorem used here: the generalized means of a continuous `q`-periodic
function with mean value zero along a progression with incommensurable step vanish. -/
lemma uMean_eq_zero_of_irrational {G : ℝ → 𝕜} (hG : UniformContinuous G) {p q : ℝ} (hq : 0 < q)
    (hper : Function.Periodic G q) (hpq : Irrational (p / q)) (h0 : ∫ x in (0 : ℝ)..q, G x = 0)
    (x : ℝ) : uMean (fun k : ℕ => G (x + k * p)) = 0 := by
  obtain ⟨C, hC⟩ := (hper.isBounded_of_continuous hq.ne' hG.continuous).exists_norm_le
  have hC' : ∀ x, ‖G x‖ ≤ C := fun x => hC _ ⟨x, rfl⟩
  have htb : ∀ x, TotallyBounded (range fun k : ℕ => G (x + k * p)) := fun x =>
    totallyBounded_range_of_norm_le fun k => hC' _
  set h : ℝ → 𝕜 := fun x => uMean (fun k : ℕ => G (x + k * p)) with hh
  have huc : UniformContinuous h := by
    rw [Metric.uniformContinuous_iff] at hG ⊢
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hG (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun a b hab => ?_⟩
    rw [dist_eq_norm]
    refine (norm_uMean_sub_le (ε := ε / 2) (fun k => hC' _) (fun k => hC' _) fun k => ?_).trans_lt
      (half_lt_self hε)
    rw [← dist_eq_norm]
    exact (hd (by simpa using hab)).le
  have hhp : Function.Periodic h p := by
    intro x
    simp only [hh]
    rw [← uMean_succ (htb x)]
    congr 1
    funext k
    push_cast
    congr 1
    ring
  have hhq : Function.Periodic h q := by
    intro x
    simp only [hh]
    congr 1
    funext k
    rw [add_right_comm, hper]
  have hconst : ∀ x, h x = h 0 := eq_of_two_periods huc.continuous hhp hhq hpq
  change h x = 0
  rw [hconst x]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  -- the averages are uniformly close to the constant for some index
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hG (ε / 2) (half_pos hε)
  obtain ⟨s, -, hsf, hs⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := (0 : ℝ)) (b := q)).totallyBounded δ hδ
  have hev : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ y ∈ s,
      ‖avg (fun k : ℕ => G (y + k * p)) N - h 0‖ < ε / 2 := by
    rw [Filter.eventually_all_finite hsf]
    intro y _
    have := (tendsto_uMean (htb y)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [this] with N hN
    rw [← hconst y]
    simpa [dist_eq_norm] using hN
  obtain ⟨N, hN⟩ := hev.exists
  have hclose : ∀ y ∈ Icc (0 : ℝ) q, ‖avg (fun k : ℕ => G (y + k * p)) N - h 0‖ ≤ ε := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ : ∃ z ∈ s, dist y z < δ := by simpa using hs hy
    have h1 : ‖avg (fun k : ℕ => G (y + k * p)) N - avg (fun k : ℕ => G (z + k * p)) N‖
        ≤ ε / 2 := by
      rw [← avg_sub]
      refine norm_avg_le (fun k => ?_) N
      rw [← dist_eq_norm]
      exact (hd (by simpa using hyz)).le
    calc _ = ‖(avg (fun k : ℕ => G (y + k * p)) N - avg (fun k : ℕ => G (z + k * p)) N)
            + (avg (fun k : ℕ => G (z + k * p)) N - h 0)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add h1 (hN z hz).le)
      _ = ε := add_halves ε
  have hcont : ∀ k : ℕ, Continuous fun y : ℝ => G (y + k * p) := fun k =>
    hG.continuous.comp (by fun_prop)
  have hint : ∫ y in (0 : ℝ)..q, avg (fun k : ℕ => G (y + k * p)) N = 0 := by
    simp only [avg]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_finsetSum
      fun k _ => (hcont k).intervalIntegrable _ _]
    rw [Finset.sum_eq_zero, smul_zero]
    intro k _
    rw [intervalIntegral.integral_comp_add_right (fun y => G y), zero_add, add_comm q,
      hper.intervalIntegral_add_eq _ 0, zero_add, h0]
  have hcavg : Continuous fun y : ℝ => avg (fun k : ℕ => G (y + k * p)) N := by
    simp only [avg]
    exact (continuous_finsetSum _ fun k _ => hcont k).const_smul _
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := q)
    (f := fun y => avg (fun k : ℕ => G (y + k * p)) N - h 0) (C := ε) fun y hy =>
      hclose y (by rw [uIoc_of_le hq.le] at hy; exact ⟨hy.1.le, hy.2⟩)
  rw [intervalIntegral.integral_sub (hcavg.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), hint, zero_sub, norm_neg,
    intervalIntegral.integral_const, norm_smul, sub_zero, Real.norm_of_nonneg hq.le,
    abs_of_pos hq, mul_comm] at hle
  exact le_of_mul_le_mul_right hle hq

end PeriodicDecompositionSemigroups
