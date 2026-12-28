import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Generalized means and an abstract decomposition

`uMean a` is the limit of the averages `(a 0 + ... + a N) / (N + 1)` along a fixed non-principal
ultrafilter on the natural numbers. The limit exists if the sequence `a` has totally bounded range
in a Banach space. It takes the role of the Banach limit in Lemma 2 of the written proof and of
the mean ergodic projections in Step 2 of the proof of Theorem 1.
-/

open Filter Topology Set

namespace PeriodicDecompositionSemigroups

section Mean

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The average of the first `N + 1` terms of a sequence. -/
noncomputable def avg (a : ℕ → F) (N : ℕ) : F :=
  ((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), a k

/-- The limit of the averages of `a` along a fixed non-principal ultrafilter. -/
noncomputable def uMean (a : ℕ → F) : F :=
  limUnder (hyperfilter ℕ : Filter ℕ) (avg a)

lemma avg_mem_convexHull {a : ℕ → F} {s : Set F} (h : ∀ k, a k ∈ s) (N : ℕ) :
    avg a N ∈ convexHull ℝ s := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  unfold avg
  rw [Finset.smul_sum]
  refine (convex_convexHull ℝ s).sum_mem (fun _ _ => by positivity) ?_
    fun k _ => subset_convexHull ℝ s (h k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ hN.ne'

lemma avg_const (c : F) (N : ℕ) : avg (fun _ => c) N = c := by
  have h := avg_mem_convexHull (a := fun _ => c) (s := {c}) (fun _ => rfl) N
  simpa using h

lemma avg_sub (a b : ℕ → F) (N : ℕ) : avg (fun k => a k - b k) N = avg a N - avg b N := by
  simp [avg, Finset.sum_sub_distrib, smul_sub]

lemma norm_avg_le {a : ℕ → F} {C : ℝ} (h : ∀ k, ‖a k‖ ≤ C) (N : ℕ) : ‖avg a N‖ ≤ C := by
  have h1 := avg_mem_convexHull (a := a) (s := Metric.closedBall 0 C)
    (fun k => by simpa using h k) N
  rw [(convex_closedBall (0 : F) C).convexHull_eq] at h1
  simpa using h1

lemma uMean_eq_of_tendsto {a : ℕ → F} {l : F}
    (h : Tendsto (avg a) (hyperfilter ℕ : Filter ℕ) (𝓝 l)) : uMean a = l :=
  h.limUnder_eq

lemma uMean_const (c : F) : uMean (fun _ : ℕ => c) = c := by
  refine uMean_eq_of_tendsto ?_
  rw [show avg (fun _ : ℕ => c) = fun _ => c from funext (avg_const c)]
  exact tendsto_const_nhds

lemma isCompact_closure_convexHull [CompleteSpace F] {s : Set F} (h : TotallyBounded s) :
    IsCompact (closure (convexHull ℝ s)) :=
  h.convexHull.closure.isCompact_of_isClosed isClosed_closure

lemma tendsto_uMean [CompleteSpace F] {a : ℕ → F} (h : TotallyBounded (range a)) :
    Tendsto (avg a) (hyperfilter ℕ : Filter ℕ) (𝓝 (uMean a)) := by
  obtain ⟨l, -, hl⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_closure_convexHull h)
    ((hyperfilter ℕ).map (avg a)) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact Filter.univ_mem' fun N => subset_closure (avg_mem_convexHull (fun k => mem_range_self k) N))
  have hl' : Tendsto (avg a) (hyperfilter ℕ : Filter ℕ) (𝓝 l) := hl
  rwa [uMean_eq_of_tendsto hl']

lemma uMean_mem [CompleteSpace F] {a : ℕ → F} {s : Set F} (h : TotallyBounded s)
    (hs : ∀ k, a k ∈ s) : uMean a ∈ closure (convexHull ℝ s) :=
  mem_closure_of_tendsto (tendsto_uMean (h.subset (range_subset_iff.2 hs)))
    (Eventually.of_forall (avg_mem_convexHull hs))

lemma norm_uMean_le [CompleteSpace F] {a : ℕ → F} (h : TotallyBounded (range a)) {C : ℝ}
    (hC : ∀ k, ‖a k‖ ≤ C) : ‖uMean a‖ ≤ C :=
  le_of_tendsto (tendsto_uMean h).norm (Eventually.of_forall (norm_avg_le hC))

lemma uMean_sub [CompleteSpace F] {a b : ℕ → F} (ha : TotallyBounded (range a))
    (hb : TotallyBounded (range b)) : uMean (fun k => a k - b k) = uMean a - uMean b := by
  refine uMean_eq_of_tendsto ?_
  rw [show avg (fun k => a k - b k) = fun N => avg a N - avg b N from funext (avg_sub a b)]
  exact (tendsto_uMean ha).sub (tendsto_uMean hb)

lemma uMean_sum [CompleteSpace F] {ι : Type*} (s : Finset ι) {a : ι → ℕ → F}
    (ha : ∀ i, TotallyBounded (range (a i))) :
    uMean (fun k => ∑ i ∈ s, a i k) = ∑ i ∈ s, uMean (a i) := by
  refine uMean_eq_of_tendsto ?_
  have h : avg (fun k => ∑ i ∈ s, a i k) = fun N => ∑ i ∈ s, avg (a i) N := by
    funext N
    simp only [avg]
    rw [Finset.sum_comm, Finset.smul_sum]
  rw [h]
  exact tendsto_finsetSum _ fun i _ => tendsto_uMean (ha i)

/-- The generalized mean is shift invariant. -/
lemma uMean_succ [CompleteSpace F] {a : ℕ → F} (h : TotallyBounded (range a)) :
    uMean (fun k => a (k + 1)) = uMean a := by
  refine uMean_eq_of_tendsto ?_
  obtain ⟨C, hC⟩ := h.isBounded.exists_norm_le
  have hC' : ∀ k, ‖a k‖ ≤ C := fun k => hC _ ⟨k, rfl⟩
  have h1 : ∀ N, avg (fun k => a (k + 1)) N
      = avg a N + ((N : ℝ) + 1)⁻¹ • (a (N + 1) - a 0) := by
    intro N
    simp only [avg]
    rw [← smul_add]
    congr 1
    have h2 := Finset.sum_range_succ a (N + 1)
    rw [Finset.sum_range_succ'] at h2
    rw [eq_sub_of_add_eq h2]
    abel
  have h2 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ • (a (N + 1) - a 0)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * (C + C)) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C + C)
    refine squeeze_zero_norm (fun N => ?_) h3
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hC' _) (hC' _))) (by positivity)
  rw [funext h1]
  simpa using (tendsto_uMean h).add (h2.mono_left Nat.hyperfilter_le_atTop)

/-- The generalized mean commutes with continuous additive maps. -/
lemma uMean_map [CompleteSpace F] {a : ℕ → F} (h : TotallyBounded (range a)) {L : Type*}
    [FunLike L F F] [AddMonoidHomClass L F F] (f : L) (hf : Continuous f) :
    uMean (fun k => f (a k)) = f (uMean a) := by
  refine uMean_eq_of_tendsto ?_
  have h1 : avg (fun k => f (a k)) = fun N => f (avg a N) := by
    funext N
    simp only [avg]
    rw [map_real_smul f hf, map_sum]
  rw [h1]
  exact (hf.tendsto _).comp (tendsto_uMean h)

end Mean

section Abstract

variable {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- The algebra behind Lemma 2 and behind Step 2 of Theorem 1. Here `S` is a subspace invariant
under the operators `A i` and under maps `P i`. Each `P i` commutes with all differences
`A j - 1`, takes values fixed by `A i`, and fixes the vectors that are fixed by `A i`. Then a
vector of `S` annihilated by a product of the `A i - 1` is a sum of vectors of `S` fixed by the
individual `A i`. -/
lemma mem_iSup_of_prod_eq_zero (S : Submodule R V) (A : ι → Module.End R V) (P : ι → V → V)
    (hA : ∀ i, ∀ v ∈ S, A i v ∈ S) (hP : ∀ i, ∀ v ∈ S, P i v ∈ S)
    (hcomm : ∀ i j, ∀ v ∈ S, P i (A j v - v) = A j (P i v) - P i v)
    (hfix : ∀ i, ∀ v ∈ S, A i v = v → P i v = v)
    (hker : ∀ i, ∀ v ∈ S, A i (P i v) = P i v) (L : List ι) :
    ∀ v ∈ S, (L.map fun i => A i - 1).prod v = 0 →
      v ∈ ⨆ i, (LinearMap.ker (A i - 1) ⊓ S) := by
  have hS : ∀ L : List ι, ∀ v ∈ S, (L.map fun i => A i - 1).prod v ∈ S := by
    intro L
    induction L with
    | nil => intro v hv; simpa using hv
    | cons i L ih =>
      intro v hv
      simpa using S.sub_mem (hA i _ (ih v hv)) (ih v hv)
  have hPL : ∀ i, ∀ L : List ι, ∀ v ∈ S,
      (L.map fun i => A i - 1).prod (P i v) = P i ((L.map fun i => A i - 1).prod v) := by
    intro i L
    induction L with
    | nil => intro v _; simp
    | cons j L ih =>
      intro v hv
      have := hcomm i j _ (hS L v hv)
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih v hv,
        LinearMap.sub_apply, Module.End.one_apply, this]
  induction L with
  | nil =>
    intro v _ h
    have : v = 0 := by simpa using h
    rw [this]
    exact Submodule.zero_mem _
  | cons i L ih =>
    intro v hv h
    have hw : A i ((L.map fun i => A i - 1).prod v) = (L.map fun i => A i - 1).prod v := by
      simpa [sub_eq_zero] using h
    have h1 : (L.map fun i => A i - 1).prod (v - P i v) = 0 := by
      rw [map_sub, hPL i L v hv, hfix i _ (hS L v hv) hw, sub_self]
    have h2 : P i v ∈ ⨆ i, (LinearMap.ker (A i - 1) ⊓ S) :=
      Submodule.mem_iSup_of_mem i ⟨by simp [hker i v hv], hP i v hv⟩
    have h3 := Submodule.add_mem _ (ih _ (S.sub_mem hv (hP i v hv)) h1) h2
    simpa using h3

end Abstract

end PeriodicDecompositionSemigroups
