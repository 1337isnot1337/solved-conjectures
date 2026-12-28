import Conjectures.PeriodicDecompositionSemigroups.Classes
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Theorem 1: periodic decomposition for bounded one-parameter semigroups

Definitions of bounded (strongly continuous) one-parameter semigroups and groups, the compactness
of orbits (Step 1), the decomposition (Step 2), the statements for semigroups and groups, and the
version for a single vector of Remark 1.
-/

open Filter Topology Set
open scoped NNReal

namespace PeriodicDecompositionSemigroups

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A bounded one-parameter semigroup of bounded linear operators, without any continuity in the
parameter. -/
structure IsBoundedSemigroup (T : ℝ≥0 → E →L[𝕜] E) : Prop where
  map_zero : T 0 = 1
  map_add : ∀ s t, T (s + t) = T s * T t
  bounded : ∃ M : ℝ, ∀ t, ‖T t‖ ≤ M

/-- A bounded `C_0`-semigroup: all orbit maps `t ↦ T t x` are continuous on `[0, ∞)`. -/
structure IsBoundedC0Semigroup (T : ℝ≥0 → E →L[𝕜] E) : Prop extends IsBoundedSemigroup T where
  continuous_orbit : ∀ x, Continuous fun t => T t x

/-- A bounded `C_0`-group, indexed by the real line. -/
structure IsBoundedC0Group (T : ℝ → E →L[𝕜] E) : Prop where
  map_zero : T 0 = 1
  map_add : ∀ s t, T (s + t) = T s * T t
  bounded : ∃ M : ℝ, ∀ t, ‖T t‖ ≤ M
  continuous_orbit : ∀ x, Continuous fun t => T t x

namespace IsBoundedSemigroup

variable {T : ℝ≥0 → E →L[𝕜] E}

lemma apply_add (hT : IsBoundedSemigroup T) (s t : ℝ≥0) (x : E) : T (s + t) x = T s (T t x) := by
  rw [hT.map_add]
  rfl

lemma apply_comm (hT : IsBoundedSemigroup T) (s t : ℝ≥0) (x : E) : T s (T t x) = T t (T s x) := by
  rw [← hT.apply_add, add_comm, hT.apply_add]

/-- The scalar function `t ↦ φ (T t x)` is annihilated by the product of the difference
operators. -/
lemma diff_prod_apply (hT : IsBoundedSemigroup T) (φ : StrongDual 𝕜 E) (L : List ℝ≥0) (x : E) :
    (L.map (diff 𝕜)).prod (fun s => φ (T s x))
      = fun s => φ (T s ((L.map fun t => T t - 1).prod x)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    funext s
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, diff_apply,
      mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, map_sub, hT.apply_add]

/-- **Step 1.** If the product of the `T (t j) - 1` with positive `t j` annihilates `x` and the
orbit map of `x` is continuous at `0`, then the orbit of `x` is totally bounded. -/
lemma totallyBounded_orbit (hT : IsBoundedSemigroup T) {n : ℕ} (t : Fin n → ℝ≥0)
    (ht : ∀ j, 0 < t j) {x : E} (hx : Tendsto (fun s => T s x) (𝓝 0) (𝓝 x))
    (h : (List.ofFn fun j => T (t j) - 1).prod x = 0) :
    TotallyBounded (range fun s => T s x) := by
  obtain ⟨M, hM⟩ := hT.bounded
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨κ, _, ⟨C⟩⟩ := exists_commensurableClasses t ht
  -- the modulus of the scalar functions
  have hη : ∀ (φ : StrongDual 𝕜 E) (r s : ℝ≥0),
      ‖φ (T (r + s) x) - φ (T r x)‖ ≤ ‖φ‖ * (M * ‖T s x - x‖) := by
    intro φ r s
    rw [hT.apply_add, ← map_sub, ← map_sub]
    exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((T r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM r) (norm_nonneg _)))
      (norm_nonneg _))
  have hsmall : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ≥0, (s : ℝ) < δ → M * ‖T s x - x‖ < ε := by
    intro ε hε
    have h1 : Tendsto (fun s => M * ‖T s x - x‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx).const_mul M
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hε))
    exact ⟨δ, hδ, fun s hs => hd (by simpa [NNReal.dist_eq] using hs)⟩
  have hbuc : ∀ φ : StrongDual 𝕜 E, IsBUC fun s => φ (T s x) := by
    intro φ
    refine ⟨?_, ‖φ‖ * (M * ‖x‖), fun s => (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((T s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _)))
      (norm_nonneg _))⟩
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hsmall (ε / (‖φ‖ + 1)) (by positivity)
    have h1 : ∀ a b : ℝ≥0, a ≤ b → dist a b < δ → dist (φ (T a x)) (φ (T b x)) < ε := by
      intro a b hab hdist
      obtain ⟨s, rfl⟩ := exists_add_of_le hab
      rw [dist_comm, dist_eq_norm]
      have h2 : (s : ℝ) < δ := by simpa [NNReal.dist_eq] using hdist
      have h3 := hd s h2
      rw [lt_div_iff₀ (by positivity)] at h3
      have h4 : 0 ≤ M * ‖T s x - x‖ := by positivity
      nlinarith [hη φ a s]
    refine ⟨δ, hδ, fun a b hab => ?_⟩
    rcases le_total a b with hle | hle
    · exact h1 a b hle hab
    · rw [dist_comm] at hab ⊢
      exact h1 b a hle hab
  have : ∀ c, Fact ((0 : ℝ) < C.P c) := fun c => ⟨C.P_pos ht c⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hsmall (ε / (Fintype.card κ + 1)) (by positivity)
  -- parameters that are close modulo all the periods give close points of the orbit
  have hclose : ∀ a b : ℝ≥0,
      (∀ c, ‖(((a : ℝ) - b : ℝ) : AddCircle (C.P c : ℝ))‖ < δ) → ‖T a x - T b x‖ < ε := by
    intro a b hab
    have hle : ‖T a x - T b x‖ ≤ Fintype.card κ * (ε / (Fintype.card κ + 1)) := by
      refine NormedSpace.norm_le_dual_bound 𝕜 _ (by positivity) fun φ => ?_
      obtain ⟨μ, G, hG, hsum, -, -, hω⟩ := lemma_3 t ht C (hbuc φ) (by
        have h1 := hT.diff_prod_apply φ (List.ofFn t) x
        rw [List.map_ofFn, List.map_ofFn] at h1
        refine h1.trans ?_
        funext s
        have h2 : (List.ofFn ((fun t => T t - 1) ∘ t)).prod x = 0 := h
        simp [h2])
      have hωle : ∀ s : ℝ≥0, (s : ℝ) < δ →
          omega (fun s => φ (T s x)) s ≤ ‖φ‖ * (ε / (Fintype.card κ + 1)) := fun s hs =>
        ciSup_le fun r => (hη φ r s).trans
          (mul_le_mul_of_nonneg_left (hd s hs).le (norm_nonneg _))
      have hGc : ∀ c, ‖G c a - G c b‖ ≤ ‖φ‖ * (ε / (Fintype.card κ + 1)) := by
        intro c
        have h1 := hab c
        rw [AddCircle.norm_eq] at h1
        set z : ℤ := round ((C.P c : ℝ)⁻¹ * ((a : ℝ) - b))
        set r : ℝ := (a : ℝ) - b - z * C.P c with hr
        have h2 : G c a = G c (b + r) := by
          rw [← (hG c).2.1.int_mul z (b + r)]
          congr 1
          rw [hr]
          ring
        rw [h2]
        rcases le_total 0 r with h0 | h0
        · rw [abs_of_nonneg h0] at h1
          exact (hω c ⟨r, h0⟩ b).trans (hωle ⟨r, h0⟩ h1)
        · rw [abs_of_nonpos h0] at h1
          have h3 := (hω c ⟨-r, neg_nonneg.2 h0⟩ (b + r)).trans (hωle ⟨-r, neg_nonneg.2 h0⟩ h1)
          change ‖G c (b + r + -r) - G c (b + r)‖ ≤ _ at h3
          rw [add_neg_cancel_right] at h3
          rwa [norm_sub_rev]
      have h4 : φ (T a x - T b x) = ∑ c, (G c a - G c b) := by
        rw [map_sub, hsum a, hsum b, Finset.sum_sub_distrib]
        abel
      rw [h4]
      refine (norm_sum_le_of_le _ fun c _ => hGc c).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    refine hle.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  -- finitely many parameters suffice, by compactness of the product of the circles
  let q : ℝ≥0 → ∀ c, AddCircle (C.P c : ℝ) := fun s c => ((s : ℝ) : AddCircle (C.P c : ℝ))
  obtain ⟨S, hSsub, hSf, hS⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ.totallyBounded.subset (subset_univ (range q))) δ hδ
  choose! p hp using fun y (hy : y ∈ S) => hSsub hy
  refine ⟨(fun y => T (p y) x) '' S, hSf.image _, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨y, hy, hay⟩ : ∃ y ∈ S, dist (q a) y < δ := by simpa using hS ⟨a, rfl⟩
  refine mem_iUnion₂.2 ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine hclose _ _ fun c => ?_
  rw [← hp y hy] at hay
  have := (dist_le_pi_dist _ _ c).trans_lt hay
  rwa [dist_eq_norm, ← AddCircle.coe_sub] at this

/-- **Step 2.** A vector with totally bounded orbit that is annihilated by the product of the
`T (t j) - 1` is a sum of vectors fixed by the individual `T (t j)`. -/
lemma mem_iSup_of_totallyBounded [CompleteSpace E] (hT : IsBoundedSemigroup T) {n : ℕ}
    (t : Fin n → ℝ≥0) {x : E} (hx : TotallyBounded (range fun s => T s x))
    (h : (List.ofFn fun j => T (t j) - 1).prod x = 0) :
    x ∈ ⨆ j, (T (t j) - 1).ker := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have himage : ∀ {s : Set E} (f : E →L[𝕜] E), TotallyBounded s → TotallyBounded (f '' s) :=
    fun f hs => hs.image f.uniformContinuous
  let S : Submodule 𝕜 E :=
    { carrier := {y | TotallyBounded (range fun s => T s y)}
      zero_mem' := by
        have : (range fun s => T s (0 : E)) = {0} := by simp
        rw [mem_ofPred_eq, this]
        exact totallyBounded_singleton 0
      add_mem' := by
        intro y z hy hz
        have hK : ∀ {s : Set E}, TotallyBounded s → IsCompact (closure s) := fun hs =>
          hs.closure.isCompact_of_isClosed isClosed_closure
        refine (((hK hy).prod (hK hz)).image continuous_add).totallyBounded.subset ?_
        rintro _ ⟨s, rfl⟩
        exact ⟨(T s y, T s z), ⟨subset_closure ⟨s, rfl⟩, subset_closure ⟨s, rfl⟩⟩, by simp⟩
      smul_mem' := by
        intro c y hy
        refine (himage (c • (1 : E →L[𝕜] E)) hy).subset ?_
        rintro _ ⟨s, rfl⟩
        exact ⟨T s y, ⟨s, rfl⟩, by simp⟩ }
  let P : Fin n → E → E := fun j y => uMean fun k : ℕ => T (k * t j) y
  have hsub : ∀ j, ∀ y ∈ S, TotallyBounded (range fun k : ℕ => T (k * t j) y) := by
    intro j y hy
    refine TotallyBounded.subset ?_ hy
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  have hA : ∀ j, ∀ y ∈ S, (T (t j)).toLinearMap y ∈ S := by
    intro j y hy
    refine TotallyBounded.subset ?_ hy
    rintro _ ⟨s, rfl⟩
    exact ⟨s + t j, hT.apply_add _ _ _⟩
  -- the operators commute with the generalized mean
  have hTP : ∀ s j, ∀ y ∈ S, T s (P j y) = P j (T s y) := by
    intro s j y hy
    have := uMean_map (hsub j y hy) (T s) (T s).continuous
    simp only [P]
    rw [← this]
    congr 1
    funext k
    exact hT.apply_comm _ _ _
  have hPS : ∀ j, ∀ y ∈ S, P j y ∈ S := by
    intro j y hy
    refine TotallyBounded.subset ?_ (isCompact_closure_convexHull hy).totallyBounded
    rintro _ ⟨s, rfl⟩
    change T s (P j y) ∈ _
    rw [hTP s j y hy]
    refine uMean_mem hy fun k => ⟨k * t j + s, hT.apply_add _ _ _⟩
  have hcomm : ∀ i j, ∀ y ∈ S, P i ((T (t j)).toLinearMap y - y)
      = (T (t j)).toLinearMap (P i y) - P i y := by
    intro i j y hy
    change P i (T (t j) y - y) = T (t j) (P i y) - P i y
    rw [hTP _ i y hy]
    simp only [P, map_sub]
    exact uMean_sub (hsub i _ (hA j y hy)) (hsub i y hy)
  have hfix : ∀ j, ∀ y ∈ S, (T (t j)).toLinearMap y = y → P j y = y := by
    intro j y _ hy
    have hy' : T (t j) y = y := hy
    have h1 : ∀ k : ℕ, T (k * t j) y = y := by
      intro k
      induction k with
      | zero => simp [hT.map_zero]
      | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hT.apply_add, hy', ih]
    simp only [P, h1, uMean_const]
  have hker : ∀ j, ∀ y ∈ S, (T (t j)).toLinearMap (P j y) = P j y := by
    intro j y hy
    change T (t j) (P j y) = P j y
    rw [hTP _ j y hy]
    simp only [P]
    rw [← uMean_succ (hsub j y hy)]
    congr 1
    funext k
    rw [Nat.cast_succ, add_mul, one_mul, hT.apply_add]
  have hprod : ∀ (L : List (Fin n)) (y : E),
      (L.map fun j => (T (t j)).toLinearMap - 1).prod y = (L.map fun j => T (t j) - 1).prod y := by
    intro L y
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
      rfl
  have key := mem_iSup_of_prod_eq_zero S (fun j => (T (t j)).toLinearMap) P hA hPS hcomm hfix hker
    (List.finRange n) x hx (by rw [hprod, ← List.ofFn_eq_map]; exact h)
  have hle : ⨆ j, (LinearMap.ker ((T (t j)).toLinearMap - 1) ⊓ S) ≤ ⨆ j, (T (t j) - 1).ker :=
    iSup_mono fun j y hy => hy.1
  exact hle key

/-- The easy inclusion in (1). -/
lemma iSup_ker_le (hT : IsBoundedSemigroup T) {n : ℕ} (t : Fin n → ℝ≥0) :
    ⨆ j, (T (t j) - 1).ker ≤ ((List.ofFn fun j => T (t j) - 1).prod).ker := by
  refine iSup_le fun j y hy => ?_
  have hy' : T (t j) y = y := sub_eq_zero.1 hy
  have hfix : ∀ L : List (Fin n), T (t j) ((L.map fun j => T (t j) - 1).prod y)
      = (L.map fun j => T (t j) - 1).prod y := by
    intro L
    induction L with
    | nil => simpa using hy'
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
        sub_apply, one_apply_eq_self, map_sub, ih]
      rw [hT.apply_comm, ih]
  have h0 : ∀ L : List (Fin n), j ∈ L → (L.map fun j => T (t j) - 1).prod y = 0 := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      intro hj
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rcases List.mem_cons.1 hj with rfl | hj
      · simp [hfix L]
      · rw [ih hj, _root_.map_zero]
  change (List.ofFn fun j => T (t j) - 1).prod y = 0
  rw [List.ofFn_eq_map]
  exact h0 _ (List.mem_finRange j)

end IsBoundedSemigroup

section Semigroup

variable [CompleteSpace E] {T : ℝ≥0 → E →L[𝕜] E}

/-- **Remark 1.** In a bounded semigroup without continuity assumption, a vector `x` in the left
side of (1) with `T s x → x` as `s → 0` is a sum as in the right side of (1). -/
theorem mem_iSup_ker_of_tendsto (hT : IsBoundedSemigroup T) {n : ℕ} (t : Fin n → ℝ≥0) {x : E}
    (hx : Tendsto (fun s => T s x) (𝓝 0) (𝓝 x))
    (h : x ∈ ((List.ofFn fun j => T (t j) - 1).prod).ker) :
    x ∈ ⨆ j, (T (t j) - 1).ker := by
  by_cases h0 : ∃ j, t j = 0
  · obtain ⟨j, hj⟩ := h0
    refine Submodule.mem_iSup_of_mem j ?_
    change T (t j) x - x = 0
    simp [hj, hT.map_zero]
  · push Not at h0
    exact hT.mem_iSup_of_totallyBounded t
      (hT.totallyBounded_orbit t (fun j => pos_iff_ne_zero.2 (h0 j)) hx h) h

omit [CompleteSpace E] in
lemma IsBoundedC0Semigroup.tendsto_zero (hT : IsBoundedC0Semigroup T) (x : E) :
    Tendsto (fun s => T s x) (𝓝 0) (𝓝 x) := by
  simpa [hT.map_zero] using (hT.continuous_orbit x).tendsto 0

/-- **Theorem 1 for semigroups.** For a bounded `C_0`-semigroup on a real or complex Banach space
and all `t_1, ..., t_n ≥ 0` the kernel of the product of the operators `T (t j) - 1` is the sum of
their kernels. -/
theorem ker_prod_eq_iSup_ker (hT : IsBoundedC0Semigroup T) {n : ℕ} (t : Fin n → ℝ≥0) :
    ((List.ofFn fun j => T (t j) - 1).prod).ker = ⨆ j, (T (t j) - 1).ker :=
  le_antisymm
    (fun x hx => mem_iSup_ker_of_tendsto hT.toIsBoundedSemigroup t (hT.tendsto_zero x) hx)
    (hT.toIsBoundedSemigroup.iSup_ker_le t)

/-- **Theorem 1, last statement, for semigroups.** If all `t j` are nonzero, then every vector in
the left side of (1) has a relatively compact orbit. -/
theorem isCompact_closure_orbit (hT : IsBoundedC0Semigroup T) {n : ℕ} (t : Fin n → ℝ≥0)
    (ht : ∀ j, t j ≠ 0) {x : E} (hx : x ∈ ((List.ofFn fun j => T (t j) - 1).prod).ker) :
    IsCompact (closure (range fun s => T s x)) :=
  (hT.toIsBoundedSemigroup.totallyBounded_orbit t (fun j => pos_iff_ne_zero.2 (ht j))
    (hT.tendsto_zero x) hx).closure.isCompact_of_isClosed isClosed_closure

end Semigroup

section Group

variable {T : ℝ → E →L[𝕜] E}

namespace IsBoundedC0Group

lemma apply_add (hT : IsBoundedC0Group T) (s t : ℝ) (x : E) : T (s + t) x = T s (T t x) := by
  rw [hT.map_add]
  rfl

/-- The restriction of a bounded `C_0`-group to the half-line. -/
lemma semigroup (hT : IsBoundedC0Group T) : IsBoundedC0Semigroup fun s : ℝ≥0 => T s where
  map_zero := by simpa using hT.map_zero
  map_add s t := by simpa using hT.map_add s t
  bounded := by
    obtain ⟨M, hM⟩ := hT.bounded
    exact ⟨M, fun t => hM t⟩
  continuous_orbit x := (hT.continuous_orbit x).comp NNReal.continuous_coe

lemma commute (hT : IsBoundedC0Group T) (s t : ℝ) : Commute (T s) (T t) := by
  change T s * T t = T t * T s
  rw [← hT.map_add, add_comm, hT.map_add]

/-- Replacing `t` by `|t|` multiplies `T t - 1` by an operator commuting with the group. -/
lemma exists_factor (hT : IsBoundedC0Group T) (t : ℝ) :
    ∃ W : E →L[𝕜] E, (∀ s, Commute W (T s)) ∧ T |t| - 1 = W * (T t - 1) := by
  rcases le_total 0 t with h | h
  · exact ⟨1, fun s => Commute.one_left _, by rw [abs_of_nonneg h, one_mul]⟩
  · refine ⟨-T (-t), fun s => (hT.commute _ _).neg_left, ?_⟩
    rw [abs_of_nonpos h, mul_sub, mul_one, neg_mul, ← hT.map_add, neg_add_cancel, hT.map_zero]
    abel

/-- The kernel of `T |t| - 1` is contained in the kernel of `T t - 1`. -/
lemma ker_abs_le (hT : IsBoundedC0Group T) (t : ℝ) : (T |t| - 1).ker ≤ (T t - 1).ker := by
  intro y hy
  have hy' : T |t| y = y := sub_eq_zero.1 hy
  refine sub_eq_zero.2 ?_
  change T t y = y
  rcases le_total 0 t with h | h
  · rwa [abs_of_nonneg h] at hy'
  · rw [abs_of_nonpos h] at hy'
    calc T t y = T t (T (-t) y) := by rw [hy']
      _ = y := by rw [← hT.apply_add, add_neg_cancel, hT.map_zero]; rfl

/-- A vector annihilated by the product for `t` is annihilated by the product for `|t|`. -/
lemma ker_prod_le_abs (hT : IsBoundedC0Group T) {n : ℕ} (t : Fin n → ℝ) :
    ((List.ofFn fun j => T (t j) - 1).prod).ker
      ≤ ((List.ofFn fun j => T |t j| - 1).prod).ker := by
  have key : ∀ L : List (Fin n), ∃ W : E →L[𝕜] E, (∀ s, Commute W (T s)) ∧
      (L.map fun j => T |t j| - 1).prod = W * (L.map fun j => T (t j) - 1).prod := by
    intro L
    induction L with
    | nil => exact ⟨1, fun s => Commute.one_left _, by simp⟩
    | cons i L ih =>
      obtain ⟨W, hW, h⟩ := ih
      obtain ⟨V, hV, h'⟩ := hT.exists_factor (t i)
      refine ⟨V * W, fun s => (hV s).mul_left (hW s), ?_⟩
      have hc : (T (t i) - 1) * W = W * (T (t i) - 1) :=
        ((hW (t i)).sub_right (Commute.one_right W)).eq.symm
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, h, h', mul_assoc,
        ← mul_assoc _ W, hc]
      simp only [mul_assoc]
  intro x hx
  obtain ⟨W, -, h⟩ := key (List.finRange n)
  have hx' : (List.ofFn fun j => T (t j) - 1).prod x = 0 := hx
  change (List.ofFn fun j => T |t j| - 1).prod x = 0
  rw [List.ofFn_eq_map] at hx' ⊢
  rw [h, mul_apply_eq_comp, hx', _root_.map_zero]

/-- The easy inclusion in (1) for groups. -/
lemma iSup_ker_le (hT : IsBoundedC0Group T) {n : ℕ} (t : Fin n → ℝ) :
    ⨆ j, (T (t j) - 1).ker ≤ ((List.ofFn fun j => T (t j) - 1).prod).ker := by
  refine iSup_le fun j y hy => ?_
  have hy' : (T (t j) - 1) y = 0 := hy
  have hc : ∀ i, Commute (T (t i) - 1) (T (t j) - 1) := fun i =>
    ((hT.commute _ _).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  have h0 : ∀ L : List (Fin n), j ∈ L → (L.map fun j => T (t j) - 1).prod y = 0 := by
    intro L hj
    induction L with
    | nil => simp at hj
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rcases List.mem_cons.1 hj with rfl | hj
      · have h1 : Commute (T (t j) - 1) (L.map fun j => T (t j) - 1).prod :=
          Commute.list_prod_right _ _ fun a ha => by
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
            exact (hc i).symm
        rw [← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp, hy', _root_.map_zero]
      · rw [ih hj, _root_.map_zero]
  change (List.ofFn fun j => T (t j) - 1).prod y = 0
  rw [List.ofFn_eq_map]
  exact h0 _ (List.mem_finRange j)

end IsBoundedC0Group

variable [CompleteSpace E]

/-- **Theorem 1 for groups.** For a bounded `C_0`-group on a real or complex Banach space and all
real `t_1, ..., t_n` the kernel of the product of the operators `T (t j) - 1` is the sum of their
kernels. -/
theorem group_ker_prod_eq_iSup_ker (hT : IsBoundedC0Group T) {n : ℕ} (t : Fin n → ℝ) :
    ((List.ofFn fun j => T (t j) - 1).prod).ker = ⨆ j, (T (t j) - 1).ker := by
  refine le_antisymm (fun x hx => ?_) (hT.iSup_ker_le t)
  have h1 := (ker_prod_eq_iSup_ker hT.semigroup fun j => ⟨|t j|, abs_nonneg _⟩).le
    (hT.ker_prod_le_abs t hx)
  have h2 : ⨆ j, (T |t j| - 1).ker ≤ ⨆ j, (T (t j) - 1).ker :=
    iSup_mono fun j => hT.ker_abs_le (t j)
  exact h2 h1

/-- **Theorem 1, last statement, for groups.** If all `t j` are nonzero, then every vector in the
left side of (1) has a relatively compact forward orbit. -/
theorem group_isCompact_closure_orbit (hT : IsBoundedC0Group T) {n : ℕ} (t : Fin n → ℝ)
    (ht : ∀ j, t j ≠ 0) {x : E} (hx : x ∈ ((List.ofFn fun j => T (t j) - 1).prod).ker) :
    IsCompact (closure ((fun s => T s x) '' Ici (0 : ℝ))) := by
  have h1 := isCompact_closure_orbit hT.semigroup (fun j => ⟨|t j|, abs_nonneg _⟩)
    (fun j h => ht j (abs_eq_zero.1 (congrArg NNReal.toReal h))) (hT.ker_prod_le_abs t hx)
  have h2 : (fun s => T s x) '' Ici (0 : ℝ) = range fun s : ℝ≥0 => T s x := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, rfl⟩
  rwa [h2]

end Group

end PeriodicDecompositionSemigroups
