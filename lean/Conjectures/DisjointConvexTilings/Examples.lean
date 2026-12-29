module

public import Conjectures.DisjointConvexTilings.Corollaries
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Weakly compactly generated spaces, Hilbert spaces and Chebyshev sets

Reflexive spaces, separable spaces and `c₀(Γ)` are weakly compactly generated. In particular every
Hilbert space is, which gives the unconditional answer for Hilbert spaces and Corollary 5.
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise Filter

section General

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Reflexive Banach spaces are weakly compactly generated. -/
theorem isWCG_of_reflexive
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) : IsWCG X := by
  refine ⟨(closedBall (0 : X) 1 : Set X), ?_, ?_⟩
  · have hcl : IsClosed (toWeakSpace ℝ X '' closedBall (0 : X) 1) :=
      isClosed_weak_image (convex_closedBall (0 : X) 1) isClosed_closedBall
    rw [IsWeaklyCompact, ← hcl.closure_eq]
    refine NormedSpace.isCompact_closure_of_isBounded ℝ X _ ?_ ?_
    · rw [preimage_image_eq _ (toWeakSpace ℝ X).injective]
      exact isBounded_closedBall
    · intro Λ _
      obtain ⟨x, hx⟩ := hX (WeakDual.toStrongDual Λ)
      exact ⟨toWeakSpace ℝ X x, by
        apply WeakDual.toStrongDual.injective
        rw [← hx]; rfl⟩
  · refine eq_univ_of_forall fun x => subset_closure ?_
    have : x = (‖x‖ + 1) • ((‖x‖ + 1)⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    linarith

lemma _root_.IsCompact.isWeaklyCompact {K : Set X} (hK : IsCompact K) : IsWeaklyCompact K :=
  hK.image (toWeakSpaceCLM ℝ X).continuous

/-- Separable Banach spaces are weakly compactly generated. -/
theorem isWCG_of_separable [TopologicalSpace.SeparableSpace X] : IsWCG X := by
  let d := TopologicalSpace.denseSeq X
  let c : ℕ → ℝ := fun n => (((n : ℝ) + 1) * (‖d n‖ + 1))⁻¹
  have hc : ∀ n, 0 < c n := fun n => by positivity
  refine ⟨insert 0 (range fun n => c n • d n), (Tendsto.isCompact_insert_range ?_).isWeaklyCompact,
    ?_⟩
  · refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_smul, Real.norm_of_nonneg (hc n).le]
    calc c n * ‖d n‖ ≤ c n * (‖d n‖ + 1) := by gcongr; linarith
      _ = 1 / ((n : ℝ) + 1) := by simp only [c]; field_simp
  · refine eq_univ_of_univ_subset ?_
    rw [← (TopologicalSpace.denseRange_denseSeq X).closure_range]
    refine closure_mono ?_
    rintro _ ⟨n, rfl⟩
    have : d n = (c n)⁻¹ • (c n • d n) := by
      rw [smul_smul, inv_mul_cancel₀ (hc n).ne', one_smul]
    change d n ∈ _
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨n, rfl⟩))

end General

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Hilbert spaces are reflexive. -/
lemma hilbert_reflexive :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Λ
  let J : E →L[ℝ] StrongDual ℝ E := innerSL ℝ
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (Λ ∘L J), ContinuousLinearMap.ext fun φ => ?_⟩
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective φ
  rw [NormedSpace.dual_def, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  rfl

theorem isWCG_hilbert : IsWCG E := isWCG_of_reflexive hilbert_reflexive

variable (E) in
/-- **No Hilbert space, separable or not, has a disjoint tiling by convex bodies.** -/
theorem hilbert_no_disjointTiling (T : Set (Set E)) : ¬ IsDisjointTiling T :=
  no_disjointTiling isWCG_hilbert T

/-- The answer to Problem 6.2 of De Bernardi, Russo and Somaglia, for `ℓ₂(Γ)` with any index set
`Γ`, in particular of cardinality continuum. The tiles need not be bounded. -/
theorem l2_no_disjointTiling (Γ : Type*) (T : Set (Set (lp (fun _ : Γ => ℝ) 2))) :
    ¬ IsDisjointTiling T :=
  hilbert_no_disjointTiling _ T

/-- **Corollary 5 (Klee).** A Chebyshev set in a Hilbert space all of whose points are isolated
consists of one point. -/
theorem chebyshev_isolated {A : Set E}
    (hcheb : ∀ x : E, ∃! a, a ∈ A ∧ ∀ b ∈ A, dist x a ≤ dist x b)
    (hiso : ∀ a ∈ A, ∃ r > 0, ∀ b ∈ A, dist b a < r → b = a) : ∃ a, A = {a} := by
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := hcheb 0
  by_contra! hcon
  obtain ⟨b₀, hb₀, hne⟩ : ∃ b ∈ A, b ≠ a₀ := by
    by_contra! h
    exact hcon a₀ (eq_singleton_iff_unique_mem.2 ⟨ha₀, h⟩)
  let C : E → Set E := fun a => {x | ∀ b ∈ A, dist x a ≤ dist x b}
  have hdisj : ∀ a ∈ A, ∀ b ∈ A, ∀ x, x ∈ C a → x ∈ C b → a = b := fun a ha b hb x hxa hxb =>
    (hcheb x).unique ⟨ha, hxa⟩ ⟨hb, hxb⟩
  have hself : ∀ a, a ∈ C a := fun a b _ => by simp
  have hint : ∀ a ∈ A, a ∈ interior (C a) := by
    intro a ha
    obtain ⟨r, hr, h⟩ := hiso a ha
    refine mem_interior.2 ⟨ball a (r / 2), fun x hx b hb => ?_, isOpen_ball,
      mem_ball_self (by positivity)⟩
    rw [mem_ball] at hx
    by_cases hba : b = a
    · rw [hba]
    · have h1 : r ≤ dist b a := not_lt.1 fun h' => hba (h b hb h')
      linarith [dist_triangle b x a, dist_comm b x]
  have hform : ∀ a, C a = ⋂ b ∈ A, {x : E | innerSL ℝ (b - a) x ≤ (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2} := by
    intro a
    ext x
    simp only [C, mem_ofPred_eq, mem_iInter]
    refine forall₂_congr fun b _ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real, norm_sub_sq_real, innerSL_apply_apply, inner_sub_left,
      real_inner_comm x b, real_inner_comm x a]
    constructor <;> intro h <;> linarith
  refine no_disjointTiling isWCG_hilbert (C '' A) ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨C a₀, ⟨a₀, ha₀, rfl⟩, C b₀, ⟨b₀, hb₀, rfl⟩, fun h =>
      hne (hdisj b₀ hb₀ a₀ ha₀ b₀ (hself b₀) (h ▸ hself b₀))⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, ?_, a, hint a ha⟩
    · rw [hform]
      exact convex_iInter₂ fun b _ => convex_halfSpace_le (innerSL ℝ (b - a)).toLinearMap.isLinear _
    · rw [hform]
      exact isClosed_biInter fun b _ => isClosed_le (innerSL ℝ (b - a)).continuous continuous_const
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ⟨ha, h⟩, -⟩ := hcheb x
    exact ⟨C a, ⟨a, ha, rfl⟩, h⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    refine disjoint_left.2 fun x hx hx' => hab ?_
    rw [hdisj a ha b hb x (interior_subset hx) (interior_subset hx')]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    refine disjoint_left.2 fun x hx hx' => hab ?_
    rw [hdisj a ha b hb x hx hx']

end Hilbert

section CZero

open ZeroAtInfty

variable (Γ : Type*) [TopologicalSpace Γ] [DiscreteTopology Γ]

open Classical in
/-- The unit vector of `c₀(Γ)` at `γ`. -/
noncomputable def c0Unit (γ : Γ) : C₀(Γ, ℝ) where
  toFun := (Pi.single γ 1 : Γ → ℝ)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(finite_singleton γ).compl_mem_cofinite] with x hx
    exact (Pi.single_eq_of_ne (M := fun _ : Γ => ℝ) hx 1).symm

open Classical in
lemma c0_sum_apply (s : Finset Γ) (a : Γ → ℝ) (x : Γ) :
    (∑ γ ∈ s, a γ • c0Unit Γ γ : C₀(Γ, ℝ)) x = if x ∈ s then a x else 0 := by
  have h : ∀ s : Finset Γ, (∑ γ ∈ s, a γ • c0Unit Γ γ : C₀(Γ, ℝ)) x =
      ∑ γ ∈ s, a γ * (Pi.single γ 1 : Γ → ℝ) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert γ s hγ ih =>
      rw [Finset.sum_insert hγ, Finset.sum_insert hγ, ZeroAtInftyContinuousMap.add_apply, ih]
      rfl
  rw [h]
  simp [Pi.single_apply]

omit [DiscreteTopology Γ] in
lemma c0_norm_le {f : C₀(Γ, ℝ)} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |f x| ≤ M) : ‖f‖ ≤ M := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hM).2 h

/-- The space `c₀(Γ)` is weakly compactly generated for every set `Γ`. -/
theorem isWCG_c0 : IsWCG C₀(Γ, ℝ) := by
  classical
  refine ⟨insert 0 (range (c0Unit Γ)), ?_, ?_⟩
  · rw [IsWeaklyCompact, image_insert_eq, map_zero, ← range_comp]
    refine Tendsto.isCompact_insert_range_of_cofinite ?_
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ C₀(Γ, ℝ)).flip
      (fun x y h => by
        by_contra hne
        obtain ⟨φ, hφ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
        exact hφ congr($h φ))).2 fun φ => ?_
    have hsum : Summable fun γ => |φ (c0Unit Γ γ)| := by
      refine summable_of_sum_le (fun _ => abs_nonneg _) (c := ‖φ‖) fun s => ?_
      let a : Γ → ℝ := fun γ => SignType.sign (φ (c0Unit Γ γ))
      have h1 : ∑ γ ∈ s, |φ (c0Unit Γ γ)| = φ (∑ γ ∈ s, a γ • c0Unit Γ γ) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [map_smul, smul_eq_mul, sign_mul_self]
      rw [h1]
      refine (le_abs_self _).trans ((φ.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (c0_norm_le Γ zero_le_one fun x => ?_)))
      rw [c0_sum_apply]
      split_ifs
      · rcases lt_trichotomy (φ (c0Unit Γ x)) 0 with h | h | h <;> simp [a, h]
      · simp
    have := tendsto_zero_iff_abs_tendsto_zero _ |>.2 hsum.tendsto_cofinite_zero
    change Tendsto (fun γ => φ (c0Unit Γ γ)) cofinite (𝓝 (φ 0))
    rwa [map_zero]
  · refine eq_univ_of_forall fun f => Metric.mem_closure_iff.2 fun ε hε => ?_
    have hf := f.zero_at_infty'
    rw [cocompact_eq_cofinite] at hf
    have hfin : {x | ¬ |f x| < ε / 2}.Finite := by
      have := hf.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
      simpa [Filter.Eventually, mem_cofinite, compl_ofPred] using this
    refine ⟨∑ γ ∈ hfin.toFinset, f γ • c0Unit Γ γ, Submodule.sum_mem _ fun γ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨γ, rfl⟩)), ?_⟩
    rw [dist_eq_norm]
    refine (c0_norm_le Γ (half_pos hε).le fun x => ?_).trans_lt (half_lt_self hε)
    rw [ZeroAtInftyContinuousMap.sub_apply, c0_sum_apply]
    split_ifs with h
    · simp [(half_pos hε).le]
    · rw [Set.Finite.mem_toFinset, mem_ofPred_eq, not_not] at h
      simpa using h.le

end CZero

end DisjointConvexTilings
