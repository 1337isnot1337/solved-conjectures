import Conjectures.KleeTricotFlats.Products
import Conjectures.KleeTricotFlats.Smooth
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# The "at most" version of the Klee-Tricot conjecture on flats in convex tilings

Klee and Tricot (*Locally countable plump tilings are flat*, Math. Ann. 277 (1987), p. 324) consider
countable tilings of a complete metric linear space `X` in which all supporting cones have dimension
at most `s`. The paper prints that every tile then contains a flat of codimension at least `s`, which
is trivially true (`printed_version_trivial`). This file is about the reading "at most `s`"
(`AtMostConjecture`), which is an inference and not a documented erratum.

For `1 ≤ s` the reading is true exactly if `s = 1` or `X` has at most `s` linearly independent
continuous linear functionals (`atMostConjecture_iff`). For `2 ≤ s` and more functionals the failure
is quantitative (`exists_counterexample`). No published theorem is assumed; in particular the case
`s = 1`, which is due to Klee and Tricot, is proved in `KleeTricotFlats.Smooth`.
-/

namespace KleeTricotFlats

open Set Topology Module TopologicalSpace

universe u

/-- The dimension of the space of continuous linear functionals on `X`. -/
noncomputable def functionalDim (X : Type u) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] : Cardinal.{u} :=
  Module.rank ℝ (X →L[ℝ] ℝ)

section Functionals

variable {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

variable (X) in
/-- The intersection of the kernels of all continuous linear functionals. -/
def commonKernel : Submodule ℝ X := ⨅ f : X →L[ℝ] ℝ, LinearMap.ker (f : X →ₗ[ℝ] ℝ)

theorem mem_commonKernel {v : X} : v ∈ commonKernel X ↔ ∀ f : X →L[ℝ] ℝ, f v = 0 := by
  simp [commonKernel]

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- At an interior point the supporting cone contains only the zero functional, so a bound for the
points of the boundary is a bound for all points of a tile. -/
theorem suppCone_of_mem_interior {C : Set X} {p : X} (hp : p ∈ interior C) :
    suppCone C p = {0} := by
  refine Subset.antisymm (fun g hg => ?_) (by simpa using zero_mem_suppCone C p)
  ext v
  obtain ⟨δ, hδ, hl⟩ := eventually_line (d := v) (mem_interior_iff_mem_nhds.1 hp)
  have h1 := hg _ (hl δ (abs_of_pos hδ).le)
  have h2 := hg _ (hl (-δ) (by rw [abs_neg, abs_of_pos hδ]))
  rw [map_add, map_smul, smul_eq_mul] at h1 h2
  have h3 : δ * g v = 0 := by linarith
  simpa [hδ.ne'] using h3

omit [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
/-- Linearly independent continuous functionals `f₁, …, f_j` define a map onto `ℝ^j`. -/
theorem pi_surjective {j : ℕ} {f : Fin j → X →L[ℝ] ℝ} (hf : LinearIndependent ℝ f) :
    Function.Surjective (ContinuousLinearMap.pi f) := by
  let π : X →ₗ[ℝ] (Fin j → ℝ) := (ContinuousLinearMap.pi f : X →L[ℝ] (Fin j → ℝ))
  suffices h : LinearMap.range π = ⊤ from LinearMap.range_eq_top.1 h
  by_contra hne
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  refine hφ ?_
  have hsum : ∀ y, φ y = ∑ i, y i * φ (Pi.single i 1) := fun y => by
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ φ y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 2
    ext k
    simp [Pi.single_apply, eq_comm]
  have hzero : ∑ i, φ (Pi.single i 1) • f i = 0 := by
    ext x
    have h1 : φ (π x) = 0 := hker ⟨x, rfl⟩
    rw [hsum] at h1
    simpa [π, mul_comm] using h1
  have h := Fintype.linearIndependent_iff.1 hf _ hzero
  ext y
  simp [h]

/-- A subspace in the kernel of a linear map onto `ℝ^j` has codimension at least `j`. -/
theorem le_codim_of_le_ker {X : Type*} [AddCommGroup X] [Module ℝ X] {j : ℕ}
    (π : X →ₗ[ℝ] (Fin j → ℝ)) (hπ : Function.Surjective π) {M : Submodule ℝ X}
    (hM : M ≤ LinearMap.ker π) : (j : Cardinal) ≤ codim M := by
  choose x hx using fun i : Fin j => hπ (Pi.single i 1)
  refine Module.le_rank_iff.2 ⟨fun i => M.mkQ (x i), ?_⟩
  refine LinearIndependent.of_comp (M.liftQ π hM) ?_
  have : (M.liftQ π hM ∘ fun i => M.mkQ (x i)) = fun i => (Pi.single i 1 : Fin j → ℝ) := by
    ext i : 1
    simp [hx]
  rw [this]
  exact Pi.linearIndependent_single_one (Fin j) ℝ

/-- If `X` has only `m` independent continuous functionals, their common kernel has codimension
exactly `m`. -/
theorem codim_commonKernel {m : ℕ} (h : functionalDim X = m) : codim (commonKernel X) = m := by
  have hfin : FiniteDimensional ℝ (X →L[ℝ] ℝ) := by
    refine Module.rank_lt_aleph0_iff.1 ?_
    rw [functionalDim] at h
    rw [h]; exact Cardinal.natCast_lt_aleph0
  refine le_antisymm ?_ ?_
  · let ev : X →ₗ[ℝ] Dual ℝ (X →L[ℝ] ℝ) := (ContinuousLinearMap.coeLM ℝ).flip
    have hker : LinearMap.ker ev = commonKernel X := by
      ext v
      rw [mem_commonKernel, LinearMap.mem_ker]
      exact ⟨fun h f => LinearMap.congr_fun h f, fun h => LinearMap.ext h⟩
    rw [codim, ← hker, (LinearMap.quotKerEquivRange ev).rank_eq]
    refine (Submodule.rank_le _).trans ?_
    rw [← finrank_eq_rank, Subspace.dual_finrank_eq, finrank_eq_rank]
    exact h.le
  · obtain ⟨f, hf⟩ := Module.le_rank_iff.1 h.ge
    refine le_codim_of_le_ker ((ContinuousLinearMap.pi f : X →L[ℝ] (Fin m → ℝ)) : X →ₗ[ℝ] _)
      (pi_surjective hf) fun v hv => ?_
    ext i
    exact mem_commonKernel.1 hv (f i)

/-- Every body is invariant under translation by the common kernel of all continuous linear
functionals. -/
theorem IsBody.add_mem_of_mem_commonKernel {C : Set X} (hC : IsBody C) {c v : X} (hc : c ∈ C)
    (hv : v ∈ commonKernel X) : c + v ∈ C := by
  by_contra hy
  obtain ⟨i, hi⟩ := hC.interior_nonempty
  obtain ⟨s, hs0, hs1, -, -, hafter⟩ := last_exit hC.isClosed (interior_subset hi) hy
  set t := (s + 1) / 2 with ht
  have ht' := hafter t (by linarith) (by linarith)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.convex.interior isOpen_interior
    fun h => ht' (interior_subset h)
  have h1 := hf i hi
  have h2 : f c ≤ f (i + t • (c + v - i)) := by
    have hcl : c ∈ closure (interior C) := by
      rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.interior_nonempty]
      exact subset_closure hc
    exact closure_minimal (fun y hy => (hf y hy).le)
      (isClosed_le f.continuous continuous_const) hcl
  simp only [map_add, map_smul, map_sub, smul_eq_mul, mem_commonKernel.1 hv f, add_zero] at h1 h2
  have h3 : 0 < t * (f c - f i) := by linarith
  have h4 : 0 < f c - f i := (mul_pos_iff_of_pos_left (by linarith)).1 h3
  nlinarith

/-- **Theorem 1 (a), few functionals.** If `X` has at most `s` independent continuous linear
functionals, then the conjecture holds for `s` and `X`. -/
theorem atMostConjecture_of_functionalDim_le {s : ℕ} (h : functionalDim X ≤ s) :
    AtMostConjecture X s := by
  intro 𝒯 _ h𝒯 _ C hC
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (h.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨c, hc⟩ := (h𝒯.isBody C hC).interior_nonempty
  refine ⟨commonKernel X, by rw [codim_commonKernel hm, ← hm]; exact h, c, fun v hv => ?_⟩
  exact (h𝒯.isBody C hC).add_mem_of_mem_commonKernel (interior_subset hc) hv

/-- The number `min m (s (s + 1) / 2)` in Theorem 1 (b) is at least `s + 1`. -/
theorem succ_le_min {s : ℕ} (hs : 2 ≤ s) {m : Cardinal.{u}} (hm : (s : Cardinal) < m) :
    ((s + 1 : ℕ) : Cardinal) ≤ min m ((s * (s + 1) / 2 : ℕ) : Cardinal) := by
  refine le_min ?_ ?_
  · rw [Nat.cast_succ]
    exact Cardinal.natCast_add_one_le_iff.2 hm
  · have : s + 1 ≤ s * (s + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    exact_mod_cast this

/-- **Theorem 1 (b), the tiling.** Let `1 ≤ s` and let `m` (possibly infinite) be the dimension of
the space of continuous linear functionals on `X`. Then `X` has a countable tiling of order at most
`s` with a tile in which every flat has codimension at least `min m (s (s + 1) / 2)`. If `2 ≤ s` and
`s < m`, this number is at least `s + 1` by `succ_le_min`. -/
theorem exists_counterexample (X : Type u) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {s : ℕ} (hs : 1 ≤ s) :
    ∃ 𝒯 : Set (Set X), 𝒯.Countable ∧ IsTiling 𝒯 ∧ HasOrderAtMost 𝒯 s ∧
      ∃ C ∈ 𝒯, ∀ M : Submodule ℝ X, ContainsTranslate C M →
        min (functionalDim X) ((s * (s + 1) / 2 : ℕ) : Cardinal) ≤ codim M := by
  obtain ⟨j, hj⟩ := Cardinal.lt_aleph0.1
    ((min_le_right (functionalDim X) ((s * (s + 1) / 2 : ℕ) : Cardinal)).trans_lt
      Cardinal.natCast_lt_aleph0)
  have hj1 : (j : Cardinal) ≤ functionalDim X := hj ▸ min_le_left _ _
  have hj2 : j ≤ s * (s + 1) / 2 := by
    have : (j : Cardinal) ≤ ((s * (s + 1) / 2 : ℕ) : Cardinal) := hj ▸ min_le_right _ _
    exact_mod_cast this
  obtain ⟨f, hf⟩ := Module.le_rank_iff.1 hj1
  obtain ⟨𝒯, hc, h𝒯, ho, T, hT, hb⟩ := exists_tiling_bounded_tile hs j hj2
  let π : X →L[ℝ] (Fin j → ℝ) := ContinuousLinearMap.pi f
  have hπ : Function.Surjective π := pi_surjective hf
  have hopen : IsOpenMap π :=
    LinearMap.isOpenMap_of_finiteDimensional (π : X →ₗ[ℝ] (Fin j → ℝ)) hπ
  refine ⟨_, hc.image _, h𝒯.preimage π hπ hopen, ho.preimage (π : X →ₗ[ℝ] _) hπ, _, ⟨T, hT, rfl⟩,
    fun M hM => ?_⟩
  obtain ⟨x, hx⟩ := hM
  rw [hj]
  refine le_codim_of_le_ker (π : X →ₗ[ℝ] _) hπ fun v hv => ?_
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  by_contra hne
  have hpos : 0 < ‖π v‖ := norm_pos_iff.2 hne
  have h1 : ∀ t : ℝ, ‖π x + t • π v‖ ≤ R := fun t => by
    have := hR _ (hx (t • v) (M.smul_mem t hv))
    simpa using this
  have h2 := h1 ((2 * R + 1) / ‖π v‖)
  have h3 := h1 0
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h3
  rw [zero_smul, add_zero] at h3
  have h4 : ‖((2 * R + 1) / ‖π v‖) • π v‖ = 2 * R + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  have h5 := norm_le_norm_add_norm_sub' (((2 * R + 1) / ‖π v‖) • π v) (-π x)
  rw [norm_neg, sub_neg_eq_add, add_comm (_ • _) (π x)] at h5
  linarith

/-- **Theorem 1 (b).** If `2 ≤ s` and `X` has more than `s` independent continuous linear
functionals, then the conjecture fails for `s` and `X`. -/
theorem not_atMostConjecture {s : ℕ} (hs : 2 ≤ s) (hm : (s : Cardinal) < functionalDim X) :
    ¬ AtMostConjecture X s := by
  intro h
  obtain ⟨𝒯, hc, h𝒯, ho, C, hC, hflat⟩ := exists_counterexample X (by omega : 1 ≤ s)
  obtain ⟨M, hM, hCM⟩ := h 𝒯 hc h𝒯 ho C hC
  have h1 := (succ_le_min hs hm).trans ((hflat M hCM).trans hM)
  have h2 : s + 1 ≤ s := by exact_mod_cast h1
  omega

/-- **Theorem 1.** In a completely metrizable real topological vector space `X`, the "at most"
version of the conjecture holds for a number `s ≥ 1` if and only if `s = 1` or `X` has at most `s`
linearly independent continuous linear functionals. (The assumption `s ≤ dim X` of the paper is not
needed.) -/
theorem atMostConjecture_iff [IsCompletelyMetrizableSpace X] {s : ℕ} (hs : 1 ≤ s) :
    AtMostConjecture X s ↔ s = 1 ∨ functionalDim X ≤ s := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    exact not_atMostConjecture (by omega) hcon.2 h
  · rintro (rfl | h)
    · exact atMostConjecture_one
    · exact atMostConjecture_of_functionalDim_le h

/-- If the continuous linear functionals separate the points of `X`, then the conjecture fails for
every `s ≥ 2` with `s < dim X`. -/
theorem not_atMostConjecture_of_separating [SeparatingDual ℝ X] {s : ℕ} (hs : 2 ≤ s)
    (hd : (s : Cardinal) < Module.rank ℝ X) : ¬ AtMostConjecture X s := by
  refine not_atMostConjecture hs ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hcon.trans_lt Cardinal.natCast_lt_aleph0)
  have hbot : commonKernel X = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hne
    exact hf (mem_commonKernel.1 hv f)
  have h1 := codim_commonKernel hm
  rw [hbot, codim, (Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq] at h1
  rw [h1, ← hm] at hd
  exact absurd hd (not_lt.2 hcon)

end Functionals

/-- The conjecture fails for every `s ≥ 2` in `ℝ^d` with `d > s`. -/
theorem not_atMostConjecture_euclidean {s d : ℕ} (hs : 2 ≤ s) (hd : s < d) :
    ¬ AtMostConjecture (EuclideanSpace ℝ (Fin d)) s := by
  refine not_atMostConjecture_of_separating hs ?_
  rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hd

/-- The conjecture fails for every `s ≥ 2` in every infinite-dimensional Banach space. -/
theorem not_atMostConjecture_banach {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional ℝ X) {s : ℕ} (hs : 2 ≤ s) :
    ¬ AtMostConjecture X s := by
  refine not_atMostConjecture_of_separating hs ?_
  refine Cardinal.natCast_lt_aleph0.trans_le (not_lt.1 fun h => hX ?_)
  exact Module.rank_lt_aleph0_iff.1 h

/-- The printed conclusion, with codimension at least `s`, is trivially true if `s ≤ dim X`. -/
theorem printed_version_trivial {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {s : ℕ} (hs : (s : Cardinal) ≤ Module.rank ℝ X) {𝒯 : Set (Set X)} (h𝒯 : IsTiling 𝒯) {C : Set X}
    (hC : C ∈ 𝒯) : ∃ M : Submodule ℝ X, (s : Cardinal) ≤ codim M ∧ ContainsTranslate C M := by
  obtain ⟨x, hx⟩ := (h𝒯.isBody C hC).interior_nonempty
  refine ⟨⊥, ?_, x, fun v hv => ?_⟩
  · rwa [codim, (Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq]
  · rw [(Submodule.mem_bot ℝ).1 hv, add_zero]
    exact interior_subset hx

/-! ### The simplest example -/

/-- The tiling of the line by the intervals `[n, n + 1]`. -/
theorem isTiling_intervals : IsTiling (range fun n : ℤ => Icc (n : ℝ) (n + 1)) := by
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have h := (isTiling_unitCubes (a := 1)).preimage (e : ℝ →L[ℝ] (Fin 1 → ℝ)) e.surjective
    e.toHomeomorph.isOpenMap
  convert h using 1
  ext I
  have hpre : ∀ k : Fin 1 → ℤ, e ⁻¹' cube 0 k = Icc (k 0 : ℝ) (k 0 + 1) := by
    intro k
    ext x
    simp [cube, e, Pi.le_def]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨fun _ => n, rfl⟩, hpre _⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k 0, (hpre k).symm⟩

/-- **The example of Section 1.** The complement of the closed unit disc `G` in the plane is a union
of countably many closed squares `Q`. The columns `Q × ℝ` and the pieces `G × [n, n + 1]` form a
countable tiling of `ℝ² × ℝ` of order at most two, and the pieces `G × [n, n + 1]` are bounded. -/
theorem simplest_example :
    ∃ 𝒬 : Set (Set (Euc 2)), 𝒬.Countable ∧
      (∀ Q ∈ 𝒬, ∃ n k, Q = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' cube n k) ∧
      ⋃₀ 𝒬 = (Metric.closedBall 0 1)ᶜ ∧
      let 𝒮 := (fun Q => Q ×ˢ (univ : Set ℝ)) '' 𝒬 ∪
        range fun n : ℤ => Metric.closedBall (0 : Euc 2) 1 ×ˢ Icc (n : ℝ) (n + 1)
      𝒮.Countable ∧ IsTiling 𝒮 ∧ HasOrderAtMost 𝒮 2 ∧
        ∀ n : ℤ, Bornology.IsBounded (Metric.closedBall (0 : Euc 2) 1 ×ˢ Icc (n : ℝ) (n + 1)) := by
  have ho : HasOrderAtMost (range fun n : ℤ => Icc (n : ℝ) (n + 1)) 1 := fun C _ p _ => by
    simpa using suppDim_le_finrank C p
  obtain ⟨𝒬, h1, h2, h3, h4, h5, h6⟩ := exists_ball_tiling (d := 2) (t := 2) (countable_range _)
    isTiling_intervals ho le_rfl le_rfl
  rw [← range_comp] at h4 h5 h6
  exact ⟨𝒬, h1, h2, h3, h4, h5, h6,
    fun n => Metric.isBounded_closedBall.prod (Metric.isBounded_Icc _ _)⟩

/-! ### Tiles without lines -/

/-- `c(s)` in Remark 3 is the supremum of the numbers `j` in this set: some countable tiling of
`ℝ^j` of order at most `s` has a tile that contains no line. -/
def LineFreeDims (s : ℕ) : Set ℕ :=
  {j | ∃ 𝒯 : Set (Set (Fin j → ℝ)), 𝒯.Countable ∧ IsTiling 𝒯 ∧ HasOrderAtMost 𝒯 s ∧
    ∃ C ∈ 𝒯, ∀ x v : Fin j → ℝ, v ≠ 0 → ∃ t : ℝ, x + t • v ∉ C}

/-- The bound `c(s) ≥ s (s + 1) / 2`. -/
theorem triangular_mem_lineFreeDims {s : ℕ} (hs : 1 ≤ s) : s * (s + 1) / 2 ∈ LineFreeDims s := by
  obtain ⟨𝒯, hc, h𝒯, ho, C, hC, hb⟩ := exists_tiling_bounded_tile hs _ le_rfl
  refine ⟨𝒯, hc, h𝒯, ho, C, hC, fun x v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h3 := hR _ (hcon 0)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h3
  rw [zero_smul, add_zero] at h3
  have h2 := hR _ (hcon ((2 * R + 1) / ‖v‖))
  have h4 : ‖((2 * R + 1) / ‖v‖) • v‖ = 2 * R + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  have h5 := norm_le_norm_add_norm_sub' (((2 * R + 1) / ‖v‖) • v) (-x)
  rw [norm_neg, sub_neg_eq_add, add_comm (_ • _) x] at h5
  linarith

/-- The equality `c(1) = 1`. -/
theorem isGreatest_lineFreeDims_one : IsGreatest (LineFreeDims 1) 1 := by
  refine ⟨triangular_mem_lineFreeDims le_rfl, ?_⟩
  rintro j ⟨𝒯, hc, h𝒯, ho, C, hC, hline⟩
  obtain ⟨M, hM, x, hx⟩ := atMostConjecture_one 𝒯 hc h𝒯 ho C hC
  have hbot : M = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    by_contra hne
    obtain ⟨t, ht⟩ := hline x v hne
    exact ht (hx _ (M.smul_mem t hv))
  rw [hbot, codim, (Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq, rank_fin_fun] at hM
  exact_mod_cast hM

open Set Topology Module TopologicalSpace

universe w

/-- **Theorem 1 (b), as written.** If `2 ≤ s` and `X` has more than `s` independent continuous linear
functionals, then `j = min m (s (s + 1) / 2)` is at least `s + 1`, and `X` has a countable tiling of
order at most `s` with a tile in which every flat has codimension at least `j`. -/
theorem theorem_one_b (X : Type w) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {s : ℕ} (hs : 2 ≤ s)
    (hm : (s : Cardinal) < functionalDim X) :
    ((s + 1 : ℕ) : Cardinal) ≤ min (functionalDim X) ((s * (s + 1) / 2 : ℕ) : Cardinal) ∧
    ∃ 𝒯 : Set (Set X), 𝒯.Countable ∧ IsTiling 𝒯 ∧ HasOrderAtMost 𝒯 s ∧
      ∃ C ∈ 𝒯, ∀ M : Submodule ℝ X, ContainsTranslate C M →
        min (functionalDim X) ((s * (s + 1) / 2 : ℕ) : Cardinal) ≤ codim M :=
  ⟨succ_le_min hs hm, exists_counterexample X (by omega)⟩

/-- The order of a tiling is a condition on the boundary points of the tiles only, as in the
paper. -/
theorem hasOrderAtMost_iff_frontier {X : Type w} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {𝒯 : Set (Set X)} (h𝒯 : IsTiling 𝒯) {s : ℕ} :
    HasOrderAtMost 𝒯 s ↔ ∀ C ∈ 𝒯, ∀ p ∈ frontier C, suppDim C p ≤ s := by
  constructor
  · exact fun h C hC p hp => h C hC p ((h𝒯.isBody C hC).isClosed.frontier_subset hp)
  · intro h C hC p hp
    by_cases hi : p ∈ interior C
    · rw [suppDim, suppCone_of_mem_interior hi, Submodule.span_zero_singleton, rank_bot]
      exact zero_le
    · exact h C hC p ⟨subset_closure hp, hi⟩

/-- A bounded set contains only the trivial flats, the points. -/
theorem eq_bot_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Bornology.IsBounded C) {M : Submodule ℝ E} (hM : ContainsTranslate C M) : M = ⊥ := by
  obtain ⟨x, hx⟩ := hM
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  by_contra hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hne
  have h1 := hR _ (hx _ (M.smul_mem ((2 * R + 1) / ‖v‖) hv))
  have h3 : ‖x‖ ≤ R := by simpa using hR _ (hx 0 M.zero_mem)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h3
  have h4 : ‖((2 * R + 1) / ‖v‖) • v‖ = 2 * R + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
  have h5 := norm_le_norm_add_norm_sub' (((2 * R + 1) / ‖v‖) • v) (-x)
  rw [norm_neg, sub_neg_eq_add, add_comm (_ • _) x] at h5
  linarith

/-- In the example of Section 1 every flat in a piece `G × [n, n + 1]` has codimension three. -/
theorem codim_of_containsTranslate_disc_piece (n : ℤ) {M : Submodule ℝ (Euc 2 × ℝ)}
    (hM : ContainsTranslate (Metric.closedBall (0 : Euc 2) 1 ×ˢ Icc (n : ℝ) (n + 1)) M) :
    codim M = 3 := by
  have hb := eq_bot_of_isBounded (Metric.isBounded_closedBall.prod (Metric.isBounded_Icc _ _)) hM
  rw [hb, codim, (Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq, ← finrank_eq_rank,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  norm_num

/-- At every point of a closed ball of positive radius the supporting cone has dimension at most
one. -/
theorem suppDim_closedBall_radius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {c p : E} {r : ℝ} (hr : 0 < r) (hp : p ∈ Metric.closedBall c r) :
    suppDim (Metric.closedBall c r) p ≤ 1 := by
  have hq : r⁻¹ • (p - c) ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr, mul_one]
    simpa [dist_eq_norm] using hp
  have hsub : suppCone (Metric.closedBall c r) p ⊆
      suppCone (Metric.closedBall (0 : E) 1) (r⁻¹ • (p - c)) := by
    intro g hg y hy
    have hy' : ‖y‖ ≤ 1 := by simpa using hy
    have h := hg (c + r • y) (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le]
      nlinarith)
    rw [map_add, map_smul, smul_eq_mul] at h
    rw [map_smul, map_sub, smul_eq_mul, le_inv_mul_iff₀ hr]
    linarith
  exact (Submodule.rank_mono (Submodule.span_mono hsub)).trans (suppDim_closedBall hq)

/-- A check of the definitions: the unit cubes of the plane do not have order at most one. -/
theorem not_hasOrderAtMost_one_unitSquares : ¬ HasOrderAtMost (range (cube (a := 2) 0)) 1 := by
  intro h
  obtain ⟨M, hM, hC⟩ := atMostConjecture_one _ (countable_range _) isTiling_unitCubes h _ ⟨0, rfl⟩
  rw [eq_bot_of_isBounded (isBounded_cube 0 0) hC, codim,
    (Submodule.quotEquivOfEqBot ⊥ rfl).rank_eq, rank_fin_fun] at hM
  have : 2 ≤ 1 := by exact_mod_cast hM
  omega

end KleeTricotFlats
