import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Ansari's theorem

If the orbit of `x` under a continuous linear operator `T` of an infinite-dimensional Hausdorff
topological vector space over `ℝ` or `ℂ` is dense, then the orbit of `x` under every power `T ^ m`,
`m ≠ 0`, is dense. The proof first shows that `q(T)` has dense range for every non-zero polynomial
`q` (by passing to a quotient and excluding dense orbits in non-zero finite-dimensional spaces), and
then uses that the set of non-zero vectors `q(T) x` is connected.
-/

open Set Polynomial Topology

namespace WeaklyDisjointOperators

section FiniteDimensional

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]

/-- If a non-zero polynomial of degree `d` annihilates `A` and `v` has a dense orbit, then the first
`d` vectors of the orbit span the space. -/
theorem span_orbit_eq_top (A : V →ₗ[𝕜] V) {p : 𝕜[X]} (hp : p ≠ 0) (hA : aeval A p = 0) {v : V}
    (hv : Dense (range fun n : ℕ => (A ^ n) v)) :
    Submodule.span 𝕜 (range fun i : Fin p.natDegree => (A ^ (i : ℕ)) v) = ⊤ := by
  set S := Submodule.span 𝕜 (range fun i : Fin p.natDegree => (A ^ (i : ℕ)) v) with hS
  have hfin : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (finite_range _)
  have hcl : IsClosed (S : Set V) := S.closed_of_finiteDimensional
  have hsub : (range fun n : ℕ => (A ^ n) v) ⊆ S := by
    rintro _ ⟨n, rfl⟩
    have h1 : A ^ n = aeval A ((X : 𝕜[X]) ^ n % p) := by
      have h2 := congrArg (aeval A) (EuclideanDomain.div_add_mod ((X : 𝕜[X]) ^ n) p)
      simpa [hA] using h2.symm
    change (A ^ n) v ∈ S
    rw [h1]
    by_cases hr : (X : 𝕜[X]) ^ n % p = 0
    · simp [hr]
    · have hd : ((X : 𝕜[X]) ^ n % p).natDegree < p.natDegree :=
        natDegree_lt_natDegree hr (EuclideanDomain.mod_lt _ hp)
      rw [aeval_eq_sum_range' hd, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [LinearMap.smul_apply]
      exact S.smul_mem _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)
  rw [Submodule.eq_top_iff']
  intro w
  exact hcl.closure_subset_iff.2 hsub (hv w)

/-- A linear map of a non-zero finite-dimensional space has no dense orbit. -/
theorem not_dense_orbit_of_finiteDimensional [FiniteDimensional 𝕜 V] [Nontrivial V]
    (A : V →ₗ[𝕜] V) (v : V) : ¬ Dense (range fun n : ℕ => (A ^ n) v) := by
  intro hv
  have hspan := span_orbit_eq_top A A.charpoly_monic.ne_zero A.aeval_self_charpoly hv
  rw [A.charpoly_natDegree] at hspan
  set d := Module.finrank 𝕜 V with hd
  have hd0 : d ≠ 0 := Module.finrank_pos.ne'
  let b : Module.Basis (Fin d) 𝕜 V :=
    basisOfTopLeSpanOfCardEqFinrank _ hspan.ge (by simp [hd])
  have hb : ⇑b = fun i : Fin d => (A ^ (i : ℕ)) v := by simp [b]
  let g : V → 𝕜 := fun z => b.det fun i : Fin d => (A ^ (i : ℕ)) z
  have hgcont : Continuous g := by
    have : g = fun z => (Matrix.of fun i j : Fin d =>
        (LinearMap.comp (b.coord i) (A ^ (j : ℕ))) z).det := by
      funext z
      simp only [g, Module.Basis.det_apply]
      rfl
    rw [this]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact LinearMap.continuous_of_finiteDimensional (LinearMap.comp (b.coord i) (A ^ (j : ℕ)))
  have hgv : g v = 1 := by
    simp only [g]
    rw [← hb]
    exact b.det_self
  have hgA : ∀ z, g (A z) = LinearMap.det A * g z := by
    intro z
    simp only [g]
    rw [← b.det_comp]
    congr 1
    funext i
    simp only [Function.comp]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, (Commute.pow_self A i).eq]
  have hgn : ∀ n : ℕ, g ((A ^ n) v) = LinearMap.det A ^ n := by
    intro n
    induction n with
    | zero => simp [hgv]
    | succ n ih => rw [pow_succ', Module.End.mul_apply, hgA, ih, pow_succ']
  have hgc : ∀ c : 𝕜, g (c • v) = c ^ d := by
    intro c
    have := (b.det (R := 𝕜)).map_smul_univ (fun _ => c) fun i : Fin d => (A ^ (i : ℕ)) v
    simp only [g, map_smul]
    rw [this]
    have h1 : b.det (fun i : Fin d => (A ^ (i : ℕ)) v) = 1 := hgv
    simp [h1]
  have hclos : ∀ (C : Set 𝕜), IsClosed C → (∀ n : ℕ, LinearMap.det A ^ n ∈ C) →
      ∀ c : 𝕜, c ^ d ∈ C := by
    intro C hC h c
    have h1 : closure (range fun n : ℕ => (A ^ n) v) ⊆ g ⁻¹' C := by
      refine (hC.preimage hgcont).closure_subset_iff.2 ?_
      rintro _ ⟨n, rfl⟩
      simpa [hgn] using h n
    have := h1 (hv (c • v))
    simpa [hgc] using this
  rcases le_or_gt ‖LinearMap.det A‖ 1 with h | h
  · have := hclos {z | ‖z‖ ≤ 1} (isClosed_le continuous_norm continuous_const)
      (fun n => by simpa using pow_le_one₀ (norm_nonneg _) h) 2
    simp only [mem_ofPred_eq, norm_pow, RCLike.norm_ofNat] at this
    exact absurd this (not_le.2 (one_lt_pow₀ one_lt_two hd0))
  · have := hclos {z | 1 ≤ ‖z‖} (isClosed_le continuous_const continuous_norm)
      (fun n => by simpa using one_le_pow₀ h.le) 0
    simp [hd0] at this
    linarith

end FiniteDimensional

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

/-- If `T` has a dense orbit and `q ≠ 0`, then `q(T)` has dense range. -/
theorem denseRange_aeval (T : X →L[𝕜] X) {x : X} (hx : Dense (range fun n : ℕ => (T ^ n) x))
    {q : 𝕜[X]} (hq : q ≠ 0) : DenseRange (aeval T q) := by
  set Y : Submodule 𝕜 X := (LinearMap.range (aeval T q).toLinearMap).topologicalClosure with hY
  have hYcl : IsClosed (Y : Set X) := Submodule.isClosed_topologicalClosure _
  have hrange : ∀ z, aeval T q z ∈ Y := fun z =>
    Submodule.le_topologicalClosure _ ⟨z, rfl⟩
  have hTY : Y ≤ Y.comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (hYcl.preimage T.continuous)
    rintro _ ⟨z, rfl⟩
    have h1 : T (aeval T q z) = aeval T q (T z) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp]
      congr 1
      have := congrArg (aeval T) (mul_comm (Polynomial.X : 𝕜[X]) q)
      simpa using this
    change T (aeval T q z) ∈ Y
    rw [h1]
    exact hrange _
  let A : (X ⧸ Y) →ₗ[𝕜] (X ⧸ Y) := Y.mapQ Y T.toLinearMap hTY
  have hApow : ∀ (n : ℕ) (z : X), (A ^ n) (Y.mkQ z) = Y.mkQ ((T ^ n) z) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ, Module.End.mul_apply, pow_succ, mul_apply_eq_comp, ← ih]
      rfl
  have hAp : ∀ (r : 𝕜[X]) (z : X), aeval A r (Y.mkQ z) = Y.mkQ (aeval T r z) := by
    intro r z
    rw [aeval_eq_sum_range, aeval_eq_sum_range]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hApow]
    rw [_root_.sum_apply, map_sum]
    simp
  have hAq : aeval A q = 0 := by
    ext z
    rw [LinearMap.comp_apply, hAp]
    simpa using hrange z
  have : IsClosed (Y : Set X) := hYcl
  have hdense : Dense (range fun n : ℕ => (A ^ n) (Y.mkQ x)) := by
    have h1 : DenseRange (Y.mkQ : X → X ⧸ Y) := (Submodule.mkQ_surjective Y).denseRange
    have h2 := h1.dense_image continuous_quot_mk hx
    rw [← range_comp] at h2
    convert h2 using 3 with n
    exact hApow n x
  have : T2Space (X ⧸ Y) := by
    have := Submodule.t3_quotient_of_isClosed Y
    infer_instance
  have hspan := span_orbit_eq_top A hq hAq hdense
  have : FiniteDimensional 𝕜 (X ⧸ Y) := by
    refine Module.finite_def.2 ?_
    rw [← hspan]
    exact Submodule.fg_span (finite_range _)
  have htop : Y = ⊤ := by
    by_contra hne
    have : Nontrivial (X ⧸ Y) := Submodule.Quotient.nontrivial_iff.2 hne
    exact not_dense_orbit_of_finiteDimensional A _ hdense
  intro z
  have hz : z ∈ Y := htop ▸ Submodule.mem_top
  exact hz

/-- Non-zero polynomials in `T` map vectors with dense orbit to vectors with dense orbit. -/
theorem dense_orbit_aeval (T : X →L[𝕜] X) {x : X} (hx : Dense (range fun n : ℕ => (T ^ n) x))
    {q : 𝕜[X]} (hq : q ≠ 0) : Dense (range fun n : ℕ => (T ^ n) (aeval T q x)) := by
  have h2 := (denseRange_aeval T hx hq).dense_image (aeval T q).continuous hx
  rw [← range_comp] at h2
  convert h2 using 3 with n
  simp only [Function.comp]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp]
  congr 1
  have := congrArg (aeval T) (mul_comm ((Polynomial.X : 𝕜[X]) ^ n) q)
  simpa using this

theorem dense_orbit_pow_apply (T : X →L[𝕜] X) {x : X}
    (hx : Dense (range fun n : ℕ => (T ^ n) x)) (m : ℕ) :
    Dense (range fun n : ℕ => (T ^ n) ((T ^ m) x)) := by
  simpa using dense_orbit_aeval T hx (pow_ne_zero m (X_ne_zero (R := 𝕜)))

/-- A power of an operator with a dense orbit has dense range. -/
theorem denseRange_pow (T : X →L[𝕜] X) {x : X} (hx : Dense (range fun n : ℕ => (T ^ n) x)) (m : ℕ) :
    DenseRange (T ^ m) := by
  simpa using denseRange_aeval T hx (pow_ne_zero m (X_ne_zero (R := 𝕜)))

/-- The set of non-zero vectors `q(T) x` is preconnected. -/
theorem isPreconnected_polynomial_orbit [T2Space X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (T : X →L[𝕜] X) {x : X} (hx : Dense (range fun n : ℕ => (T ^ n) x)) :
    IsPreconnected {y : X | y ≠ 0 ∧ ∃ q : 𝕜[X], y = aeval T q x} := by
  let L : 𝕜[X] →ₗ[𝕜] X :=
    { toFun := fun q => aeval T q x
      map_add' := by simp
      map_smul' := by simp }
  let E : Submodule 𝕜 X := LinearMap.range L
  have hE : ¬ FiniteDimensional 𝕜 E := by
    intro h
    have hcl : IsClosed (E : Set X) := E.closed_of_finiteDimensional
    have hsub : (range fun n : ℕ => (T ^ n) x) ⊆ E := by
      rintro _ ⟨n, rfl⟩
      exact ⟨Polynomial.X ^ n, by simp [L]⟩
    have htop : E = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro w
      exact hcl.closure_subset_iff.2 hsub (hx w)
    rw [htop] at h
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := X)))
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hrank : 1 < Module.rank ℝ E := by
    by_contra h
    have h1 : Module.rank ℝ E < Cardinal.aleph0 := (not_lt.1 h).trans_lt Cardinal.one_lt_aleph0
    have : Module.Finite ℝ E := Module.rank_lt_aleph0_iff.1 h1
    exact hE (Module.Finite.of_restrictScalars_finite ℝ 𝕜 E)
  have hc := (isConnected_compl_singleton_of_one_lt_rank hrank (0 : E)).isPreconnected
  have := hc.image (Subtype.val : E → X) continuous_subtype_val.continuousOn
  convert this using 1
  ext y
  constructor
  · rintro ⟨hy, q, rfl⟩
    exact ⟨⟨aeval T q x, q, rfl⟩, fun h => hy (congrArg Subtype.val h), rfl⟩
  · rintro ⟨⟨y, q, rfl⟩, hy, rfl⟩
    exact ⟨fun h => hy (Subtype.ext h), q, rfl⟩

/-- The closure of the orbit of `y` under `T ^ p`. -/
private def orbCl (T : X →L[𝕜] X) (p : ℕ) (y : X) : Set X :=
  closure (range fun k : ℕ => (T ^ (p * k)) y)

omit [ContinuousSMul 𝕜 X] in
private theorem pow_pow_apply (T : X →L[𝕜] X) (a b : ℕ) (y : X) :
    (T ^ a) ((T ^ b) y) = (T ^ (a + b)) y := by
  rw [pow_add]; rfl

omit [ContinuousSMul 𝕜 X] in
private theorem pow_mem_orbCl (T : X →L[𝕜] X) (p : ℕ) (y : X) (k : ℕ) :
    (T ^ (p * k)) y ∈ orbCl T p y := subset_closure ⟨k, rfl⟩

omit [ContinuousSMul 𝕜 X] in
private theorem map_mem_orbCl (T : X →L[𝕜] X) (p : ℕ) {y z : X} (h : z ∈ orbCl T p y) (i : ℕ) :
    (T ^ i) z ∈ orbCl T p ((T ^ i) y) := by
  refine map_mem_closure (T ^ i).continuous h ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, by simp only [pow_pow_apply, add_comm]⟩

omit [ContinuousSMul 𝕜 X] in
private theorem orbCl_subset (T : X →L[𝕜] X) (p : ℕ) {y z : X} (h : z ∈ orbCl T p y) :
    orbCl T p z ⊆ orbCl T p y := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨k, rfl⟩
  refine closure_mono ?_ (map_mem_orbCl T p h (p * k))
  rintro _ ⟨l, rfl⟩
  exact ⟨l + k, by simp only [pow_pow_apply, mul_add]⟩

omit [ContinuousSMul 𝕜 X] in
private theorem exists_mem_orbCl (T : X →L[𝕜] X) {p : ℕ} (hp : 0 < p) {y : X}
    (hy : Dense (range fun n : ℕ => (T ^ n) y)) (w : X) :
    ∃ l < p, w ∈ orbCl T p ((T ^ l) y) := by
  have hcl : IsClosed (⋃ l ∈ Finset.range p, orbCl T p ((T ^ l) y)) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hsub : (range fun n : ℕ => (T ^ n) y) ⊆ ⋃ l ∈ Finset.range p, orbCl T p ((T ^ l) y) := by
    rintro _ ⟨n, rfl⟩
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt n hp))) ?_
    have := pow_mem_orbCl T p ((T ^ (n % p)) y) (n / p)
    rwa [pow_pow_apply, Nat.div_add_mod] at this
  have := hcl.closure_subset_iff.2 hsub (hy w)
  simpa using this

/-- Ansari's theorem for prime powers. -/
private theorem dense_orbit_pow_prime [T2Space X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (T : X →L[𝕜] X) {x : X} (hx : Dense (range fun n : ℕ => (T ^ n) x)) {p : ℕ} (hp : p.Prime) :
    Dense (range fun n : ℕ => ((T ^ p) ^ n) x) := by
  have hnt : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  have hne : ∀ {y : X}, Dense (range fun n : ℕ => (T ^ n) y) → y ≠ 0 := by
    rintro y hy rfl
    have h0 : (range fun n : ℕ => (T ^ n) (0 : X)) = {0} := by simp
    rw [h0] at hy
    obtain ⟨z, hz⟩ := exists_ne (0 : X)
    exact hz (by simpa using hy z)
  have key : ∃ j, 0 < j ∧ j < p ∧ (T ^ j) x ∈ orbCl T p x := by
    by_contra hcon
    push Not at hcon
    have back : ∀ a, 0 < a → a < p → x ∉ orbCl T p ((T ^ a) x) := by
      intro a ha hap h
      have h1 := map_mem_orbCl T p h (p - a)
      rw [pow_pow_apply, Nat.sub_add_cancel hap.le] at h1
      have h2 : (T ^ p) x ∈ orbCl T p x := by simpa using pow_mem_orbCl T p x 1
      exact hcon (p - a) (by omega) (by omega) (orbCl_subset T p h2 h1)
    have hpre := isPreconnected_polynomial_orbit hinf T hx
    rw [isPreconnected_iff_subset_of_disjoint_closed] at hpre
    have hxM : x ∈ {y : X | y ≠ 0 ∧ ∃ q : 𝕜[X], y = aeval T q x} := ⟨hne hx, 1, by simp⟩
    have hTxM : (T ^ 1) x ∈ {y : X | y ≠ 0 ∧ ∃ q : 𝕜[X], y = aeval T q x} :=
      ⟨hne (dense_orbit_pow_apply T hx 1), Polynomial.X, by simp⟩
    have hself : ∀ y, y ∈ orbCl T p y := fun y => by simpa using pow_mem_orbCl T p y 0
    have hdisj : ∀ y ∈ {y : X | y ≠ 0 ∧ ∃ q : 𝕜[X], y = aeval T q x}, y ∈ orbCl T p x →
        ∀ j, 0 < j → j < p → y ∉ orbCl T p ((T ^ j) x) := by
      rintro y ⟨hy0, q, rfl⟩ h0 j hj hjp h1
      have hq : q ≠ 0 := by rintro rfl; simp at hy0
      obtain ⟨l, hl, hxl⟩ := exists_mem_orbCl T hp.pos (dense_orbit_aeval T hx hq) x
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · exact back j hj hjp (orbCl_subset T p h1 (by simpa using hxl))
      · exact back l hl0 hl (orbCl_subset T p (map_mem_orbCl T p h0 l) hxl)
    have hclV : IsClosed (⋃ j ∈ Finset.Ico 1 p, orbCl T p ((T ^ j) x)) :=
      isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hT1 : (T ^ 1) x ∈ ⋃ j ∈ Finset.Ico 1 p, orbCl T p ((T ^ j) x) :=
      mem_biUnion (Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨le_rfl, hp.one_lt⟩)) (hself _)
    have hinter : ∀ y ∈ {y : X | y ≠ 0 ∧ ∃ q : 𝕜[X], y = aeval T q x}, y ∈ orbCl T p x →
        y ∉ ⋃ j ∈ Finset.Ico 1 p, orbCl T p ((T ^ j) x) := by
      intro y hy h0 h1
      simp only [mem_iUnion, Finset.mem_Ico] at h1
      obtain ⟨j, hj, h1⟩ := h1
      exact hdisj y hy h0 j hj.1 hj.2 h1
    have hcover : {y : X | y ≠ 0 ∧ ∃ q : 𝕜[X], y = aeval T q x} ⊆
        orbCl T p x ∪ ⋃ j ∈ Finset.Ico 1 p, orbCl T p ((T ^ j) x) := by
      intro y _
      obtain ⟨l, hl, hyl⟩ := exists_mem_orbCl T hp.pos hx y
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · exact Or.inl (by simpa using hyl)
      · exact Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hl0, hl⟩)) hyl)
    have hempty : {y : X | y ≠ 0 ∧ ∃ q : 𝕜[X], y = aeval T q x} ∩
        (orbCl T p x ∩ ⋃ j ∈ Finset.Ico 1 p, orbCl T p ((T ^ j) x)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨hy, h0, h1⟩
      exact hinter y hy h0 h1
    rcases hpre _ _ isClosed_closure hclV hcover hempty with h | h
    · exact hinter _ hTxM (h hTxM) hT1
    · exact hinter _ hxM (hself x) (h hxM)
  obtain ⟨j, hj0, hjp, hj⟩ := key
  have hmul : ∀ i : ℕ, (T ^ (i * j)) x ∈ orbCl T p x := by
    intro i
    induction i with
    | zero => simpa using pow_mem_orbCl T p x 0
    | succ i ih =>
      have := orbCl_subset T p hj (map_mem_orbCl T p ih j)
      rwa [pow_pow_apply, show j + i * j = (i + 1) * j by ring] at this
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, j * i₀ ≡ 1 [MOD p] := by
    have hc : Nat.Coprime j p :=
      (Nat.coprime_of_lt_prime hj0.ne' hjp hp).symm
    obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp.one_lt
    exact ⟨m, by rw [Nat.ModEq, hm.2, Nat.mod_eq_of_lt hp.one_lt]⟩
  have hall : ∀ w, w ∈ orbCl T p x := by
    intro w
    obtain ⟨l, hl, hw⟩ := exists_mem_orbCl T hp.pos (dense_orbit_pow_apply T hx (p * p)) w
    refine orbCl_subset T p ?_ hw
    rw [pow_pow_apply]
    have hi : (l * i₀ % p) * j ≡ l [MOD p] := by
      calc (l * i₀ % p) * j ≡ l * i₀ * j [MOD p] := (Nat.mod_modEq _ _).mul_right _
        _ = l * (j * i₀) := by ring
        _ ≡ l * 1 [MOD p] := hi₀.mul_left _
        _ = l := mul_one l
    have hlt : (l * i₀ % p) * j ≤ p * p := Nat.mul_le_mul (Nat.mod_lt _ hp.pos).le hjp.le
    have hcong : (l * i₀ % p) * j ≡ l + p * p [MOD p] := by
      simpa [Nat.ModEq] using hi
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (hlt.trans (Nat.le_add_left _ _))).1 hcong
    have hsum : l + p * p = p * k + (l * i₀ % p) * j := by omega
    rw [hsum, ← pow_pow_apply]
    exact orbCl_subset T p (hmul _) (pow_mem_orbCl T p _ k)
  intro w
  have := hall w
  simpa [orbCl, pow_mul] using this

/-- **Ansari's theorem**: a vector with dense orbit under `T` has dense orbit under `T ^ m` for
every `m ≠ 0`. -/
theorem ansari [T2Space X] (hinf : ¬ FiniteDimensional 𝕜 X) (T : X →L[𝕜] X) {x : X}
    (hx : Dense (range fun n : ℕ => (T ^ n) x)) {m : ℕ} (hm : m ≠ 0) :
    Dense (range fun n : ℕ => ((T ^ m) ^ n) x) := by
  induction m using induction_on_primes with
  | zero => exact absurd rfl hm
  | one => simpa using hx
  | prime_mul p a hp ih =>
    have := dense_orbit_pow_prime hinf (T ^ a) (ih (right_ne_zero_of_mul hm)) hp
    rwa [← pow_mul, mul_comm] at this

end WeaklyDisjointOperators
