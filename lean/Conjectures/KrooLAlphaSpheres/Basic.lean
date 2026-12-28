import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform limits of sums of two homogeneous polynomials

For a set `K` in `ℝ ^ d`, `limitClass K` is the set of uniform limits on `K` of sums `g n + h n` as
`n → ∞`, where `g n` and `h n` are real homogeneous polynomials of degrees `n` and `n + 1`, and
`commonZeros K` is the set of common zeros in `K` of these limits.

If `K` is compact, then the limits form a closed ideal of the algebra of continuous functions. So
they are exactly the continuous functions on `K` that vanish on `commonZeros K`
(`mem_limitClass_iff_of_isCompact`). For the boundaries of star-like domains this is a theorem of
Kroó.
-/

open Filter Topology Set MvPolynomial

namespace KrooLAlphaSpheres

variable {d : ℕ}

/-- The functions on `K` that are uniform limits of sums `g n + h n` as `n → ∞`, where `g n` and
`h n` are real homogeneous polynomials in `d` variables of degrees `n` and `n + 1`. -/
def limitClass (K : Set (Fin d → ℝ)) : Set (K → ℝ) :=
  {f | ∃ g h : ℕ → MvPolynomial (Fin d) ℝ,
    (∀ n, (g n).IsHomogeneous n) ∧ (∀ n, (h n).IsHomogeneous (n + 1)) ∧
    TendstoUniformly (fun (n : ℕ) (x : K) ↦ eval (x : Fin d → ℝ) (g n) + eval (x : Fin d → ℝ) (h n))
      f atTop}

/-- The points of `K` at which every function in `limitClass K` vanishes. -/
def commonZeros (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∃ hx : x ∈ K, ∀ f ∈ limitClass K, f ⟨x, hx⟩ = 0}

/-- The restriction of a polynomial to `K`, as a continuous function. -/
noncomputable def restrict (K : Set (Fin d → ℝ)) (p : MvPolynomial (Fin d) ℝ) : C(K, ℝ) :=
  ⟨fun x ↦ eval (x : Fin d → ℝ) p, (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩

@[simp] lemma restrict_apply (K : Set (Fin d → ℝ)) (p : MvPolynomial (Fin d) ℝ) (x : K) :
    restrict K p x = eval (x : Fin d → ℝ) p := rfl

lemma continuous_of_mem_limitClass {K : Set (Fin d → ℝ)} {f : K → ℝ} (hf : f ∈ limitClass K) :
    Continuous f := by
  obtain ⟨g, h, -, -, hu⟩ := hf
  exact hu.continuous (Frequently.of_forall fun n ↦
    (restrict K (g n)).continuous.add (restrict K (h n)).continuous)

/-- The restrictions to `K` of the sums of homogeneous polynomials of degrees `n` and `n + 1`. -/
def pairSet (K : Set (Fin d → ℝ)) (n : ℕ) : Set C(K, ℝ) :=
  {u | ∃ g h : MvPolynomial (Fin d) ℝ, g.IsHomogeneous n ∧ h.IsHomogeneous (n + 1) ∧
    u = restrict K g + restrict K h}

lemma mem_limitClass_iff_exists_seq {K : Set (Fin d → ℝ)} [CompactSpace K] (f : C(K, ℝ)) :
    ⇑f ∈ limitClass K ↔ ∃ u : ℕ → C(K, ℝ), (∀ n, u n ∈ pairSet K n) ∧ Tendsto u atTop (𝓝 f) := by
  constructor
  · rintro ⟨g, h, hg, hh, hu⟩
    refine ⟨fun n ↦ restrict K (g n) + restrict K (h n), fun n ↦ ⟨g n, h n, hg n, hh n, rfl⟩, ?_⟩
    exact ContinuousMap.tendsto_iff_tendstoUniformly.2 hu
  · rintro ⟨u, hu, hlim⟩
    choose g h hg hh hgh using hu
    refine ⟨g, h, hg, hh, ?_⟩
    have h1 : (fun (n : ℕ) (x : K) ↦ eval (x : Fin d → ℝ) (g n) + eval (x : Fin d → ℝ) (h n)) =
        fun n ↦ ⇑(u n) := by
      funext n x
      simp [hgh n]
    rw [h1]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1 hlim

lemma zero_mem_pairSet (K : Set (Fin d → ℝ)) (n : ℕ) : (0 : C(K, ℝ)) ∈ pairSet K n :=
  ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by ext; simp⟩

/-- A continuous function is a limit if and only if it is close to `pairSet K n` for large `n`. -/
lemma mem_limitClass_iff_forall_eventually {K : Set (Fin d → ℝ)} [CompactSpace K] (f : C(K, ℝ)) :
    ⇑f ∈ limitClass K ↔ ∀ ε > 0, ∀ᶠ n in atTop, ∃ u ∈ pairSet K n, dist f u < ε := by
  rw [mem_limitClass_iff_exists_seq]
  constructor
  · rintro ⟨u, hu, hlim⟩ ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn
    exact ⟨u n, hu n, by rwa [dist_comm]⟩
  · intro h
    have hne : ∀ n, (pairSet K n).Nonempty := fun n ↦ ⟨0, zero_mem_pairSet K n⟩
    have h1 : ∀ n : ℕ, ∃ u ∈ pairSet K n, dist f u < Metric.infDist f (pairSet K n) + 1 / (n + 1) :=
      fun n ↦ (Metric.infDist_lt_iff (hne n)).1 (lt_add_of_pos_right _ (by positivity))
    choose u hu hdist using h1
    refine ⟨u, hu, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [h (ε / 2) (half_pos hε), h2.eventually_lt_const (half_pos hε)] with n hn hn2
    obtain ⟨w, hw, hfw⟩ := hn
    have := Metric.infDist_le_dist_of_mem (x := f) hw
    rw [dist_comm]
    linarith [hdist n]

lemma isClosed_limitClass (K : Set (Fin d → ℝ)) [CompactSpace K] :
    IsClosed {f : C(K, ℝ) | ⇑f ∈ limitClass K} := by
  refine isClosed_of_closure_subset fun f hf ↦ ?_
  rw [mem_ofPred_eq, mem_limitClass_iff_forall_eventually]
  intro ε hε
  obtain ⟨f', hf', hd⟩ := Metric.mem_closure_iff.1 hf (ε / 2) (half_pos hε)
  filter_upwards [(mem_limitClass_iff_forall_eventually f').1 hf' (ε / 2) (half_pos hε)]
    with n ⟨u, hu, hun⟩
  exact ⟨u, hu, (dist_triangle _ _ _).trans_lt (by linarith)⟩

lemma add_mem_limitClass {K : Set (Fin d → ℝ)} [CompactSpace K] {f f' : C(K, ℝ)}
    (hf : ⇑f ∈ limitClass K) (hf' : ⇑f' ∈ limitClass K) : ⇑(f + f') ∈ limitClass K := by
  rw [mem_limitClass_iff_exists_seq] at *
  obtain ⟨u, hu, hlim⟩ := hf
  obtain ⟨u', hu', hlim'⟩ := hf'
  refine ⟨fun n ↦ u n + u' n, fun n ↦ ?_, hlim.add hlim'⟩
  obtain ⟨g, h, hg, hh, e⟩ := hu n
  obtain ⟨g', h', hg', hh', e'⟩ := hu' n
  refine ⟨g + g', h + h', hg.add hg', hh.add hh', ?_⟩
  ext x
  simp only [e, e', ContinuousMap.add_apply, restrict_apply, map_add]
  ring

lemma const_mul_mem_limitClass {K : Set (Fin d → ℝ)} [CompactSpace K] {f : C(K, ℝ)}
    (r : ℝ) (hf : ⇑f ∈ limitClass K) : ⇑(ContinuousMap.const K r * f) ∈ limitClass K := by
  rw [mem_limitClass_iff_exists_seq] at *
  obtain ⟨u, hu, hlim⟩ := hf
  refine ⟨fun n ↦ ContinuousMap.const K r * u n, fun n ↦ ?_, hlim.const_mul _⟩
  obtain ⟨g, h, hg, hh, e⟩ := hu n
  refine ⟨C r * g, C r * h, by simpa using (isHomogeneous_C _ r).mul hg,
    by simpa using (isHomogeneous_C _ r).mul hh, ?_⟩
  ext x
  simp only [e, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply,
    restrict_apply, map_mul, eval_C]
  ring

lemma coord_mul_mem_limitClass {K : Set (Fin d → ℝ)} [CompactSpace K] {f : C(K, ℝ)}
    (i : Fin d) (hf : ⇑f ∈ limitClass K) : ⇑(restrict K (X i) * f) ∈ limitClass K := by
  rw [mem_limitClass_iff_exists_seq] at *
  obtain ⟨u, hu, hlim⟩ := hf
  refine ⟨fun n ↦ Nat.casesOn n 0 fun k ↦ restrict K (X i) * u k, fun n ↦ ?_, ?_⟩
  · cases n with
    | zero => exact zero_mem_pairSet K 0
    | succ k =>
      obtain ⟨g, h, hg, hh, e⟩ := hu k
      refine ⟨X i * g, X i * h, ?_, ?_, ?_⟩
      · simpa [add_comm] using (isHomogeneous_X ℝ i).mul hg
      · have := (isHomogeneous_X ℝ i).mul hh
        rwa [show 1 + (k + 1) = k + 1 + 1 by ring] at this
      · ext x
        simp only [e, ContinuousMap.add_apply, ContinuousMap.mul_apply, restrict_apply, map_mul]
        ring
  · exact (tendsto_add_atTop_iff_nat 1).1 (hlim.const_mul (restrict K (X i)))

/-- The continuous functions that map `limitClass K` to itself by multiplication. -/
def multiplierAlgebra (K : Set (Fin d → ℝ)) [CompactSpace K] : Subalgebra ℝ C(K, ℝ) where
  carrier := {c | ∀ f : C(K, ℝ), ⇑f ∈ limitClass K → ⇑(c * f) ∈ limitClass K}
  mul_mem' := fun {a b} ha hb f hf ↦ by rw [mul_assoc]; exact ha _ (hb f hf)
  add_mem' := fun {a b} ha hb f hf ↦ by
    rw [add_mul]; exact add_mem_limitClass (ha f hf) (hb f hf)
  algebraMap_mem' := fun r f hf ↦ const_mul_mem_limitClass r hf

lemma multiplierAlgebra_eq_top (K : Set (Fin d → ℝ)) [CompactSpace K] :
    multiplierAlgebra K = ⊤ := by
  have h1 : (multiplierAlgebra K).topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, (x : Fin d → ℝ) i ≠ (y : Fin d → ℝ) i := by
      by_contra hcon
      push Not at hcon
      exact hxy (Subtype.ext (funext hcon))
    exact ⟨_, ⟨restrict K (X i), fun f hf ↦ coord_mul_mem_limitClass i hf, rfl⟩, by simpa using hi⟩
  have h2 : IsClosed (multiplierAlgebra K : Set C(K, ℝ)) := by
    have : (multiplierAlgebra K : Set C(K, ℝ)) =
        ⋂ (f : C(K, ℝ)) (_ : ⇑f ∈ limitClass K), {c | ⇑(c * f) ∈ limitClass K} := by
      ext c; simp [multiplierAlgebra]
    rw [this]
    exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      (isClosed_limitClass K).preimage (continuous_mul_const f)
  rw [← h1]
  exact (SetLike.ext' (by rw [Subalgebra.topologicalClosure_coe, h2.closure_eq])).symm

/-- The limits form an ideal of the algebra of continuous functions on `K`. -/
def limitIdeal (K : Set (Fin d → ℝ)) [CompactSpace K] : Ideal C(K, ℝ) where
  carrier := {f | ⇑f ∈ limitClass K}
  add_mem' := add_mem_limitClass
  zero_mem' := (mem_limitClass_iff_exists_seq 0).2
    ⟨fun _ ↦ 0, zero_mem_pairSet K, tendsto_const_nhds⟩
  smul_mem' := fun c f hf ↦ by
    have : c ∈ multiplierAlgebra K := by rw [multiplierAlgebra_eq_top]; trivial
    exact this f hf

/-- Kroó's description of the limits, for an arbitrary compact set `K`: they are the continuous
functions on `K` that vanish at the common zeros of all limits. -/
theorem mem_limitClass_iff_of_isCompact {K : Set (Fin d → ℝ)} (hK : IsCompact K) (f : K → ℝ) :
    f ∈ limitClass K ↔ Continuous f ∧ ∀ x : K, (x : Fin d → ℝ) ∈ commonZeros K → f x = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine ⟨fun hf ↦ ⟨continuous_of_mem_limitClass hf, fun x ⟨_, hx⟩ ↦ hx f hf⟩, fun ⟨hc, hz⟩ ↦ ?_⟩
  have h1 : (⟨f, hc⟩ : C(K, ℝ)) ∈ ContinuousMap.idealOfSet ℝ
      (ContinuousMap.setOfIdeal (limitIdeal K)) := by
    rw [ContinuousMap.mem_idealOfSet]
    intro x hx
    refine hz x ⟨x.2, fun f' hf' ↦ ?_⟩
    have := ContinuousMap.notMem_setOfIdeal.1 (Set.mem_compl_iff _ _ |>.1 hx)
    exact this (f := ⟨f', continuous_of_mem_limitClass hf'⟩) hf'
  rw [ContinuousMap.idealOfSet_ofIdeal_eq_closure,
    Ideal.closure_eq_of_isClosed _ (isClosed_limitClass K)] at h1
  exact h1

end KrooLAlphaSpheres
