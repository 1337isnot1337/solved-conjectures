import Conjectures.VolterraValues.Potential
import Conjectures.VolterraValues.Operators
import Conjectures.VolterraValues.Spectral
import Conjectures.VolterraValues.General
import Conjectures.VolterraValues.Elementary
import Conjectures.VolterraValues.Multi

/-!
# Where a holomorphic family of compact operators is quasinilpotent

The statements of `results/volterra-values/PROOF.md`. The conditions (a), (b) and (c) of Theorem 1
are `CondA`, `CondB` and `CondC`. The parameter space is an open set of a finite dimensional
complex space `E`, for example of `ℂ^d`.

* (a) ⇒ (b) ⇒ (c) is proved for every open set (`condA_condB`, `condB_condC`).
* (c) ⇒ (a) is proved for plane domains without any hypothesis (`theorem1_plane`). For pseudoconvex
  sets of several parameters it is proved from three published theorems of several complex
  variables, which are the explicit hypotheses `HullTheorem`, `OkaWeil` and `CousinOne`
  (`theorem1_of`, `corollary3_of`). The addendum on operators of rank one is `plane_rank_one` and
  `condC_rank_one_of`.
* Corollaries 2 and 4, the answers to the questions of White and of Baribeau and Ransford
  (Problems F and G), the counterexample in Corollary 3 and Section 6 have no such hypothesis.
-/

open Set Metric Filter Topology

namespace VolterraValues

section Conditions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Condition (a) of Theorem 1: there is a holomorphic `F` on `D × ℂ` with `F (z, 0) = 1` such that
`P` is the set of all `z` for which `F (z, ·)` has no zeros. -/
def CondA (D P : Set E) : Prop :=
  ∃ F : E × ℂ → ℂ, DifferentiableOn ℂ F (D ×ˢ univ) ∧ (∀ z ∈ D, F (z, 0) = 1) ∧
    P = {z | z ∈ D ∧ ∀ u, F (z, u) ≠ 0}

/-- Condition (b) of Theorem 1: there is a holomorphic `T` on `D` whose values are compact operators
on `ℓ²` such that `P` is the set of all `z` for which `T z` is a Volterra operator. -/
def CondB (D P : Set E) : Prop :=
  ∃ T : E → Ell2 →L[ℂ] Ell2, IsHolCompact T D ∧ P = {z | z ∈ D ∧ IsVolterra (T z)}

/-- Condition (c) of Theorem 1: `P` is closed in `D` and is the set where a plurisubharmonic
function on `D` that is not identically `-∞` is equal to `-∞`. -/
def CondC (D P : Set E) : Prop :=
  (∃ C, IsClosed C ∧ P = D ∩ C) ∧
    ∃ v : E → EReal, PSH v D ∧ (∃ z ∈ D, v z ≠ ⊥) ∧ P = {z | z ∈ D ∧ v z = ⊥}

variable {D P : Set E}

omit [NormedSpace ℂ E] in
lemma relClosed_iff (hD : IsOpen D) (hPD : P ⊆ D) :
    (∃ C, IsClosed C ∧ P = D ∩ C) ↔ IsOpen (D \ P) := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [sdiff_self_inter]
    exact hD.sdiff hC
  · exact fun h => ⟨(D \ P)ᶜ, h.isClosed_compl, by
      ext z
      constructor
      · exact fun hz => ⟨hPD hz, fun h' => h'.2 hz⟩
      · exact fun hz => by_contra fun h' => hz.2 ⟨hz.1, h'⟩⟩

lemma CondA.subset (h : CondA D P) : P ⊆ D := by
  obtain ⟨F, -, -, rfl⟩ := h; exact fun z hz => hz.1

lemma CondB.subset (h : CondB D P) : P ⊆ D := by
  obtain ⟨T, -, rfl⟩ := h; exact fun z hz => hz.1

lemma CondC.subset (h : CondC D P) : P ⊆ D := by
  obtain ⟨⟨C, -, rfl⟩, -⟩ := h; exact inter_subset_left

/-- **(a) ⇒ (b), with the addendum about the rank.** The operator `S` is a fixed compact weighted
shift with positive weights and spectrum `{0}`, and `T z - S` has rank at most one for all `z`. The
spectrum of `T z` is given by formula (1) of the written proof. -/
theorem exists_rank_one_family [FiniteDimensional ℂ E] (hD : IsOpen D) {F : E × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (D ×ˢ univ)) (hF0 : ∀ z ∈ D, F (z, 0) = 1) :
    ∃ (a : ℕ → ℝ) (ha : ∃ C, ∀ k, |a k| ≤ C) (T : E → Ell2 →L[ℂ] Ell2),
      (∀ k, 0 < a k) ∧ IsVolterra (wshift a ha) ∧ IsHolCompact T D ∧
      (∀ z, LinearMap.rank ((T z - wshift a ha : Ell2 →L[ℂ] Ell2) : Ell2 →ₗ[ℂ] Ell2) ≤ 1) ∧
      (∀ z ∈ D, spectrum ℂ (T z) = {0} ∪ {w | ∃ u, F (z, u) = 0 ∧ w = u⁻¹}) ∧
      {z | z ∈ D ∧ IsVolterra (T z)} = {z | z ∈ D ∧ ∀ u, F (z, u) ≠ 0} := by
  obtain ⟨a, ha, T, h1, h2, h3, h4, h5⟩ := exists_operator hD ⟨hF, hF0⟩
  refine ⟨a, ha, T, h1, ⟨isCompactOperator_wshift ha h2, spectrum_wshift ha h2⟩, h3, fun z => ?_, h5,
    ?_⟩
  · obtain ⟨φ, hφ⟩ := h4 z
    rw [hφ]
    have h : LinearMap.range ((φ.smulRight (basisVec 0) : Ell2 →L[ℂ] Ell2) : Ell2 →ₗ[ℂ] Ell2) ≤
        Submodule.span ℂ {basisVec 0} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact (Submodule.rank_mono h).trans ((rank_span_le _).trans (by simp))
  · ext z
    refine and_congr_right fun hz => ?_
    rw [← spectrum_eq_singleton_iff (hF0 z hz), ← h5 z hz]
    exact ⟨fun h => h.2, fun h => ⟨h3.2 z hz, h⟩⟩

/-- **(a) ⇒ (b) of Theorem 1.** -/
theorem condA_condB [FiniteDimensional ℂ E] (hD : IsOpen D) (h : CondA D P) : CondB D P := by
  obtain ⟨F, hF, hF0, rfl⟩ := h
  obtain ⟨a, ha, T, -, -, hT, -, -, hP⟩ := exists_rank_one_family hD hF hF0
  exact ⟨T, hT, hP.symm⟩

/-- **(b) ⇒ (c) of Theorem 1.** -/
theorem condB_condC (hD : IsOpen D) (hne : P ≠ D) (h : CondB D P) : CondC D P := by
  have hPD := h.subset
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨h1, v, hv, hP⟩ := volterra_values_psh hD hT
  refine ⟨(relClosed_iff hD hPD).2 h1, v, hv, ?_, hP⟩
  by_contra hcon
  push Not at hcon
  exact hne (hP.trans (Subset.antisymm (fun z hz => hz.1) fun z hz => ⟨hz, hcon z hz⟩))

/-- (c) ⇒ (a) and the addendum about the number of zeros, from the three published theorems. -/
theorem condC_infinite_zeros_of (hull : HullTheorem) (oka : OkaWeil) (cousin : CousinOne)
    [FiniteDimensional ℂ E] (hD : IsPseudoconvex D) (h : CondC D P) :
    ∃ F : E × ℂ → ℂ, DifferentiableOn ℂ F (D ×ˢ univ) ∧ (∀ z ∈ D, F (z, 0) = 1) ∧
      (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧ ∀ z ∈ D \ P, {u | F (z, u) = 0}.Infinite := by
  have hPD := h.subset
  obtain ⟨hcl, v, hv, -, hP⟩ := h
  obtain ⟨F, hF, h1, h2⟩ := exists_function_of hull oka cousin hD hPD
    ((relClosed_iff hD.1 hPD).1 hcl) hv hP
  exact ⟨F, hF.1, hF.2, h1, h2⟩

lemma condA_of_infinite_zeros (hPD : P ⊆ D) {F : E × ℂ → ℂ} (hF : DifferentiableOn ℂ F (D ×ˢ univ))
    (hF0 : ∀ z ∈ D, F (z, 0) = 1) (h1 : ∀ z ∈ P, ∀ u, F (z, u) ≠ 0)
    (h2 : ∀ z ∈ D \ P, {u | F (z, u) = 0}.Infinite) : CondA D P := by
  refine ⟨F, hF, hF0, Subset.antisymm (fun z hz => ⟨hPD hz, h1 z hz⟩) fun z hz => ?_⟩
  by_contra hzP
  obtain ⟨u, hu⟩ := (h2 z ⟨hz.1, hzP⟩).nonempty
  exact hz.2 u hu

/-- **Theorem 1**, with the implication (c) ⇒ (a) from the three published theorems `HullTheorem`,
`OkaWeil` and `CousinOne`. The set `D` need not be connected. -/
theorem theorem1_of (hull : HullTheorem) (oka : OkaWeil) (cousin : CousinOne) {d : ℕ}
    {D P : Set (Fin d → ℂ)} (hD : IsPseudoconvex D) (hne : P ≠ D) :
    [CondA D P, CondB D P, CondC D P].TFAE := by
  tfae_have 1 → 2 := condA_condB hD.1
  tfae_have 2 → 3 := condB_condC hD.1 hne
  tfae_have 3 → 1 := fun h => by
    obtain ⟨F, hF, hF0, h1, h2⟩ := condC_infinite_zeros_of hull oka cousin hD h
    exact condA_of_infinite_zeros h.subset hF hF0 h1 h2
  tfae_finish

/-- **Remark 4.** Let `f` be holomorphic on `D × ℂ`, without a normalisation, and let no `f (w, ·)`
be identically zero. The set `P` of all `w` for which `f (w, ·)` has no zeros is closed in `D`, and
near every point of `D` it is the set where a plurisubharmonic function is `-∞`. -/
theorem remark4 [FiniteDimensional ℂ E] (hD : IsOpen D) {f : E × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (D ×ˢ univ)) (h0 : ∀ w ∈ D, ∃ u, f (w, u) ≠ 0) :
    IsOpen (D \ {w | w ∈ D ∧ ∀ u, f (w, u) ≠ 0}) ∧
    ∀ w₀ ∈ D, ∃ ε > 0, ball w₀ ε ⊆ D ∧ ∃ v : E → EReal, PSH v (ball w₀ ε) ∧
      ∀ w ∈ ball w₀ ε, (∀ u, f (w, u) ≠ 0) ↔ v w = ⊥ := by
  have hloc : ∀ w₀ ∈ D, ∃ ε > 0, ball w₀ ε ⊆ D ∧
      IsOpen (ball w₀ ε \ {w | w ∈ ball w₀ ε ∧ ∀ u, f (w, u) ≠ 0}) ∧
      ∃ v : E → EReal, PSH v (ball w₀ ε) ∧
        ∀ w ∈ ball w₀ ε, (∀ u, f (w, u) ≠ 0) ↔ v w = ⊥ := by
    intro w₀ hw₀
    obtain ⟨u₀, hu₀⟩ := h0 w₀ hw₀
    have hd : DifferentiableOn ℂ (fun w => f (w, u₀)) D := hf.comp (by fun_prop)
      fun w hw => ⟨hw, trivial⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hD.mem_nhds hw₀)
      ((hd.continuousOn.continuousAt (hD.mem_nhds hw₀)).eventually_ne hu₀))
    have hsub : ball w₀ ε ⊆ D := fun w hw => (hball hw).1
    have hne : ∀ w ∈ ball w₀ ε, f (w, u₀) ≠ 0 := fun w hw => (hball hw).2
    -- the normalised function
    set F : E × ℂ → ℂ := fun p => f (p.1, u₀ + p.2) * (f (p.1, u₀))⁻¹ with hF
    have hFd : DifferentiableOn ℂ F (ball w₀ ε ×ˢ univ) := by
      refine DifferentiableOn.fun_mul (hf.comp (by fun_prop) fun p hp => ⟨hsub hp.1, trivial⟩) ?_
      exact ((hd.mono hsub).fun_inv hne).comp differentiableOn_fst fun p hp => hp.1
    obtain ⟨a, ha, T, -, -, hT, -, -, hP⟩ := exists_rank_one_family isOpen_ball hFd
      fun w hw => by simp [hF, hne w hw]
    have hiff : ∀ w ∈ ball w₀ ε, (∀ u, F (w, u) ≠ 0) ↔ ∀ u, f (w, u) ≠ 0 := by
      intro w hw
      constructor
      · intro h u hu
        refine h (u - u₀) ?_
        simp only [hF]
        rw [add_sub_cancel, hu, zero_mul]
      · exact fun h u => mul_ne_zero (h _) (inv_ne_zero (hne w hw))
    have hP' : {w | w ∈ ball w₀ ε ∧ IsVolterra (T w)} =
        {w | w ∈ ball w₀ ε ∧ ∀ u, f (w, u) ≠ 0} :=
      hP.trans (Set.ext fun w => and_congr_right fun hw => hiff w hw)
    obtain ⟨h1, v, hv, h2⟩ := volterra_values_psh isOpen_ball hT
    rw [hP'] at h1 h2
    exact ⟨ε, hε, hsub, h1, v, hv, fun w hw => ⟨fun h => (h2 ▸ ⟨hw, h⟩ : w ∈ {z | z ∈ ball w₀ ε ∧
      v z = ⊥}).2, fun h => (h2.symm ▸ ⟨hw, h⟩ : w ∈ {w | w ∈ ball w₀ ε ∧ ∀ u, f (w, u) ≠ 0}).2⟩⟩
  refine ⟨isOpen_iff_mem_nhds.2 fun w₀ hw₀ => ?_, fun w₀ hw₀ => ?_⟩
  · obtain ⟨ε, hε, hsub, h1, -⟩ := hloc w₀ hw₀.1
    refine mem_of_superset (h1.mem_nhds ⟨mem_ball_self hε, fun h => hw₀.2 ⟨hw₀.1, h.2⟩⟩)
      fun w hw => ⟨hsub hw.1, fun h => hw.2 ⟨hw.1, h.2⟩⟩
  · obtain ⟨ε, hε, hsub, -, h⟩ := hloc w₀ hw₀
    exact ⟨ε, hε, hsub, h⟩

/-- From a function with infinitely many zeros to the function of Corollary 3. -/
lemma isolated_of_infinite_zeros {F : E × ℂ → ℂ} (hD : IsOpen D)
    (hF : DifferentiableOn ℂ F (D ×ˢ univ)) (hF0 : ∀ z ∈ D, F (z, 0) = 1) (hPD : P ⊆ D)
    (h1 : ∀ z ∈ P, ∀ u, F (z, u) ≠ 0) (h2 : ∀ z ∈ D \ P, {u | F (z, u) = 0}.Infinite) :
    ∃ f : ℂ × E → ℂ, DifferentiableOn ℂ f (univ ×ˢ D) ∧ P ⊆ D ∧ (∀ w ∈ P, ∀ u, f (u, w) ≠ 0) ∧
      ∀ w ∈ D \ P, {u | f (u, w) = 0}.Infinite ∧ ∀ u, ∀ᶠ u' in 𝓝[≠] u, f (u', w) ≠ 0 :=
  ⟨fun p => F (p.2, p.1), hF.comp (by fun_prop) fun p hp => ⟨hp.2, trivial⟩, hPD, h1, fun w hw =>
    ⟨h2 w hw, isolated_zeros (slice_differentiable hD hF hw.1)
      ⟨0, by beta_reduce; rw [hF0 w hw.1]; exact one_ne_zero⟩⟩⟩

/-- **Corollary 3, first part**, from the three published theorems. -/
theorem corollary3_of (hull : HullTheorem) (oka : OkaWeil) (cousin : CousinOne)
    [FiniteDimensional ℂ E] (hD : IsPseudoconvex D) (h : CondC D P) :
    ∃ f : ℂ × E → ℂ, DifferentiableOn ℂ f (univ ×ˢ D) ∧ P ⊆ D ∧ (∀ w ∈ P, ∀ u, f (u, w) ≠ 0) ∧
      ∀ w ∈ D \ P, {u | f (u, w) = 0}.Infinite ∧ ∀ u, ∀ᶠ u' in 𝓝[≠] u, f (u', w) ≠ 0 := by
  obtain ⟨F, hF, hF0, h1, h2⟩ := condC_infinite_zeros_of hull oka cousin hD h
  exact isolated_of_infinite_zeros hD.1 hF hF0 h.subset h1 h2

end Conditions

/-! ### One parameter -/

section Plane

variable {D P : Set ℂ}

/-- A set with (c) in a plane domain is polar. -/
lemma CondC.isPolar (hD : IsOpen D) (hconn : IsPreconnected D) (h : CondC D P) : IsPolar P := by
  obtain ⟨-, v, hv, hne, rfl⟩ := h
  exact fun Q hQ hQc => capacity_eq_zero_of_psh hv hD hconn hne (fun z hz => (hQ hz).1) hQc
    fun z hz => (hQ hz).2

/-- For a polar set that is closed in a plane open set there is a function as in (a), with
infinitely many zeros outside the set. -/
theorem plane_infinite_zeros (hD : IsOpen D) (hP : IsPolar P) (hPD : P ⊆ D)
    (hcl : ∃ C, IsClosed C ∧ P = D ∩ C) :
    ∃ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F (D ×ˢ univ) ∧ (∀ z ∈ D, F (z, 0) = 1) ∧
      (∀ z ∈ P, ∀ u, F (z, u) ≠ 0) ∧ ∀ z ∈ D \ P, {u | F (z, u) = 0}.Infinite := by
  obtain ⟨F, hF, h1, h2⟩ := planar_exists hD hP hPD ((relClosed_iff hD hPD).1 hcl)
  exact ⟨F, hF.1, hF.2, h1, h2⟩

/-- **Theorem 1 for plane domains**, without any hypothesis. The conditions are also equivalent to
the condition that `P` is polar and closed in `D`. -/
theorem theorem1_plane (hD : IsOpen D) (hconn : IsPreconnected D) (hne : P ≠ D) :
    [CondA D P, CondB D P, CondC D P, IsPolar P ∧ ∃ C, IsClosed C ∧ P = D ∩ C].TFAE := by
  tfae_have 1 → 2 := condA_condB hD
  tfae_have 2 → 3 := condB_condC hD hne
  tfae_have 3 → 4 := fun h => ⟨h.isPolar hD hconn, h.1⟩
  tfae_have 4 → 1 := fun ⟨hP, hcl⟩ => by
    have hPD : P ⊆ D := by obtain ⟨C, -, rfl⟩ := hcl; exact inter_subset_left
    obtain ⟨F, hF, hF0, h1, h2⟩ := plane_infinite_zeros hD hP hPD hcl
    exact condA_of_infinite_zeros hPD hF hF0 h1 h2
  tfae_finish

/-- **Corollary 2.** For a plane domain `D` the sets of Volterra values of holomorphic functions
with values in the compact operators on `ℓ²` are `D` and the polar sets that are closed in `D`. -/
theorem corollary2 (hD : IsOpen D) (hconn : IsPreconnected D) :
    (∃ T : ℂ → Ell2 →L[ℂ] Ell2, IsHolCompact T D ∧ P = {z | z ∈ D ∧ IsVolterra (T z)}) ↔
      P = D ∨ (IsPolar P ∧ ∃ C, IsClosed C ∧ P = D ∩ C) := by
  by_cases hne : P = D
  · refine ⟨fun _ => Or.inl hne, fun _ => ⟨fun _ => 0, ⟨differentiableOn_const _, fun _ _ =>
      isCompactOperator_zero⟩, ?_⟩⟩
    rw [hne]
    ext z
    exact ⟨fun hz => ⟨hz, isCompactOperator_zero, spectrum.zero_eq⟩, fun hz => hz.1⟩
  · rw [or_iff_right hne]
    exact (theorem1_plane hD hconn hne).out 2 4

/-- The example for White's question: a holomorphic function on `ℂ` with values in the compact
operators on `ℓ²` for which exactly the points `0` and `1/n`, `n ≥ 1`, are Volterra points. -/
theorem white_question :
    ∃ T : ℂ → Ell2 →L[ℂ] Ell2, IsHolCompact T univ ∧
      {z | IsVolterra (T z)} = {0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1) := by
  have hcl : IsClosed ({0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).isCompact_insert_range.isClosed
    rwa [Set.insert_eq] at h
  obtain ⟨T, hT, hP⟩ := (corollary2 (D := univ) isOpen_univ isPreconnected_univ).2
    (Or.inr ⟨isPolar_harmonic, _, hcl, (univ_inter _).symm⟩)
  exact ⟨T, hT, by rw [hP]; simp⟩

/-- The set of Volterra values can be an uncountable compact set different from the domain. -/
theorem white_question_uncountable :
    ∃ T : ℂ → Ell2 →L[ℂ] Ell2, IsHolCompact T univ ∧ IsCompact {z | IsVolterra (T z)} ∧
      ¬ {z | IsVolterra (T z)}.Countable ∧ ∃ z, ¬ IsVolterra (T z) := by
  obtain ⟨Q, hQc, hQ, hunc⟩ := exists_uncountable_polar
  obtain ⟨T, hT, hP⟩ := (corollary2 (D := univ) isOpen_univ isPreconnected_univ).2
    (Or.inr ⟨hQ, _, hQc.isClosed, (univ_inter _).symm⟩)
  have hP' : {z | IsVolterra (T z)} = Q := by rw [hP]; simp
  refine ⟨T, hT, hP' ▸ hQc, hP' ▸ hunc, by_contra fun h => ?_⟩
  push Not at h
  have h1 : Q = univ := by rw [← hP']; exact eq_univ_of_forall h
  exact noncompact_univ ℂ (h1 ▸ hQc)

/-- **Problem F.** For every polar set `P` that is closed in the plane open set `D` there is a
holomorphic `T` with compact values such that the spectra of `T z` and the constant set `{0}` are
analytic multifunctions on `D`. Their values are finite sets or null sequences, together with `0`,
and they agree exactly on `P`. -/
theorem problemF (hD : IsOpen D) (hP : IsPolar P) (hcl : ∃ C, IsClosed C ∧ P = D ∩ C) :
    ∃ T : ℂ → Ell2 →L[ℂ] Ell2, IsHolCompact T D ∧
      IsAnalyticMultifunction (fun z => spectrum ℂ (T z)) D ∧
      IsAnalyticMultifunction (fun _ => {0}) D ∧
      (∀ z ∈ D, IsSeqWithLimit (spectrum ℂ (T z)) 0) ∧ IsSeqWithLimit {0} 0 ∧
      {z | z ∈ D ∧ spectrum ℂ (T z) = {0}} = P := by
  have hPD : P ⊆ D := by obtain ⟨C, -, rfl⟩ := hcl; exact inter_subset_left
  obtain ⟨F, hF, hF0, h1, h2⟩ := plane_infinite_zeros hD hP hPD hcl
  obtain ⟨a, ha, T, -, -, hT, -, hspec, hvol⟩ := exists_rank_one_family hD hF hF0
  have hne : ∀ z ∈ D, F (z, 0) ≠ 0 := fun z hz => by rw [hF0 z hz]; exact one_ne_zero
  have heq : ∀ z ∈ D, spectrum ℂ (T z) = zeroMulti F 0 z := fun z hz => by
    rw [hspec z hz]; simp only [zeroMulti, zero_add]
  have hconst : ∀ z, zeroMulti (fun _ => 1) 0 z = {0} := fun z => by simp [zeroMulti]
  refine ⟨T, hT, (isAnalyticMultifunction_zeroMulti hD hF hne).congr heq,
    (isAnalyticMultifunction_zeroMulti (g := fun _ => 1) hD (differentiableOn_const _)
      fun _ _ => one_ne_zero).congr fun z _ => (hconst z).symm, fun z hz => ?_,
    isSeqWithLimit_singleton 0, ?_⟩
  · rw [heq z hz]; exact isSeqWithLimit_zeroMulti hD hF hz (hne z hz)
  · ext z
    constructor
    · rintro ⟨hz, h⟩
      by_contra hzP
      obtain ⟨u, hu⟩ := (h2 z ⟨hz, hzP⟩).nonempty
      exact (spectrum_eq_singleton_iff (hF0 z hz)).1 (by rw [← hspec z hz]; exact h) u hu
    · intro hz
      exact ⟨hPD hz, by rw [hspec z (hPD hz)]; exact (spectrum_eq_singleton_iff
        (hF0 z (hPD hz))).2 (h1 z hz)⟩

/-- **The answer to Problem F is no.** There are two analytic multifunctions on `ℂ` whose values are
finite sets or null sequences, together with `0`, that agree at `0` and at the points `1/n`, and
that are different. -/
theorem problemF_negative :
    ∃ K₁ K₂ : ℂ → Set ℂ, IsAnalyticMultifunction K₁ univ ∧ IsAnalyticMultifunction K₂ univ ∧
      (∀ z, IsSeqWithLimit (K₁ z) 0) ∧ (∀ z, IsSeqWithLimit (K₂ z) 0) ∧
      {z | K₁ z = K₂ z} = {0} ∪ range (fun n : ℕ => 1 / ((n : ℂ) + 1)) ∧ K₁ ≠ K₂ := by
  have hcl : IsClosed ({0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1)) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).isCompact_insert_range.isClosed
    rwa [Set.insert_eq] at h
  obtain ⟨T, -, h1, h2, h3, h4, h5⟩ := problemF (D := univ) isOpen_univ isPolar_harmonic
    ⟨_, hcl, (univ_inter _).symm⟩
  have h5' : {z | spectrum ℂ (T z) = {0}} = {0} ∪ range (fun n : ℕ => 1 / ((n : ℂ) + 1)) := by
    rw [← h5]; simp
  refine ⟨_, _, h1, h2, fun z => h3 z trivial, fun _ => h4, h5', fun h => ?_⟩
  -- the set is not the whole plane
  obtain ⟨r, hr, -, hd⟩ := isPolar_harmonic.exists_circle hcl 0 one_pos
  have hrs : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [hr.le]
  refine Set.disjoint_left.1 hd hrs ?_
  rw [← h5']
  exact congrFun h _

/-- **Corollary 3, first part, for plane open sets**, without any hypothesis. -/
theorem corollary3_plane (hD : IsOpen D) (hP : IsPolar P) (hcl : ∃ C, IsClosed C ∧ P = D ∩ C) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (univ ×ˢ D) ∧ P ⊆ D ∧ (∀ w ∈ P, ∀ u, f (u, w) ≠ 0) ∧
      ∀ w ∈ D \ P, {u | f (u, w) = 0}.Infinite ∧ ∀ u, ∀ᶠ u' in 𝓝[≠] u, f (u', w) ≠ 0 := by
  have hPD : P ⊆ D := by obtain ⟨C, -, rfl⟩ := hcl; exact inter_subset_left
  obtain ⟨F, hF, hF0, h1, h2⟩ := plane_infinite_zeros hD hP hPD hcl
  exact isolated_of_infinite_zeros hD hF hF0 hPD h1 h2

/-- **Corollary 4.** Every closed polar set `Q` is the set of omitted values of a non-constant
analytic multifunction on `ℂ` whose values are finite sets or convergent sequences together with
their limits. -/
theorem corollary4 {Q : Set ℂ} (hQ : IsPolar Q) (hQc : IsClosed Q) :
    ∃ K : ℂ → Set ℂ, IsAnalyticMultifunction K univ ∧ (∃ z z', K z ≠ K z') ∧
      (⋃ z, K z)ᶜ = Q ∧ ∃ a, ∀ z, IsSeqWithLimit (K z) a := by
  -- a point outside `Q`
  obtain ⟨r, hr, -, hd⟩ := hQ.exists_circle hQc 0 one_pos
  obtain ⟨a, haQ⟩ : ∃ a, a ∉ Q := by
    have hrs : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [hr.le]
    exact ⟨r, Set.disjoint_left.1 hd hrs⟩
  set P : Set ℂ := {0} ∪ (fun w => 1 / (w - a)) '' Q with hP
  have hPp : IsPolar P := isPolar_inversion hQ hQc haQ
  have hPmem : ∀ u, u ≠ 0 → (u ∈ P ↔ a + u⁻¹ ∈ Q) := by
    intro u hu
    constructor
    · rintro (h | ⟨w, hw, rfl⟩)
      · exact absurd h hu
      · beta_reduce; rwa [one_div, inv_inv, add_sub_cancel]
    · exact fun h => Or.inr ⟨_, h, by beta_reduce; rw [add_sub_cancel_left, one_div, inv_inv]⟩
  have hPc : IsClosed P := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro u hu
    have hu0 : u ≠ 0 := fun h => hu (Or.inl h)
    have h1 : a + u⁻¹ ∈ Qᶜ := fun h => hu ((hPmem u hu0).2 h)
    have h2 : ContinuousAt (fun u : ℂ => a + u⁻¹) u := continuousAt_const.add (continuousAt_inv₀ hu0)
    filter_upwards [h2.preimage_mem_nhds (hQc.isOpen_compl.mem_nhds h1), isOpen_ne.mem_nhds hu0]
      with v hv hv0 h
    exact hv ((hPmem v hv0).1 h)
  obtain ⟨F, hF, hF0, h1, h2⟩ := plane_infinite_zeros isOpen_univ hPp (subset_univ P)
    ⟨P, hPc, (univ_inter _).symm⟩
  -- the parameter becomes the variable
  set g : ℂ × ℂ → ℂ := fun p => F (p.2, p.1) with hg
  have hgd : DifferentiableOn ℂ g (univ ×ˢ univ) := hF.comp (by fun_prop) fun p _ => ⟨trivial, trivial⟩
  have hg0 : ∀ z ∈ (univ : Set ℂ), g (z, 0) ≠ 0 := fun z _ => h1 0 (Or.inl rfl) z
  have hmem : ∀ w, w ≠ a → ((∃ z, w ∈ zeroMulti g a z) ↔ w ∉ Q) := by
    intro w hw
    have hu0 : (w - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hw)
    have h3 : (w - a)⁻¹ ∈ P ↔ w ∈ Q := by rw [hPmem _ hu0, inv_inv, add_sub_cancel]
    rw [← h3]
    constructor
    · rintro ⟨z, hz⟩ h
      exact h1 _ h z ((mem_zeroMulti hw).1 hz)
    · intro h
      obtain ⟨z, hz⟩ := (h2 _ ⟨trivial, h⟩).nonempty
      exact ⟨z, (mem_zeroMulti hw).2 hz⟩
  have hK0 : zeroMulti g a 0 = {a} := by
    refine union_eq_self_of_subset_right ?_
    rintro _ ⟨u, hu, -⟩
    exact absurd hu (by simp only [hg]; rw [hF0 u trivial]; exact one_ne_zero)
  refine ⟨zeroMulti g a, isAnalyticMultifunction_zeroMulti isOpen_univ hgd hg0, ?_, ?_, a,
    fun z => isSeqWithLimit_zeroMulti isOpen_univ hgd trivial (hg0 z trivial)⟩
  · -- a second value outside `Q`
    obtain ⟨r', hr', -, hd'⟩ := hQ.exists_circle hQc a one_pos
    have hw : a + r' ≠ a := by simp [hr'.ne']
    obtain ⟨z, hz⟩ := (hmem _ hw).2 (Set.disjoint_left.1 hd' (by simp [hr'.le]))
    refine ⟨z, 0, fun h => hw ?_⟩
    rw [h, hK0] at hz
    exact hz
  · ext w
    rw [mem_compl_iff, mem_iUnion]
    by_cases hw : w = a
    · rw [hw]
      exact ⟨fun h => absurd ⟨0, Or.inl rfl⟩ h, fun h => absurd h haQ⟩
    · rw [hmem w hw, not_not]

/-- **Problem G.** There is a non-constant analytic multifunction on `ℂ` such that uncountably many
points are not in the union of the polynomial hulls of its values. -/
theorem problemG :
    ∃ K : ℂ → Set ℂ, IsAnalyticMultifunction K univ ∧ (∃ z z', K z ≠ K z') ∧
      (∀ z, polyHull (K z) = K z) ∧ ¬ ((⋃ z, polyHull (K z))ᶜ).Countable := by
  obtain ⟨Q, hQc, hQ, hunc⟩ := exists_uncountable_polar
  obtain ⟨K, h1, h2, h3, a, h4⟩ := corollary4 hQ hQc.isClosed
  have h5 : ∀ z, polyHull (K z) = K z := fun z => polyHull_eq (h4 z)
  exact ⟨K, h1, h2, h5, by simp only [h5]; rwa [h3]⟩

/-- **White's question from Section 6.** The function of `elementary_family` gives a holomorphic `T`
on `ℂ` with Volterra values at the points of a null sequence and a value that is not a Volterra
operator. -/
theorem white_question_elementary :
    ∃ (T : ℂ → Ell2 →L[ℂ] Ell2) (z : ℕ → ℂ), IsHolCompact T univ ∧ Function.Injective z ∧
      (∀ n, z n ≠ 0) ∧ Tendsto z atTop (𝓝 0) ∧ (∀ n, IsVolterra (T (z n))) ∧ ¬ IsVolterra (T 1) := by
  obtain ⟨F, z, hF, hF0, hF1, hz, hz0, hzt, hexp⟩ := elementary_family
  obtain ⟨a, ha, T, -, -, hT, -, -, hvol⟩ := exists_rank_one_family (D := univ) isOpen_univ
    hF.differentiableOn fun w _ => hF0 w
  have h : ∀ w, IsVolterra (T w) ↔ ∀ u, F (w, u) ≠ 0 := fun w => by
    have := Set.ext_iff.1 hvol w
    simpa using this
  refine ⟨T, z, hT, hz, hz0, hzt, fun n => (h _).2 fun u => ?_, fun h1 => (h 1).1 h1 1 (by
    rw [hF1, sub_self])⟩
  obtain ⟨p, hp⟩ := hexp n
  rw [hp]; exact Complex.exp_ne_zero _

/-- **Remark 2.** As sets, the values of the analytic multifunctions
`{0} ∪ {1/n : n ≥ 1} ∪ {z}` and `{0} ∪ {1/n : n ≥ 1}` agree exactly at `z = 0` and `z = 1/n`. -/
theorem remark2 :
    IsAnalyticMultifunction
      (fun z => ({0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1)) ∪ {z}) univ ∧
    IsAnalyticMultifunction (fun _ => {0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1)) univ ∧
    ∀ z : ℂ, (({0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1)) ∪ {z} : Set ℂ) =
      ({0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1)) ↔
        z ∈ ({0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1) : Set ℂ) := by
  set S : Set ℂ := {0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1) with hS
  have hSc : IsCompact S := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).isCompact_insert_range
    rwa [Set.insert_eq] at h
  have hps : IsPseudoconvex {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∉ S} := by
    have h := (isPseudoconvex_plane hSc.isClosed.isOpen_compl).prod_univ.equiv
      (ContinuousLinearEquiv.prodComm ℂ ℂ ℂ)
    convert h using 1
    ext p
    simp
  refine ⟨⟨fun z _ => ⟨⟨0, Or.inl (Or.inl rfl)⟩, hSc.union isCompact_singleton⟩,
    fun z₀ _ U hU hKU => ?_, ?_⟩, ⟨fun z _ => ⟨⟨0, Or.inl rfl⟩, hSc⟩,
    fun z₀ _ U _ hKU => ⟨1, one_pos, fun _ _ _ => hKU⟩, hps⟩, fun z => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU z₀ (hKU (Or.inr rfl))
    refine ⟨δ, hδ, fun z _ hz => union_subset (subset_union_left.trans hKU)
      (singleton_subset_iff.2 (hball (by rwa [mem_ball, dist_eq_norm])))⟩
  · convert hps.ne_zero (g := fun p : ℂ × ℂ => p.2 - p.1) (by fun_prop) using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, not_or, sub_ne_zero, and_assoc, ne_eq]
  · exact union_eq_left.trans singleton_subset_iff

end Plane

/-! ### The counterexample in the bidisc -/

/-- The unit bidisc. -/
def bidisc : Set (ℂ × ℂ) := {w | ‖w.1‖ < 1 ∧ ‖w.2‖ < 1}

/-- The set `{0} × {|w₂| ≤ 1/2}`. -/
def slitDisc : Set (ℂ × ℂ) := {w | w.1 = 0 ∧ ‖w.2‖ ≤ 1 / 2}

lemma isPseudoconvex_bidisc : IsPseudoconvex bidisc := by
  have h0 : IsPseudoconvex (univ : Set (ℂ × ℂ)) := by
    have h := (isPseudoconvex_plane isOpen_univ).prod_univ
    rwa [univ_prod_univ] at h
  have h1 := h0.sublevel (ψ := fun w => ‖w.1‖) (by fun_prop) (psh_norm isOpen_univ (by fun_prop))
  have h2 := h1.sublevel (ψ := fun w => ‖w.2‖) (by fun_prop) (psh_norm h1.1 (by fun_prop))
  convert h2 using 1
  ext w
  simp [bidisc]

/-- **Corollary 3, second part.** The set `{0} × {|w₂| ≤ 1/2}` is closed in the unit bidisc and is
contained in the set where a plurisubharmonic function that is not identically `-∞` is `-∞`. But there
is no holomorphic `f` on `ℂ × D` such that `f (·, w)` has no zeros for `w` in this set and has at
least one isolated zero for every other `w` in the bidisc `D`. -/
theorem corollary3_negative :
    IsPseudoconvex bidisc ∧ IsPreconnected bidisc ∧ slitDisc ⊆ bidisc ∧ IsClosed slitDisc ∧
    (∃ v : ℂ × ℂ → EReal, PSH v bidisc ∧ (∃ w ∈ bidisc, v w ≠ ⊥) ∧ ∀ w ∈ slitDisc, v w = ⊥) ∧
    ¬ ∃ f : ℂ × (ℂ × ℂ) → ℂ, DifferentiableOn ℂ f (univ ×ˢ bidisc) ∧
      (∀ w ∈ slitDisc, ∀ u, f (u, w) ≠ 0) ∧
      ∀ w ∈ bidisc \ slitDisc, ∃ u, f (u, w) = 0 ∧ ∀ᶠ u' in 𝓝[≠] u, f (u', w) ≠ 0 := by
  refine ⟨isPseudoconvex_bidisc, ?_, fun w hw => ⟨by rw [hw.1, norm_zero]; exact one_pos,
    hw.2.trans_lt (by norm_num)⟩, ?_, ?_, ?_⟩
  · have : bidisc = ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by ext w; simp [bidisc]
    rw [this]
    exact ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
  · exact (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const)
  · refine ⟨fun w => ENNReal.log ‖w.1‖ₑ, psh_log_norm isPseudoconvex_bidisc.1 (by fun_prop),
      ⟨(1 / 2, 0), by constructor <;> simp; norm_num, ?_⟩, fun w hw => ?_⟩
    · rw [ne_eq, ENNReal.log_eq_bot_iff, enorm_eq_zero]; norm_num
    · rw [ENNReal.log_eq_bot_iff, enorm_eq_zero]; exact hw.1
  · rintro ⟨f, hf, h1, h2⟩
    -- the restriction to the disc `w₁ = 0`
    have hmem : ∀ ζ ∈ ball (0 : ℂ) 1, ((0 : ℂ), ζ) ∈ bidisc := fun ζ hζ =>
      ⟨by simp, mem_ball_zero_iff.1 hζ⟩
    obtain ⟨-, h3⟩ := remark4 (D := ball (0 : ℂ) 1) isOpen_ball
      (f := fun p : ℂ × ℂ => f (p.2, (0, p.1))) (hf.comp (by fun_prop) fun p hp =>
        ⟨trivial, hmem _ hp.1⟩) fun ζ hζ => by
          by_cases h : ((0 : ℂ), ζ) ∈ slitDisc
          · exact ⟨0, h1 _ h 0⟩
          · obtain ⟨u, -, hu⟩ := h2 _ ⟨hmem ζ hζ, h⟩
            exact hu.exists
    obtain ⟨ε, hε, hsub, v, hv, hiff⟩ := h3 (1 / 2) (by simp; norm_num)
    -- the values with `|ζ| < 1/2` force `v = -∞` near `1/2`
    have hmemt : ∀ t : ℝ, |t| < ε → ((1 / 2 + t : ℝ) : ℂ) ∈ ball (1 / 2 : ℂ) ε := fun t ht => by
      rw [mem_ball, dist_eq_norm]
      have : ((1 / 2 + t : ℝ) : ℂ) - 1 / 2 = (t : ℂ) := by push_cast; ring
      rwa [this, Complex.norm_real, Real.norm_eq_abs]
    set t := min (ε / 2) (1 / 4) with ht
    have ht0 : 0 < t := by positivity
    have htε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have ht4 : t ≤ 1 / 4 := min_le_right _ _
    have hall := eq_bot_of_open hv isOpen_ball (convex_ball _ _).isPreconnected
      (U := ball (1 / 2 : ℂ) ε ∩ ball 0 (1 / 2)) (isOpen_ball.inter isOpen_ball) inter_subset_left
      ⟨((1 / 2 + -t : ℝ) : ℂ), hmemt _ (by rwa [abs_neg, abs_of_pos ht0]), by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
      fun ζ hζ => (hiff ζ hζ.1).1 fun u => h1 _ ⟨rfl, (mem_ball_zero_iff.1 hζ.2).le⟩ u
    have hp := hmemt t (by rwa [abs_of_pos ht0])
    obtain ⟨u, hu, -⟩ := h2 (0, ((1 / 2 + t : ℝ) : ℂ)) ⟨hmem _ (hsub hp), fun h => by
      have h4 := h.2
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h4
      linarith⟩
    exact (hiff _ hp).2 (hall _ hp) u hu

section Addendum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The operator form of a function as in (a) with infinitely many zeros outside `P`. -/
lemma rank_one_of_infinite_zeros [FiniteDimensional ℂ E] {D P : Set E} (hD : IsOpen D)
    (hPD : P ⊆ D) {F : E × ℂ → ℂ} (hF : DifferentiableOn ℂ F (D ×ˢ univ))
    (hF0 : ∀ z ∈ D, F (z, 0) = 1) (h1 : ∀ z ∈ P, ∀ u, F (z, u) ≠ 0)
    (h2 : ∀ z ∈ D \ P, {u | F (z, u) = 0}.Infinite) :
    ∃ (S : Ell2 →L[ℂ] Ell2) (T : E → Ell2 →L[ℂ] Ell2), IsVolterra S ∧ IsHolCompact T D ∧
      (∀ z, LinearMap.rank ((T z - S : Ell2 →L[ℂ] Ell2) : Ell2 →ₗ[ℂ] Ell2) ≤ 1) ∧
      P = {z | z ∈ D ∧ IsVolterra (T z)} ∧ ∀ z ∈ D \ P, (spectrum ℂ (T z)).Infinite := by
  obtain ⟨a, ha, T, -, hS, hT, hr, hspec, hvol⟩ := exists_rank_one_family hD hF hF0
  refine ⟨wshift a ha, T, hS, hT, hr, ?_, fun z hz => ?_⟩
  · rw [hvol]
    refine Subset.antisymm (fun z hz => ⟨hPD hz, h1 z hz⟩) fun z hz => ?_
    by_contra hzP
    obtain ⟨u, hu⟩ := (h2 z ⟨hz.1, hzP⟩).nonempty
    exact hz.2 u hu
  · rw [hspec z hz.1]
    refine ((h2 z hz).image inv_injective.injOn).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Or.inr ⟨u, hu, rfl⟩

/-- **The addendum to (b) in Theorem 1 for plane open sets**, without any hypothesis: `T z - S` has
rank at most one for a fixed Volterra operator `S`, and `T z` has infinitely many eigenvalues for
every `z` outside `P`. -/
theorem plane_rank_one {D P : Set ℂ} (hD : IsOpen D) (hP : IsPolar P)
    (hcl : ∃ C, IsClosed C ∧ P = D ∩ C) :
    ∃ (S : Ell2 →L[ℂ] Ell2) (T : ℂ → Ell2 →L[ℂ] Ell2), IsVolterra S ∧ IsHolCompact T D ∧
      (∀ z, LinearMap.rank ((T z - S : Ell2 →L[ℂ] Ell2) : Ell2 →ₗ[ℂ] Ell2) ≤ 1) ∧
      P = {z | z ∈ D ∧ IsVolterra (T z)} ∧ ∀ z ∈ D \ P, (spectrum ℂ (T z)).Infinite := by
  have hPD : P ⊆ D := by obtain ⟨C, -, rfl⟩ := hcl; exact inter_subset_left
  obtain ⟨F, hF, hF0, h1, h2⟩ := plane_infinite_zeros hD hP hPD hcl
  exact rank_one_of_infinite_zeros hD hPD hF hF0 h1 h2

/-- The addendum to (b) in Theorem 1 for several parameters, from the three published theorems. -/
theorem condC_rank_one_of (hull : HullTheorem) (oka : OkaWeil) (cousin : CousinOne)
    [FiniteDimensional ℂ E] {D P : Set E} (hD : IsPseudoconvex D) (h : CondC D P) :
    ∃ (S : Ell2 →L[ℂ] Ell2) (T : E → Ell2 →L[ℂ] Ell2), IsVolterra S ∧ IsHolCompact T D ∧
      (∀ z, LinearMap.rank ((T z - S : Ell2 →L[ℂ] Ell2) : Ell2 →ₗ[ℂ] Ell2) ≤ 1) ∧
      P = {z | z ∈ D ∧ IsVolterra (T z)} ∧ ∀ z ∈ D \ P, (spectrum ℂ (T z)).Infinite := by
  obtain ⟨F, hF, hF0, h1, h2⟩ := condC_infinite_zeros_of hull oka cousin hD h
  exact rank_one_of_infinite_zeros hD.1 h.subset hF hF0 h1 h2

/-- A closed disc of positive radius is not polar. -/
theorem not_isPolar_closedBall {r : ℝ} (hr : 0 < r) : ¬ IsPolar (closedBall (0 : ℂ) r) := by
  intro h
  obtain ⟨s, hs, hsr, hd⟩ := h.exists_circle isClosed_closedBall 0 hr
  have hm : (s : ℂ) ∈ sphere (0 : ℂ) s := by simp [hs.le]
  exact Set.disjoint_left.1 hd hm (sphere_subset_closedBall.trans
    (closedBall_subset_closedBall hsr.le) hm)

end Addendum

end VolterraValues
