import Conjectures.BukhRate.Space

/-!
# Iterating over overlapping coordinate planes

Averaging and projecting in the planes of axes `(0,1), (1,2), …` in turn gives a stationary law
that is continuous along every axis. The zero correlations survive for all displacements with a
nonzero component in the last plane.
-/

noncomputable section

open Filter Topology MeasureTheory

namespace BukhRate

namespace PlaneField

variable {P : PlaneField} {d : ℕ}

/-- At most two rotations make the real part of a nonzero number vanish. -/
theorem finite_re_eq_zero (z : P.E) (hz : z ≠ 0) :
    {k : P.Unit | ((k.1 : ℂ) * (z : ℂ)).re = 0}.Finite := by
  have hz' : (z : ℂ) ≠ 0 := fun h => hz (Subtype.ext h)
  have hinj : Function.Injective (fun k : P.Unit => (k.1 : ℂ)) := fun u v h =>
    Subtype.ext (Subtype.ext h)
  refine Set.Finite.subset (Set.Finite.preimage hinj.injOn
    (Set.toFinite {(‖(z : ℂ)‖ : ℂ) * Complex.I / z, -(‖(z : ℂ)‖ : ℂ) * Complex.I / z})) ?_
  intro k hk
  have hk0 : ((k.1 : ℂ) * (z : ℂ)).re = 0 := hk
  have hn : ‖(k.1 : ℂ) * (z : ℂ)‖ = ‖(z : ℂ)‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
  have him : |((k.1 : ℂ) * (z : ℂ)).im| = ‖(z : ℂ)‖ := by
    rw [← hn, Complex.abs_im_eq_norm]
    exact hk0
  have hval : (k.1 : ℂ) * (z : ℂ) = (((k.1 : ℂ) * (z : ℂ)).im : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im ((k.1 : ℂ) * (z : ℂ)), hk0]
    simp
  rcases abs_choice ((k.1 : ℂ) * (z : ℂ)).im with h | h
  · left
    rw [eq_div_iff hz', hval, ← him, h]
  · right
    rw [Set.mem_singleton_iff, eq_div_iff hz', hval, ← him, h]
    push_cast
    ring

/-- Continuity along one axis. -/
def AxisCont (μ : Measure (Arr (P.Pts d))) (i : Fin d) : Prop :=
  Tendsto (fun x : P.F => diff μ (Pi.single i x)) (𝓝 0) (𝓝 0)

/-- A real element as an element of the plane. -/
def ofF (x : P.F) : P.E := ⟨((x : ℝ) : ℂ), x.2⟩

theorem tendsto_ofF : Tendsto (ofF (P := P)) (𝓝 0) (𝓝 0) := by
  rw [tendsto_subtype_rng]
  have h : Continuous fun x : P.F => ((x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  simpa [ofF] using h.tendsto (0 : P.F)

/-- One step of the iteration. -/
theorem exists_axes_step (D : Set ℝ) (p q : Fin d) (hpq : p ≠ q) (μ : Measure (Arr (P.Pts d)))
    (hμ : Stationary μ) (hD : ∀ v : P.Pts d, ‖pt v‖ ∈ D → v p ≠ 0 → corr μ v = 0) :
    ∃ ρ : Measure (Arr (P.Pts d)), Stationary ρ ∧ level ρ = level μ ∧
      (∀ v : P.Pts d, ‖pt v‖ ∈ D → (v p ≠ 0 ∨ v q ≠ 0) → corr ρ v = 0) ∧
      AxisCont ρ p ∧ AxisCont ρ q ∧ ∀ i, i ≠ p → i ≠ q → AxisCont μ i → AxisCont ρ i := by
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := (axes (P := P) p q hpq).exists_step μ hμ
  refine ⟨ρ, h1, h2, fun v hv hne => ?_, ?_, ?_, fun i hip hiq hi => ?_⟩
  · have hpr : (axes p q hpq).pr v ≠ 0 := by
      rw [Ne, axes_pr_eq_zero, not_and_or]
      exact hne
    refine h3 v hpr ((finite_re_eq_zero _ hpr).subset fun k hk => ?_)
    by_contra hre
    refine hk (hD _ (by rwa [norm_turn]) fun h0 => hre ?_)
    have h := turn_apply p q hpq k v p
    rw [h0, ite_eq_left rfl] at h
    exact h.symm
  · refine ((h5.comp tendsto_ofF).congr fun x => ?_)
    change diff ρ ((axes p q hpq).inc (ofF x)) = _
    congr 1
    funext i
    apply Subtype.ext
    rw [axes_inc_apply]
    by_cases hi : i = p
    · subst hi
      simp [ofF]
    · by_cases hj : i = q
      · subst hj
        simp [hi, ofF]
      · simp [hi, hj]
  · have hI : Tendsto (fun x : P.F => ofF x * ⟨Complex.I, P.I_mem⟩) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_ofF (P := P)).mul_const (⟨Complex.I, P.I_mem⟩ : P.E)
    refine ((h5.comp hI).congr fun x => ?_)
    change diff ρ ((axes p q hpq).inc (ofF x * ⟨Complex.I, P.I_mem⟩)) = _
    congr 1
    funext i
    apply Subtype.ext
    rw [axes_inc_apply]
    by_cases hi : i = p
    · subst hi
      simp [ofF, hpq]
    · by_cases hj : i = q
      · subst hj
        simp [hi, ofF]
      · simp [hi, hj]
  · refine squeeze_zero (fun x => integral_nonneg fun ω => sq_nonneg _) (fun x => h4 _ ?_) hi
    rw [axes_pr_eq_zero]
    simp [hip.symm, hiq.symm]

/-- The iteration over the planes `(0,1), …, (j,j+1)`. -/
theorem exists_iterated (D : Set ℝ) (μ : Measure (Arr (P.Pts d))) (hμ : Stationary μ)
    (hD : ∀ v : P.Pts d, ‖pt v‖ ∈ D → corr μ v = 0) (j : ℕ) (hj : j + 1 < d) :
    ∃ ρ : Measure (Arr (P.Pts d)), Stationary ρ ∧ level ρ = level μ ∧
      (∀ v : P.Pts d, ‖pt v‖ ∈ D → (v ⟨j, by omega⟩ ≠ 0 ∨ v ⟨j + 1, hj⟩ ≠ 0) → corr ρ v = 0) ∧
      ∀ i : Fin d, i.1 ≤ j + 1 → AxisCont ρ i := by
  induction j with
  | zero =>
    obtain ⟨ρ, h1, h2, h3, h4, h5, -⟩ := exists_axes_step D ⟨0, by omega⟩ ⟨0 + 1, hj⟩
      (by simp) μ hμ (fun v hv _ => hD v hv)
    refine ⟨ρ, h1, h2, h3, fun i hi => ?_⟩
    rcases (by omega : i.1 = 0 ∨ i.1 = 0 + 1) with h | h
    · rwa [show i = ⟨0, by omega⟩ from Fin.ext h]
    · rwa [show i = ⟨0 + 1, hj⟩ from Fin.ext h]
  | succ j ih =>
    obtain ⟨ν, k1, k2, k3, k4⟩ := ih (by omega)
    obtain ⟨ρ, h1, h2, h3, h4, h5, h6⟩ := exists_axes_step D ⟨j + 1, by omega⟩ ⟨j + 1 + 1, hj⟩
      (by simp) ν k1 (fun v hv hne => k3 v hv (Or.inr hne))
    refine ⟨ρ, h1, h2.trans k2, h3, fun i hi => ?_⟩
    rcases (by omega : i.1 ≤ j ∨ i.1 = j + 1 ∨ i.1 = j + 1 + 1) with h | h | h
    · refine h6 i ?_ ?_ (k4 i (by omega)) <;>
      · intro h0
        have := congrArg Fin.val h0
        simp only at this
        omega
    · rwa [show i = ⟨j + 1, by omega⟩ from Fin.ext h]
    · rwa [show i = ⟨j + 1 + 1, hj⟩ from Fin.ext h]

/-- The size of the difference along a displacement. -/
def gap (μ : Measure (Arr (P.Pts d))) (v : P.Pts d) : ℝ := Real.sqrt (diff μ v)

theorem gap_eq (μ : Measure (Arr (P.Pts d))) (hμ : Stationary μ) {f : Plane.Hil μ}
    (hf : f =ᵐ[μ] fun ω => ((ω 0 : ℝ) : ℂ)) (v : P.Pts d) :
    gap μ v = ‖(Plane.tr μ hμ v : Plane.Hil μ →L[ℂ] Plane.Hil μ) f - f‖ := by
  have h := Plane.diff_field μ hμ Plane.measurable_origin hf v
  rw [Plane.map_field_origin] at h
  rw [gap, h, Real.sqrt_sq (norm_nonneg _)]

theorem gap_add_le (μ : Measure (Arr (P.Pts d))) (hμ : Stationary μ) (v w : P.Pts d) :
    gap μ (v + w) ≤ gap μ v + gap μ w := by
  have := hμ.prob
  obtain ⟨f, hf⟩ := Plane.exists_origin μ
  rw [gap_eq μ hμ hf, gap_eq μ hμ hf, gap_eq μ hμ hf, ← Plane.tr_tr]
  let T := (Plane.tr μ hμ v : Plane.Hil μ →L[ℂ] Plane.Hil μ)
  let y := (Plane.tr μ hμ w : Plane.Hil μ →L[ℂ] Plane.Hil μ) f
  have h1 : T y - f = T (y - f) + (T f - f) := by rw [map_sub]; abel
  have h2 : ‖T (y - f)‖ = ‖y - f‖ := Unitary.norm_map (Plane.tr μ hμ v) (y - f)
  calc ‖T y - f‖ ≤ ‖T (y - f)‖ + ‖T f - f‖ := by rw [h1]; exact norm_add_le _ _
    _ = ‖T f - f‖ + ‖y - f‖ := by rw [h2, add_comm]

theorem gap_zero (μ : Measure (Arr (P.Pts d))) : gap μ 0 = 0 := by
  simp [gap, diff]

theorem gap_sum_le (μ : Measure (Arr (P.Pts d))) (hμ : Stationary μ) (s : Finset (Fin d))
    (v : P.Pts d) : gap μ (∑ i ∈ s, Pi.single i (v i)) ≤ ∑ i ∈ s, gap μ (Pi.single i (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (gap_add_le μ hμ _ _).trans (by gcongr)

/-- Continuity along the axes gives joint continuity. -/
theorem exists_gap_lt (μ : Measure (Arr (P.Pts d))) (hμ : Stationary μ)
    (h : ∀ i, AxisCont μ i) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : P.Pts d, ‖pt v‖ < δ → gap μ v < ε := by
  classical
  have h1 (i : Fin d) : ∃ δ > 0, ∀ x : P.F, |(x : ℝ)| < δ → gap μ (Pi.single i x) < ε / (d + 1) := by
    have h2 : Tendsto (fun x : P.F => gap μ (Pi.single i x)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (h i)
      rwa [Real.sqrt_zero] at this
    obtain ⟨δ, hδ, h3⟩ := Metric.tendsto_nhds_nhds.mp h2 (ε / (d + 1)) (by positivity)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have h4 := h3 (x := x) (by rw [Subtype.dist_eq, Real.dist_eq]; simpa using hx)
    rw [Real.dist_eq, sub_zero] at h4
    exact (le_abs_self _).trans_lt h4
  choose δ hδ hlt using h1
  obtain ⟨η, hη, hmin⟩ : ∃ η > 0, ∀ i, η ≤ δ i := by
    rcases isEmpty_or_nonempty (Fin d) with he | he
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min δ
      exact ⟨δ i, hδ i, hi⟩
  refine ⟨η, hη, fun v hv => ?_⟩
  have h2 : v = ∑ i, Pi.single i (v i) := (Finset.univ_sum_single v).symm
  have h3 (i : Fin d) : gap μ (Pi.single i (v i)) ≤ ε / (d + 1) := by
    refine (hlt i (v i) ?_).le
    have h4 : ‖pt v i‖ ≤ ‖pt v‖ := PiLp.norm_apply_le (pt v) i
    rw [pt_apply, Real.norm_eq_abs] at h4
    exact h4.trans_lt (hv.trans_le (hmin i))
  have hd : (0 : ℝ) < d + 1 := by positivity
  calc gap μ v ≤ ∑ i, gap μ (Pi.single i (v i)) := by
        conv_lhs => rw [h2]
        exact gap_sum_le μ hμ _ v
    _ ≤ ∑ _i : Fin d, ε / (d + 1) := Finset.sum_le_sum fun i _ => h3 i
    _ = ε * (d / (d + 1)) := by simp; ring
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one hd]
        linarith
    _ = ε := mul_one ε

end PlaneField

end BukhRate
