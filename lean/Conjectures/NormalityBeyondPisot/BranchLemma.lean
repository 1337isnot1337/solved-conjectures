import Conjectures.NormalityBeyondPisot.BranchTests

/-!
# The branch lemma

For a sampled point `x`, every weak limit `Q` of the time averages of the joint laws of
`(t_k, λ_j, X_k, Y_j)` given `x` satisfies `Q_{t, λ, Z, Y} ≪ Q_{t, λ, Z} ⊗ λ` where
`Z = X - f'(x) b ^ t Y`.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

/-- `Q` is the weak limit, along the filter `l`, of the averages over `k = 1, …, N` of the laws of
`V k` under `κ u`. For a subsequence `φ` take `l = map φ atTop`. -/
def IsTimeLimit {E Ω F : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [TopologicalSpace F]
    [MeasurableSpace F] (κ : Kernel E Ω) (u : E) (V : ℕ → Ω → F) (l : Filter ℕ) (Q : Measure F) : Prop :=
  ∀ g : F →ᵇ ℝ, Tendsto (fun N => avg κ N u fun k ω => g (V k ω)) l (𝓝 (∫ q, g q ∂Q))

namespace Sampling

variable {Ω : Type*} {𝓕₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Kernel ℝ Ω} {a b : ℝ}
  {f : ℝ → ℝ} {α β : ℝ} {x c h : Ω → ℝ} {lam : ℕ → Ω → Law}

/-- The observed quadruple `(t_k, λ_j, X_k, Y_j)` with `j = ⌊k / log_b a⌋`. -/
noncomputable def observe (a b : ℝ) (f : ℝ → ℝ) (c h x : Ω → ℝ) (lam : ℕ → Ω → Law) (k : ℕ) (ω : Ω) :
    ℝ × Law × ℝ × ℝ :=
  (phase a b c k ω, lam (natDepth a b k) ω, (greedy b)^[k] (f (x ω)),
    (greedy a)^[natDepth a b k] (coord c h x ω))

/-- The change of variables `(t, λ, X, Y) ↦ ((t, λ, X - s b ^ t Y), Y)`. -/
noncomputable def shear (b s : ℝ) (q : ℝ × Law × ℝ × ℝ) : (ℝ × Law × ℝ) × ℝ :=
  ((q.1, q.2.1, q.2.2.1 - s * b ^ q.1 * q.2.2.2), q.2.2.2)

lemma continuous_shear (hb : 0 < b) (s : ℝ) : Continuous (shear b s) := by
  have h : Continuous fun q : ℝ × Law × ℝ × ℝ => b ^ q.1 :=
    Real.continuous_const_rpow hb.ne' |>.comp continuous_fst
  unfold shear
  fun_prop

variable (H : Sampling 𝓕₀ P κ a b f α β x c h lam)
include H

lemma measurable_observe (k : ℕ) : Measurable (observe a b f c h x lam k) := by
  have hle := past_le (a := a) H.le H.measurable_y
  refine Measurable.prodMk ((H.measurable_phase k 0).mono (hle 0) le_rfl) (Measurable.prodMk
    ((H.law _).measurable.mono (hle _) le_rfl) (Measurable.prodMk ?_ ?_))
  · exact (measurable_iterate_greedy k).comp (H.contDiff.continuous.measurable.comp H.measurable_x)
  · exact (measurable_iterate_greedy _).comp H.measurable_y

/-- The branch of the sampled point is one of the counted branches, unless the point is one of the
countably many test points. -/
lemma sampled_label (k m : ℕ) (ω : Ω) (hy : coord c h x ω ∉ tests a) :
    br b k (f (x ω)) ∈ labels a b f c h x k m ω := by
  have ha := H.one_lt_a
  have ha0 : 0 < a := by linarith
  have hb := H.one_lt_b
  have hcp := H.c_pos ω
  have hyI := H.mem_y ω
  set y := coord c h x ω with hyd
  have hpull : pull f c h ω y = f (x ω) := H.pull_y ω
  have haff : ∀ v, (v - h ω) / c ω = (y - h ω) / c ω + (v - y) / c ω := fun v => by ring
  have hcont : Continuous fun v => pull f c h ω v :=
    H.contDiff.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  obtain ⟨δ, hδ, hconst⟩ := br_right_const hb k (f (x ω))
  obtain ⟨δ', hδ', hnear⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := y)) δ hδ
  have hlab : ∀ v ∈ tests a, digs a m v = digs a m y → |v - y| < δ' → f (x ω) ≤ pull f c h ω v →
      br b k (f (x ω)) ∈ labels a b f c h x k m ω := by
    intro v hv hd hvy hle
    refine ⟨v, ⟨hv, hd⟩, hconst _ hle ?_⟩
    have h1 := hnear (x := v) (by rwa [Real.dist_eq])
    rw [Real.dist_eq, hpull] at h1
    linarith [(abs_lt.1 h1).2]
  rcases H.mono_or_anti with hf | hf
  · -- a test point slightly to the right
    obtain ⟨δ₂, hδ₂, hdig⟩ : ∃ δ₂ > 0, ∀ v, y ≤ v → v < y + δ₂ → digs a m v = digs a m y := by
      obtain ⟨δ₂, hδ₂, h2⟩ : ∃ δ₂ > 0, ∀ v, y ≤ v → v < y + δ₂ → ∀ i ≤ m, br a i v = br a i y := by
        choose d hd hd2 using fun i => br_right_const ha i y
        refine ⟨(Finset.range (m + 1)).inf' ⟨0, by simp⟩ d, (Finset.lt_inf'_iff _).2 fun i _ => hd i,
          fun v h1 h2 i hi => hd2 i v h1 (h2.trans_le ?_)⟩
        gcongr
        exact Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      refine ⟨δ₂, hδ₂, fun v h1 h3 => digs_congr m fun i hi => ?_⟩
      have h4 := h2 v h1 h3 i hi.le
      have h5 := h2 v h1 h3 (i + 1) hi
      have e : ∀ v, br a (i + 1) v = a * br a i v + ⌊a * (greedy a)^[i] v⌋ := fun v => by
        rw [br_add a i 1 v, pow_one, br_succ, br_zero]; simp
      rw [e, e, h4] at h5
      have h6 : ⌊a * (greedy a)^[i] v⌋ = ⌊a * (greedy a)^[i] y⌋ := by
        exact_mod_cast add_left_cancel h5
      rw [← Int.floor_toNat, ← Int.floor_toNat, h6]
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show y < min (min (y + δ₂) (y + δ')) 1 from
      lt_min (lt_min (by linarith) (by linarith)) hyI.2)
    rw [lt_min_iff, lt_min_iff] at hr2
    refine hlab r ⟨⟨hyI.1.trans hr1.le, hr2.2⟩, Or.inl ⟨r, rfl⟩⟩ (hdig r hr1.le hr2.1.1) ?_ ?_
    · rw [abs_lt]; constructor <;> linarith [hr2.1.2]
    · rw [← hpull]
      exact hf.monotone (by gcongr)
  · -- a test point slightly to the left, inside the cylinder
    have hlt : trunc a m y < y := lt_of_le_of_ne (trunc_mem ha m ⟨hyI.1, hyI.2.le⟩).1 fun he =>
      hy (he ▸ (H.left_mem m ω).1)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (trunc a m y) (y - δ') < y from
      max_lt hlt (by linarith))
    rw [max_lt_iff] at hr1
    have h0 := trunc_nonneg ha m y
    refine hlab r ⟨⟨h0.trans hr1.1.le, hr2.trans hyI.2⟩, Or.inl ⟨r, rfl⟩⟩ ?_ ?_ ?_
    · exact digs_eq_of_between ha h0 hr1.1.le hr2.le (digs_val ha m ⟨hyI.1, hyI.2.le⟩)
    · rw [abs_lt]; constructor <;> linarith
    · rw [← hpull]
      exact hf.antitone (by gcongr)

/-- The observed intercept is close to the intercept of the sampled branch. -/
lemma intercept_close (u : ℝ) {η : ℝ} (hη : 0 < η) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ ω, x ω = u →
    |(shear b (deriv f u) (observe a b f c h x lam k ω)).1.2.2
      - intercept a b f c h x k (br b k (f u)) ω| < η := by
  have ha := H.one_lt_a
  have ha0 : 0 < a := by linarith
  have hb := H.one_lt_b
  have hb0 : 0 < b := by linarith
  have hd : HasDerivAt f (deriv f u) u := (H.contDiff.differentiable one_ne_zero u).hasDerivAt
  have hη' : 0 < η / (2 * (a * b)) := by positivity
  have h1 := hd.isLittleO.def hη'
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  have hj : Tendsto (natDepth a b) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const H.ell_pos)
  have hlim : Tendsto (fun k => b * (a⁻¹) ^ natDepth a b k) atTop (𝓝 (b * 0)) :=
    ((pow_inv_tendsto ha).comp hj).const_mul b
  rw [mul_zero] at hlim
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  refine ⟨k₀, fun k hk ω hω => ?_⟩
  have hcp := H.c_pos ω
  have hyI := H.mem_y ω
  set j := natDepth a b k with hjd
  set y := coord c h x ω with hyd
  have hY := iterate_greedy_mem a ⟨hyI.1, hyI.2.le⟩ j
  set Y := (greedy a)^[j] y with hYd
  set s := (c ω)⁻¹ * (a⁻¹) ^ j * Y with hs
  have hs0 : 0 ≤ s := by have := hY.1; positivity
  have hsle : s ≤ b * (a⁻¹) ^ j := by
    calc s ≤ (c ω)⁻¹ * (a⁻¹) ^ j * 1 := mul_le_mul_of_nonneg_left hY.2 (by positivity)
      _ ≤ b * (a⁻¹) ^ j := by rw [mul_one]; gcongr; exact H.inv_c_le ω
  have hsδ : s < δ := hsle.trans_lt (hk₀ k hk)
  have e1 : pull f c h ω (trunc a j y) = f (u - s) := by
    have hT : trunc a j y = y - (a⁻¹) ^ j * Y := val_digs ha j hyI.1
    rw [pull, hT, ← hω]
    congr 1
    rw [hs, hyd, coord]; field_simp; ring
  have e2 := H.rpow_phase k ω
  have e3 : b ^ phase a b c k ω * Y = b ^ k * s := by rw [e2, hs]; ring
  have h2 := h1 (y := u - s) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hs0]; exact hsδ)
  rw [sub_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hs0] at h2
  have e4 : (shear b (deriv f u) (observe a b f c h x lam k ω)).1.2.2
      - intercept a b f c h x k (br b k (f u)) ω = -(b ^ k * (f (u - s) - f u - -s * deriv f u)) := by
    simp only [shear, observe, intercept, hω]
    rw [← hjd, ← hyd, e1, br, mul_assoc, e3]; ring
  rw [e4, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < b ^ k)]
  have h3 : b ^ k * s ≤ a * b := by
    rw [← e3]
    exact (mul_le_of_le_one_right (by positivity) hY.2).trans (H.rpow_phase_le k ω)
  calc _ ≤ b ^ k * (η / (2 * (a * b)) * s) := by gcongr
    _ = η / (2 * (a * b)) * (b ^ k * s) := by ring
    _ ≤ η / (2 * (a * b)) * (a * b) := by gcongr
    _ = η / 2 := by field_simp
    _ < η := by linarith

end Sampling

end NormalityBeyondPisot
