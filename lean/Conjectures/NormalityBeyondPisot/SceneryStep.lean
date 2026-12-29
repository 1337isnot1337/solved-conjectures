import Conjectures.NormalityBeyondPisot.HostStep
import Conjectures.NormalityBeyondPisot.CellLaw

/-!
# The update of the grid and the information in the phase

One more digit is revealed. The update keeps the phase, replaces the conditional law by the image
of its normalized restriction to the cell of the remainder, and applies the greedy map to both
orbits. For an invariant law the phase carries a sublinear amount of information about the cells of
the orbits, conditionally on the law `λ`.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real Asymptotics
open PisotRajchmanNormality
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The pair of the next digits. -/
noncomputable def gridSymbol (b : ℝ) (q : ℝ × Law × ℝ × ℝ) : Fin (⌊b⌋₊ + 1) × Fin (⌊b⌋₊ + 1) :=
  (digit b q.2.2.1, digit b q.2.2.2)

/-- The update of the quadruple `(t, λ, X, Y)`. -/
noncomputable def gridStep (b : ℝ) (q : ℝ × Law × ℝ × ℝ) : ℝ × Law × ℝ × ℝ :=
  (q.1, cutLaw unitZero q.2.1 {v | digit b v = digit b q.2.2.2} (greedy b), greedy b q.2.2.1, greedy b q.2.2.2)

lemma measurable_gridSymbol (b : ℝ) : Measurable (gridSymbol b) :=
  ((measurable_digit b).comp (by fun_prop : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.1)).prodMk
    ((measurable_digit b).comp (by fun_prop : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.2))

/-- The law after one more digit depends measurably on the law and the digit. -/
lemma measurable_digitLaw (b : ℝ) : Measurable fun p : Law × Fin (⌊b⌋₊ + 1) =>
    cutLaw unitZero p.1 {v | digit b v = p.2} (greedy b) := by
  have h1 : MeasurableSet {r : (Law × Fin (⌊b⌋₊ + 1)) × ℝ | digit b r.2 = r.1.2} :=
    measurableSet_eq_fun ((measurable_digit b).comp measurable_snd) (measurable_snd.comp measurable_fst)
  exact measurable_cutLaw unitZero measurable_fst h1 ((measurable_greedy b).comp measurable_snd)

lemma measurable_gridStep (b : ℝ) : Measurable (gridStep b) := by
  have hY : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.2 := by fun_prop
  have hX : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.1 := by fun_prop
  have hL : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.1 := by fun_prop
  exact measurable_fst.prodMk (((measurable_digitLaw b).comp (hL.prodMk ((measurable_digit b).comp hY))).prodMk
    (((measurable_greedy b).comp hX).prodMk ((measurable_greedy b).comp hY)))

lemma gridStep_iterate (b : ℝ) (i : ℕ) (q : ℝ × Law × ℝ × ℝ) :
    ((gridStep b)^[i] q).1 = q.1 ∧ ((gridStep b)^[i] q).2.2.1 = (greedy b)^[i] q.2.2.1 ∧
      ((gridStep b)^[i] q).2.2.2 = (greedy b)^[i] q.2.2.2 := by
  induction i with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨ih.1, congrArg (greedy b) ih.2.1, congrArg (greedy b) ih.2.2⟩

/-- Finitely many comparisons of the phase with rational numbers. -/
noncomputable def compare (r : ℕ) (q : ℝ × Law × ℝ × ℝ) : Fin r → Bool := fun i =>
  decide (q.1 < ((Encodable.decode (α := ℚ) i.1).getD 0 : ℚ))

lemma measurableSet_lt_rat (c : ℚ) : MeasurableSet {q : ℝ × Law × ℝ × ℝ | q.1 < (c : ℝ)} :=
  measurableSet_lt measurable_fst measurable_const

lemma measurable_compare (r : ℕ) : Measurable (compare r) :=
  measurable_pi_iff.2 fun i => measurable_to_bool (by
    have e : (fun q => compare r q i) ⁻¹' {true}
        = {q | q.1 < (((Encodable.decode (α := ℚ) i.1).getD 0 : ℚ) : ℝ)} := by
      ext q; simp [compare]
    rw [e]; exact measurableSet_lt_rat _)

lemma compare_mono : Monotone fun r => MeasurableSpace.comap (compare r) inferInstance := by
  intro r s hrs
  have h1 : Measurable[MeasurableSpace.comap (compare s) inferInstance] (compare r) := by
    have h2 : Measurable fun w : Fin s → Bool => fun i : Fin r => w (Fin.castLE hrs i) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    exact h2.comp (comap_measurable (compare s))
  exact h1.comap_le

/-- The comparisons generate the phase. -/
lemma iSup_compare : ⨆ r, MeasurableSpace.comap (compare r) inferInstance
    = MeasurableSpace.comap (Prod.fst : ℝ × Law × ℝ × ℝ → ℝ) inferInstance := by
  refine le_antisymm (iSup_le fun r => ?_) ?_
  · have h1 : Measurable fun s : ℝ => fun i : Fin r => decide (s < ((Encodable.decode (α := ℚ) i.1).getD 0 : ℚ)) :=
      measurable_pi_iff.2 fun i => measurable_to_bool (by
        have e : (fun s : ℝ => decide (s < ((Encodable.decode (α := ℚ) i.1).getD 0 : ℚ))) ⁻¹' {true}
            = Iio (((Encodable.decode (α := ℚ) i.1).getD 0 : ℚ) : ℝ) := by
          ext s; simp
        rw [e]; exact measurableSet_Iio)
    exact (h1.comp (comap_measurable Prod.fst)).comap_le
  · rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iio_rat, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨c, rfl⟩ := mem_iUnion.1 hs
    refine le_iSup (fun r => MeasurableSpace.comap (compare r) inferInstance) (Encodable.encode c + 1) _ ?_
    have h1 : Measurable fun w : Fin (Encodable.encode c + 1) → Bool => w ⟨Encodable.encode c, Nat.lt_succ_self _⟩ :=
      measurable_pi_apply _
    refine ⟨{w | w ⟨Encodable.encode c, Nat.lt_succ_self _⟩ = true}, h1 (measurableSet_singleton true), ?_⟩
    ext q
    simp [compare]

variable {b : ℝ} {M : Measure (ℝ × Law × ℝ × ℝ)} [IsProbabilityMeasure M]

/-- The phase carries a sublinear amount of information about the digits given the law. -/
lemma info_digits_isLittleO (hS : MeasurePreserving (gridStep b) M M) :
    (fun m : ℕ => info M (MeasurableSpace.comap Prod.fst inferInstance)
      (MeasurableSpace.comap (fun q => q.2.1) inferInstance) (block (gridStep b) (gridSymbol b) m))
      =o[atTop] fun m : ℕ => (m : ℝ) := by
  have hL : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.1 := by fun_prop
  have hcomp : ∀ r, compare r ∘ gridStep b = compare r := fun r => rfl
  rw [← iSup_compare]
  refine info_block_isLittleO hS (measurable_gridSymbol b) hL.comap_le ?_ measurable_compare compare_mono ?_ ?_
  · rw [MeasurableSpace.comap_comp]
    set m := MeasurableSpace.comap (fun q : ℝ × Law × ℝ × ℝ => q.2.1) inferInstance
      ⊔ MeasurableSpace.comap (gridSymbol b) inferInstance with hm
    have h1 : Measurable[m] fun q : ℝ × Law × ℝ × ℝ => q.2.1 :=
      (comap_measurable (fun q : ℝ × Law × ℝ × ℝ => q.2.1)).mono le_sup_left le_rfl
    have h2 : Measurable[m] (gridSymbol b) := (comap_measurable (gridSymbol b)).mono le_sup_right le_rfl
    exact ((measurable_digitLaw b).comp (h1.prodMk (measurable_snd.comp h2))).comap_le
  · rw [MeasurableSpace.comap_iSup]
    refine iSup_mono fun r => ?_
    rw [MeasurableSpace.comap_comp, hcomp]
  · intro r
    refine (IsBigO.of_bound (g := fun _ : ℕ => (1 : ℝ)) (H M ⊥ (compare r)) (Eventually.of_forall fun m => ?_)).trans_isLittleO
      (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)))
    have hit : ∀ i, compare r ∘ (gridStep b)^[i] = compare r := fun i => by
      ext q j; simp only [Function.comp_apply, compare, (gridStep_iterate b i q).1]
    have e : block (gridStep b) (compare r) m = fun q => (fun w => fun _ : Fin m => w) (compare r q) := by
      ext1 q; funext i; exact congrFun (hit i.1) q
    rw [norm_one, mul_one, e]
    have h3 := H_comp_le (P := M) bot_le (measurable_compare r) (fun w => fun _ : Fin m => w)
    have h4 : Measurable fun q => (fun w => fun _ : Fin m => w) (compare r q) :=
      (measurable_of_countable (fun w => fun _ : Fin m => w)).comp (measurable_compare r)
    rwa [Real.norm_of_nonneg (H_nonneg bot_le h4)]

/-- **The phase carries a sublinear amount of information about the cells of the two orbits.** -/
theorem info_gridStep_isLittleO (hb : 1 < b) (hS : MeasurePreserving (gridStep b) M M)
    (hX : ∀ᵐ q ∂M, q.2.2.1 ∈ Ico (0 : ℝ) 1) (hY : ∀ᵐ q ∂M, q.2.2.2 ∈ Ico (0 : ℝ) 1) :
    (fun n : ℕ => info M (MeasurableSpace.comap Prod.fst inferInstance)
      (MeasurableSpace.comap (fun q => q.2.1) inferInstance)
      (fun q => (cell n q.2.2.1, cell n q.2.2.2))) =o[atTop] fun n : ℕ => (n : ℝ) := by
  have hb0 : 0 < b := by linarith
  have hlb : 0 < log b := log_pos hb
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set m : ℕ → ℕ := fun n => ⌈log 2 * n / log b⌉₊ with hm
  have hmt : Tendsto m atTop atTop := tendsto_nat_ceil_atTop.comp
    (Tendsto.atTop_div_const hlb (tendsto_natCast_atTop_atTop.const_mul_atTop hl2))
  have hmO : (fun n : ℕ => (m n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine IsBigO.of_bound (log 2 / log b + 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ log 2 * n / log b)).le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    change ((⌈log 2 * n / log b⌉₊ : ℕ) : ℝ) ≤ _
    rw [add_mul, div_mul_eq_mul_div]; linarith
  have h2 := ((info_digits_isLittleO hS).comp_tendsto hmt).trans_isBigO hmO
  have h3 := h2.add (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)) :
    (fun _ : ℕ => log 4) =o[atTop] fun n : ℕ => (n : ℝ))
  refine (IsBigO.of_norm_le fun n => ?_).trans_isLittleO h3
  have hX' : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.1 := by fun_prop
  have hY' : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.2 := by fun_prop
  have hL : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.1 := by fun_prop
  have hfst : MeasurableSpace.comap (Prod.fst : ℝ × Law × ℝ × ℝ → ℝ) inferInstance
      ≤ (inferInstance : MeasurableSpace (ℝ × Law × ℝ × ℝ)) := measurable_fst.comap_le
  have hcells : Measurable fun q : ℝ × Law × ℝ × ℝ => (cell n q.2.2.1, cell n q.2.2.2) :=
    ((measurable_cell n).comp hX').prodMk ((measurable_cell n).comp hY')
  rw [Real.norm_of_nonneg (info_nonneg hL.comap_le hfst hcells)]
  have hbpow : (b⁻¹) ^ m n ≤ (2⁻¹ : ℝ) ^ n := by
    have h4 : log 2 * n / log b ≤ m n := Nat.le_ceil _
    rw [div_le_iff₀ hlb] at h4
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    rw [inv_pow, inv_pow]
    refine inv_anti₀ h2n ?_
    rw [← log_le_log_iff h2n (by positivity), log_pow, log_pow]
    linarith
  refine info_cells_le (P := M) (n := n) hL.comap_le hfst hX' hY'
    (measurable_block hS.measurable (measurable_gridSymbol b) (m n))
    (fun w => blockVal b (m n) fun i => (w i).1) (fun w => blockVal b (m n) fun i => (w i).2) ?_ ?_
  · filter_upwards [hX] with q hq
    have e : (fun i => (block (gridStep b) (gridSymbol b) (m n) q i).1) = block (greedy b) (digit b) (m n) q.2.2.1 := by
      funext i; simp only [block, gridSymbol, (gridStep_iterate b i q).2.1]
    rw [e, blockVal_block hb _ hq]
    have h5 := iterate_mem_Ico b hq (m n)
    have h7 : 0 < (b⁻¹) ^ m n := by positivity
    refine ⟨⟨hq.1, hq.2.le⟩, ?_, ?_⟩
    · nlinarith [h5.1]
    · nlinarith [h5.2]
  · filter_upwards [hY] with q hq
    have e : (fun i => (block (gridStep b) (gridSymbol b) (m n) q i).2) = block (greedy b) (digit b) (m n) q.2.2.2 := by
      funext i; simp only [block, gridSymbol, (gridStep_iterate b i q).2.2]
    rw [e, blockVal_block hb _ hq]
    have h5 := iterate_mem_Ico b hq (m n)
    have h7 : 0 < (b⁻¹) ^ m n := by positivity
    refine ⟨⟨hq.1, hq.2.le⟩, ?_, ?_⟩
    · nlinarith [h5.1]
    · nlinarith [h5.2]

/-- The update by the digit is the update by the integer part, for an atomless law. -/
lemma digitLaw_eq (hb : 1 < b) {L : Law} [NullSingletonClass (ofLaw L)] {Y : ℝ} (hY : Y ∈ Ico (0 : ℝ) 1) :
    cutLaw unitZero L {v | digit b v = digit b Y} (greedy b) = updLaw b L Y := by
  have hb0 : 0 < b := by linarith
  rw [updLaw, cutLaw, cutLaw]
  congr 2
  refine Measure.restrict_congr_set ?_
  have h1 : ∀ᵐ v ∂(ofLaw L), v ∈ Icc (0 : ℝ) 1 := onLine_ae L
  filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := ofLaw L) 1)] with v hv hv1
  have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
  have h2 : ∀ {z : ℝ}, z ∈ Ico (0 : ℝ) 1 → ((digit b z).1 : ℤ) = ⌊b * z⌋ := fun {z} hz => by
    rw [digit]
    simp only [min_eq_left (Nat.floor_mono (by nlinarith [hz.2] : b * z ≤ b))]
    exact Int.natCast_floor_eq_floor (mul_nonneg hb0.le hz.1)
  refine propext ?_
  rw [← h2 hv', ← h2 hY, Fin.ext_iff]
  exact_mod_cast Iff.rfl

/-- **Continuity of the update.** -/
lemma continuousAt_updLaw {a : Law × ℝ} (h0 : ofLaw a.1 {v | ⌊b * v⌋ = ⌊b * a.2⌋} ≠ 0)
    [NullSingletonClass (ofLaw a.1)] (hbn : b ≠ 0) (hY : ∀ n : ℤ, b * a.2 ≠ n) :
    ContinuousAt (fun a : Law × ℝ => updLaw b a.1 a.2) a := by
  have hJ : MeasurableSet {r : (Law × ℝ) × ℝ | ⌊b * r.2⌋ = ⌊b * r.1.2⌋} :=
    measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop)) (Int.measurable_floor.comp (by fun_prop))
  refine continuousAt_cutLaw (A := Law × ℝ) unitZero (θ := Prod.fst) continuousAt_fst hJ
    ((measurable_greedy b).comp measurable_snd) (fun r _ => ⟨greedy_nonneg _ _, (greedy_lt_one _ _).le⟩) h0 ?_
  have hc : {v : ℝ | ∃ n : ℤ, b * v = n}.Countable := by
    refine (countable_range fun n : ℤ => (n : ℝ) / b).mono ?_
    rintro x ⟨n, hn⟩
    exact ⟨n, by simp only; rw [← hn]; field_simp⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero (ofLaw a.1))] with v hv
  have hv' : ∀ n : ℤ, b * v ≠ n := fun n hn => hv ⟨n, hn⟩
  have hfl : ∀ {z : ℝ}, (∀ n : ℤ, z ≠ n) → ∀ᶠ w in 𝓝 z, ⌊w⌋ = ⌊z⌋ := fun {z} hz => by
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le z) (hz _).symm) (Int.lt_floor_add_one z)] with w hw
    exact Int.floor_eq_iff.2 ⟨hw.1.le, hw.2⟩
  have h1 : ∀ᶠ r : (Law × ℝ) × ℝ in 𝓝 (a, v), ⌊b * r.2⌋ = ⌊b * v⌋ :=
    (by fun_prop : ContinuousAt (fun r : (Law × ℝ) × ℝ => b * r.2) (a, v)).eventually (hfl hv')
  have h2 : ∀ᶠ r : (Law × ℝ) × ℝ in 𝓝 (a, v), ⌊b * r.1.2⌋ = ⌊b * a.2⌋ :=
    (by fun_prop : ContinuousAt (fun r : (Law × ℝ) × ℝ => b * r.1.2) (a, v)).eventually (hfl hY)
  refine ⟨fun hf => ?_, ContinuousAt.comp (g := greedy b) (f := Prod.snd) (continuousAt_greedy hv') continuousAt_snd⟩
  by_cases h : ⌊b * v⌋ = ⌊b * a.2⌋
  · exact hf.2 (mem_interior_iff_mem_nhds.2 (by filter_upwards [h1, h2] with r e1 e2; exact e1.trans (h.trans e2.symm)))
  · refine (mem_closure_iff_frequently.1 hf.1) ?_
    filter_upwards [h1, h2] with r e1 e2 he
    exact h (e1.symm.trans (he.trans e2))

end NormalityBeyondPisot
