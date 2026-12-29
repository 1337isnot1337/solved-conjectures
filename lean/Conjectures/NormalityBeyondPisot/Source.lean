import Conjectures.NormalityBeyondPisot.Frostman
import Conjectures.NormalityBeyondPisot.Extension
import Conjectures.NormalityBeyondPisot.InfoTransfer
import Conjectures.NormalityBeyondPisot.GreedyEntropy
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The source process

The natural extension of an ergodic greedy map of positive entropy, the conditional law of the
point given the past digits, and the properties of the pair (conditional law, point).
-/

open MeasureTheory Filter Topology Set Real Asymptotics ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

/-- A stationary ergodic sample space `(Ω, P, S)` with a point `y` moving by the greedy map `T_a`,
its digits `E 0` and past digits `E 1, E 2, …`, and a version `lam` of the conditional law of the
point given the past digits. The entropy of the next digit given the past is positive. -/
structure DigitSource {Ω : Type*} [MeasurableSpace Ω] (a : ℝ) (P : Measure Ω) (S : Ω → Ω) (y : Ω → ℝ)
    (E : ℕ → Ω → Fin (⌊a⌋₊ + 1)) (lam : Ω → Law) : Prop where
  one_lt : 1 < a
  ergodic : Ergodic S P
  measurable_y : Measurable y
  mem : ∀ ω, y ω ∈ Ico (0 : ℝ) 1
  step : ∀ ω, y (S ω) = greedy a (y ω)
  digit : ∀ ω, E 0 ω = digit a (y ω)
  measurable_E : ∀ n, Measurable (E n)
  shift : ∀ n ω, E (n + 1) (S ω) = E n ω
  law : IsCondLaw P (history E) y lam
  entropy : 0 < H P (history E) (E 0)

section digits

lemma digs_eq_of_block {a : ℝ} (ha : 1 < a) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    digs a m v = List.ofFn fun i : Fin m => ((block (greedy a) (digit a) m v i).1 : ℕ) := by
  induction m generalizing v with
  | zero => simp [digs]
  | succ m ih =>
    have h1 := ih (iterate_mem_Ico a hv 1)
    rw [Function.iterate_one] at h1
    have h2 : ⌊a * v⌋₊ = (digit a v).1 :=
      (min_eq_left (Nat.floor_mono (by nlinarith [hv.2]))).symm
    rw [digs, h1, List.ofFn_succ, h2]
    simp [block, Function.iterate_succ_apply]

lemma block_eq_iff {a : ℝ} (ha : 1 < a) {v w : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) (hw : w ∈ Ico (0 : ℝ) 1) (m : ℕ) :
    block (greedy a) (digit a) m v = block (greedy a) (digit a) m w ↔ digs a m v = digs a m w := by
  rw [digs_eq_of_block ha hv, digs_eq_of_block ha hw, List.ofFn_inj]
  constructor
  · intro h; rw [h]
  · intro h; funext i; exact Fin.ext (congrFun h i)

end digits

namespace DigitSource

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {a : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Ω}
  {y : Ω → ℝ} {E : ℕ → Ω → Fin (⌊a⌋₊ + 1)} {lam : Ω → Law} (h : DigitSource a P S y E lam)
include h

omit [IsProbabilityMeasure P] in
lemma y_iterate (m : ℕ) (ω : Ω) : y (S^[m] ω) = (greedy a)^[m] (y ω) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', h.step, ih, Function.iterate_succ_apply']

omit [IsProbabilityMeasure P] in
lemma block_eq (m : ℕ) (ω : Ω) : block S (E 0) m ω = block (greedy a) (NormalityBeyondPisot.digit a) m (y ω) := by
  funext i; simp only [block, h.digit, h.y_iterate]

omit [IsProbabilityMeasure P] in
lemma history_le : history E ≤ mΩ := NormalityBeyondPisot.history_le h.measurable_E

omit [IsProbabilityMeasure P] in
/-- The past after `m` steps. -/
lemma past_eq (m : ℕ) : past (history E) a y m = (history E).comap S^[m] := by
  rw [comap_iterate_eq (D := E 0) (history_comap h.shift) m, past]
  congr 1
  have h1 : (fun ω => digs a m (y ω)) = (fun w : Fin m → Fin (⌊a⌋₊ + 1) => List.ofFn fun i => (w i).1)
      ∘ block S (E 0) m := by
    ext1 ω
    rw [Function.comp_apply, h.block_eq, digs_eq_of_block h.one_lt (h.mem ω)]
  refine le_antisymm ?_ ?_
  · rw [h1, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    rintro s -
    exact (Set.toFinite s).measurableSet
  · rintro _ ⟨T, -, rfl⟩
    refine ⟨(fun w : Fin m → Fin (⌊a⌋₊ + 1) => List.ofFn fun i => (w i).1) '' T, trivial, ?_⟩
    ext ω
    have hinj : Function.Injective fun w : Fin m → Fin (⌊a⌋₊ + 1) => List.ofFn fun i => (w i).1 :=
      fun w w' hw => funext fun i => Fin.ext (congrFun (List.ofFn_injective hw) i)
    change digs a m (y ω) ∈ (fun w : Fin m → Fin (⌊a⌋₊ + 1) => List.ofFn fun i => (w i).1) '' T ↔ block S (E 0) m ω ∈ T
    rw [show digs a m (y ω) = _ from congrFun h1 ω]
    exact hinj.mem_set_image

omit [IsProbabilityMeasure P] in
lemma law_iterate (m : ℕ) : IsCondLaw P (past (history E) a y m) (fun ω => (greedy a)^[m] (y ω))
    (fun ω => lam (S^[m] ω)) := by
  rw [h.past_eq]
  have := h.law.comap h.history_le h.measurable_y (h.ergodic.toMeasurePreserving.iterate m)
  have e : y ∘ S^[m] = fun ω => (greedy a)^[m] (y ω) := funext fun ω => h.y_iterate m ω
  rw [e] at this; exact this

omit [IsProbabilityMeasure P] in
lemma measurable_lam : Measurable lam := h.law.measurable.mono h.history_le le_rfl

lemma obsProb_eq (m : ℕ) :
    obsProb P (history E) (block S (E 0) m) =ᵐ[P] fun ω => (ofLaw (lam ω)).real (digCell a m (y ω)) := by
  have h1 : ∀ w : Fin m → Fin (⌊a⌋₊ + 1), ∀ᵐ ω ∂P, cp P (history E) (block S (E 0) m ⁻¹' {w}) ω
      = (ofLaw (lam ω)).real {v | v ∈ Ico (0 : ℝ) 1 ∧ block (greedy a) (NormalityBeyondPisot.digit a) m v = w} := by
    intro w
    have hB : MeasurableSet {v | v ∈ Ico (0 : ℝ) 1 ∧ block (greedy a) (NormalityBeyondPisot.digit a) m v = w} :=
      measurableSet_Ico.inter (measurable_block (measurable_greedy a) (measurable_digit a) m
        (measurableSet_singleton w))
    have e : block S (E 0) m ⁻¹' {w}
        = y ⁻¹' {v | v ∈ Ico (0 : ℝ) 1 ∧ block (greedy a) (NormalityBeyondPisot.digit a) m v = w} := by
      ext ω
      change block S (E 0) m ω = w ↔ y ω ∈ Ico (0 : ℝ) 1 ∧ _ = w
      rw [h.block_eq]; exact ⟨fun h' => ⟨h.mem ω, h'⟩, fun h' => h'.2⟩
    rw [e]
    exact h.law.cp_eq h.history_le h.measurable_y hB
  filter_upwards [ae_all_iff.2 h1] with ω h2
  rw [obsProb, h2]
  congr 1
  ext v
  simp only [mem_ofPred_eq, digCell]
  refine and_congr_right fun hv => ?_
  rw [h.block_eq, block_eq_iff h.one_lt hv (h.mem ω)]

/-- **Exponential decay** of the conditional mass of cylinders. -/
theorem exists_rate : ∃ η : ℝ, 0 < η ∧ ∀ᵐ q ∂(P.map fun ω => (lam ω, y ω)), q.2 ∈ Ico (0 : ℝ) 1 ∧
    ∀ᶠ m : ℕ in atTop, (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m)) := by
  obtain ⟨η, hη, h1⟩ := exists_decay h.ergodic (h.measurable_E 0) h.history_le (history_comap h.shift) h.entropy
  refine ⟨η, hη, ?_⟩
  have hset : MeasurableSet {q : Law × ℝ | q.2 ∈ Ico (0 : ℝ) 1 ∧
      ∀ᶠ m : ℕ in atTop, (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m))} := by
    refine (measurable_snd measurableSet_Ico).inter ?_
    have e : {q : Law × ℝ | ∀ᶠ m : ℕ in atTop, (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m))}
        = ⋃ m₀ : ℕ, ⋂ m : ℕ, ⋂ _ : m₀ ≤ m, {q | (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m))} := by
      ext q; simp [eventually_atTop]
    change MeasurableSet {q : Law × ℝ | ∀ᶠ m : ℕ in atTop,
      (ofLaw q.1).real (digCell a m q.2) ≤ exp (-(η * m))}
    rw [e]
    exact .iUnion fun _ => .iInter fun m => .iInter fun _ => measurable_digCell_mass a m measurableSet_Iic
  refine (ae_map_iff (h.measurable_lam.prodMk h.measurable_y).aemeasurable hset).2 ?_
  filter_upwards [h1, ae_all_iff.2 h.obsProb_eq] with ω h1 h2
  refine ⟨h.mem ω, h1.mono fun m hm => ?_⟩
  rw [← h2 m]; exact hm

lemma atomless_lam : ∀ᵐ L ∂(P.map lam), NullSingletonClass (ofLaw L) := by
  obtain ⟨η, hη, h1⟩ := h.exists_rate
  rw [h.law.joint h.history_le h.measurable_y] at h1
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) h.measurable_lam.aemeasurable).2 inferInstance
  exact (Measure.ae_ae_of_ae_compProd h1).mono fun L hL => atomless_of_decay hη hL

lemma atomless_y : NullSingletonClass (P.map y) := by
  refine ⟨fun v => ?_⟩
  have h1 := h.law.law univ .univ {v} (measurableSet_singleton v)
  rw [univ_inter, setLIntegral_univ] at h1
  rw [Measure.map_apply h.measurable_y (measurableSet_singleton v), h1]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_of_ae_map h.measurable_lam.aemeasurable h.atomless_lam] with ω hω
  exact measure_singleton v

/-- **The conditional law carries little information about the cells of the point.** -/
theorem info_isLittleO : (fun n : ℕ => info (P.map fun ω => (lam ω, y ω))
    (MeasurableSpace.comap Prod.fst inferInstance) ⊥ (fun q => cell n q.2)) =o[atTop] fun n : ℕ => (n : ℝ) := by
  have ha0 : 0 < a := by linarith [h.one_lt]
  have hla : 0 < log a := log_pos h.one_lt
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hSm := h.ergodic.toMeasurePreserving
  have hE0 := h.measurable_E 0
  have hle := h.history_le
  have hlamle : MeasurableSpace.comap lam inferInstance ≤ history E := h.law.measurable.comap_le
  obtain ⟨h1, -⟩ := info_past_isLittleO hSm hE0 hle (history_comap h.shift)
    (measurable_lastSymbols h.measurable_E) lastSymbols_mono iSup_lastSymbols (block_eq_lastSymbols h.shift)
  set m : ℕ → ℕ := fun n => ⌈log 2 / log a * n⌉₊ with hm
  have hmt : Tendsto m atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have hmO : (fun n : ℕ => (m n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine IsBigO.of_bound (log 2 / log a + 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ log 2 / log a * n)).le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    change ((⌈log 2 / log a * n⌉₊ : ℕ) : ℝ) ≤ _
    rw [add_mul]; linarith
  have h2 : (fun n : ℕ => info P (history E) ⊥ (block S (E 0) (m n))) =o[atTop] fun n : ℕ => (n : ℝ) :=
    (h1.comp_tendsto hmt).trans_isBigO hmO
  have h3 : (fun n : ℕ => info P (history E) ⊥ (block S (E 0) (m n)) + log 4) =o[atTop] fun n : ℕ => (n : ℝ) :=
    h2.add (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)))
  refine (IsBigO.of_norm_le fun n => ?_).trans_isLittleO h3
  have hjm : Measurable fun ω => (lam ω, y ω) := h.measurable_lam.prodMk h.measurable_y
  have hprob := (Measure.isProbabilityMeasure_map_iff (μ := P) hjm.aemeasurable).2 inferInstance
  have hcm : Measurable fun q : Law × ℝ => cell n q.2 := (measurable_cell n).comp measurable_snd
  have hfst : MeasurableSpace.comap (Prod.fst : Law × ℝ → Law) inferInstance
      ≤ (inferInstance : MeasurableSpace (Law × ℝ)) :=
    measurable_fst.comap_le
  rw [Real.norm_of_nonneg (info_nonneg bot_le hfst hcm)]
  have hmp : MeasurePreserving (fun ω => (lam ω, y ω)) P (P.map fun ω => (lam ω, y ω)) := ⟨hjm, rfl⟩
  have hcy : Measurable fun ω => cell n (y ω) := (measurable_cell n).comp h.measurable_y
  have e1 : info (P.map fun ω => (lam ω, y ω)) (MeasurableSpace.comap Prod.fst inferInstance) ⊥
      (fun q => cell n q.2) = info P (MeasurableSpace.comap lam inferInstance) ⊥ fun ω => cell n (y ω) := by
    rw [info, info, ← H_comap hmp bot_le hcm, ← H_comap hmp (sup_le bot_le hfst) hcm,
      MeasurableSpace.comap_sup, MeasurableSpace.comap_bot, MeasurableSpace.comap_comp]; rfl
  rw [e1]
  have h4 : info P (MeasurableSpace.comap lam inferInstance) ⊥ (fun ω => cell n (y ω))
      ≤ info P (history E) ⊥ fun ω => cell n (y ω) := by
    rw [info, info]
    exact sub_le_sub_left (H_anti (sup_le_sup_left hlamle _) (sup_le bot_le hle) hcy) _
  refine h4.trans ?_
  have hBm := measurable_block hSm.measurable hE0 (m n)
  have hap : ∀ ω, y ω ∈ Icc (0 : ℝ) 1 ∧ blockVal a (m n) (block S (E 0) (m n) ω) ≤ y ω ∧
      y ω ≤ blockVal a (m n) (block S (E 0) (m n) ω) + (2⁻¹) ^ n := by
    intro ω
    have hy := h.mem ω
    have h5 := iterate_mem_Ico a hy (m n)
    have h6 : (a⁻¹) ^ m n ≤ (2⁻¹ : ℝ) ^ n := by
      have h7 : log 2 / log a * n ≤ m n := Nat.le_ceil _
      have h8 : log 2 * n ≤ m n * log a := by
        have := mul_le_mul_of_nonneg_right h7 hla.le
        have e : log 2 / log a * n * log a = log 2 * n := by field_simp
        linarith
      rw [inv_pow, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
      linarith
    have h7 : 0 < (a⁻¹) ^ m n := by positivity
    rw [h.block_eq, blockVal_block h.one_lt _ hy]
    refine ⟨⟨hy.1, hy.2.le⟩, ?_, ?_⟩
    · nlinarith [h5.1]
    · nlinarith [h5.2]
  refine le_trans ?_ (info_cells_le (P := P) (n := n) bot_le hle h.measurable_y h.measurable_y hBm
    (blockVal a (m n)) (blockVal a (m n)) (Eventually.of_forall hap) (Eventually.of_forall hap))
  exact info_comp_le (P := P) bot_le hle (hcy.prodMk hcy) Prod.fst

end DigitSource

end NormalityBeyondPisot
