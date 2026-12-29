import Conjectures.NormalityBeyondPisot.StationaryInfo
import Conjectures.NormalityBeyondPisot.Phase
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# The schedule of an irrational rotation

The number of turns of the phase `t ↦ t + 1 - l ⌊(t + 1) / l⌋`. The schedule of the first `m` turns
has at most `m + 2` values and the full future schedule determines the phase.
-/

open MeasureTheory Filter Topology Set Real

namespace NormalityBeyondPisot

lemma measurable_iSup_real {Ω : Type*} {_ : MeasurableSpace Ω} {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω => ⨆ i, f i ω := Measurable.iSup hf

/-- The rotation numbers are dense. -/
lemma exists_rot_mem {l : ℝ} (hl : 0 < l) (hirr : Irrational l) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ l) : ∃ k : ℕ, rot l k ∈ Ioo s t := by
  have hfact : Fact (0 < l) := ⟨hl⟩
  have hirr' : Irrational (1 / l) := by rw [one_div]; exact hirr.inv
  have h1 : DenseRange (fun n : ℕ => n • ((1 : ℝ) : AddCircle l)) :=
    denseRange_zsmul_iff_nsmul.1 (AddCircle.denseRange_zsmul_coe_iff.2 hirr')
  have hopen : IsOpen (((↑) : ℝ → AddCircle l) '' Ioo s t) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨k, x, hx, hk⟩ := h1.exists_mem_open hopen ⟨_, (s + t) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  refine ⟨k, ?_⟩
  have h2 : ((x : ℝ) : AddCircle l) = ((rot l k : ℝ) : AddCircle l) := by
    rw [hk]
    have e : ((⌊(k : ℝ) / l⌋₊ * l : ℝ) : AddCircle l) = 0 := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
    change k • ((1 : ℝ) : AddCircle l) = _
    rw [rot, AddCircle.coe_sub, e, sub_zero, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one]
  have h3 := rot_mem hl k
  have h4 : rot l k < l := by
    have h5 : (k : ℝ) / l < ⌊(k : ℝ) / l⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hl] at h5
    rw [rot]; linarith
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by constructor <;> linarith [hx.1, hx.2])
    ⟨h3.1, by linarith⟩] at h2
  rw [← h2]; exact hx

/-- The number of turns in one step from the phase `t`. -/
noncomputable def turns (l t : ℝ) : ℕ := ⌊(t + 1) / l⌋₊

/-- The number of turns in the first `i` steps from the phase `t`. -/
noncomputable def total (l t : ℝ) (i : ℕ) : ℕ := ⌊(t + i) / l⌋₊

/-- The threshold of the phase for an additional turn in the first `i` steps. -/
noncomputable def thr (l : ℝ) (i : ℕ) : ℝ := l - rot l i

variable {l : ℝ} (hl : 0 < l)
include hl

omit hl in
lemma measurable_turns : Measurable (turns l) :=
  Nat.measurable_floor.comp ((measurable_id.add_const 1).div_const l)

lemma total_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) l) (i : ℕ) :
    total l t i = ⌊(i : ℝ) / l⌋₊ + if thr l i ≤ t then 1 else 0 := by
  have h1 := Nat.floor_le (by positivity : 0 ≤ (i : ℝ) / l)
  have h2 := Nat.lt_floor_add_one ((i : ℝ) / l)
  rw [le_div_iff₀ hl] at h1
  rw [div_lt_iff₀ hl] at h2
  have h0 : 0 ≤ (t + i) / l := div_nonneg (by linarith [ht.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) hl.le
  rw [total, Nat.floor_eq_iff h0, le_div_iff₀ hl, div_lt_iff₀ hl]
  split_ifs with h
  · rw [thr, rot] at h; push_cast; constructor <;> linarith [ht.2]
  · rw [thr, rot] at h; push_cast; constructor <;> linarith [ht.1]

lemma total_mono (t : ℝ) : Monotone (total l t) := fun i j hij => by
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact Nat.floor_mono (by gcongr)

lemma total_zero {t : ℝ} (ht : t ∈ Ico (0 : ℝ) l) : total l t 0 = 0 := by
  rw [total, Nat.floor_eq_zero, div_lt_one hl]; simpa using ht.2

lemma turns_total (t : ℝ) (i : ℕ) :
    turns l (t + i - total l t i * l) + total l t i = total l t (i + 1) := by
  have e : (t + i - total l t i * l + 1) / l = (t + (i + 1 : ℕ)) / l - total l t i := by
    push_cast; field_simp; ring
  rw [turns, e, Nat.floor_sub_natCast]
  exact Nat.sub_add_cancel (total_mono hl t (Nat.le_succ i))

lemma phase_mem_Ico {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : t + i - total l t i * l ∈ Ico (0 : ℝ) l := by
  have h1 : (total l t i : ℝ) ≤ (t + i) / l := Nat.floor_le (by positivity)
  have h2 : (t + i) / l < total l t i + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hl] at h1
  rw [div_lt_iff₀ hl] at h2
  constructor <;> linarith

/-- The first `m` partial sums of the schedule are determined by the number of passed thresholds. -/
lemma total_eq_of_card {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) l) (ht' : t' ∈ Ico (0 : ℝ) l) {m : ℕ}
    (h : ((Finset.range (m + 1)).filter fun i => thr l i ≤ t).card
      = ((Finset.range (m + 1)).filter fun i => thr l i ≤ t').card) {i : ℕ} (hi : i ≤ m) :
    total l t i = total l t' i := by
  have key : ∀ {t t' : ℝ}, t ≤ t' → ((Finset.range (m + 1)).filter fun i => thr l i ≤ t).card
      = ((Finset.range (m + 1)).filter fun i => thr l i ≤ t').card → (thr l i ≤ t ↔ thr l i ≤ t') := by
    intro t t' htt h
    have h1 := Finset.eq_of_subset_of_card_le (s := (Finset.range (m + 1)).filter fun i => thr l i ≤ t)
      (t := (Finset.range (m + 1)).filter fun i => thr l i ≤ t')
      (Finset.monotone_filter_right _ fun i _ hi => le_trans hi htt) h.ge
    have h2 := Finset.ext_iff.1 h1 i
    simpa [Nat.lt_succ_of_le hi] using h2
  rw [total_eq hl ht, total_eq hl ht']
  rcases le_total t t' with htt | htt
  · simp only [key htt h]
  · simp only [key htt h.symm]

/-- The phase is the supremum of the thresholds passed by it. -/
lemma phase_eq_iSup (hirr : Irrational l) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) l) :
    ⨆ i : ℕ, (if ⌊(i : ℝ) / l⌋₊ < total l t i then thr l i else 0) = t := by
  have hle : ∀ i : ℕ, (if ⌊(i : ℝ) / l⌋₊ < total l t i then thr l i else 0) ≤ t := by
    intro i
    split_ifs with h
    · by_contra h1
      rw [total_eq hl ht, ite_eq_right h1] at h; omega
    · exact ht.1
  refine le_antisymm (ciSup_le hle) (le_of_forall_lt_imp_le_of_dense fun s hs => ?_)
  rcases lt_or_ge s 0 with h0 | h0
  · refine le_trans h0.le (le_trans ?_ (le_ciSup ⟨t, by rintro _ ⟨i, rfl⟩; exact hle i⟩ 0))
    split_ifs with h
    · have := rot_mem hl 0; rw [thr]; linarith [this.2]
    · exact le_rfl
  · obtain ⟨k, hk⟩ := exists_rot_mem hl hirr (s := l - t) (t := l - s) (by linarith [ht.2]) (by linarith)
      (by linarith)
    refine le_trans ?_ (le_ciSup ⟨t, by rintro _ ⟨i, rfl⟩; exact hle i⟩ k)
    have h1 : thr l k ≤ t := by rw [thr]; linarith [hk.1]
    rw [ite_eq_left (by rw [total_eq hl ht, ite_eq_left h1]; omega), thr]
    linarith [hk.2]

section system

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Ω} {t : Ω → ℝ}
  (hS : MeasurePreserving S P P) (ht : Measurable t) (hmem : ∀ᵐ ω ∂P, t ω ∈ Ico (0 : ℝ) l)
  (hstep : ∀ ω, t (S ω) = t ω + 1 - turns l (t ω) * l)

omit [IsProbabilityMeasure P] mΩ in
include hstep in
lemma iterate_phase {ω : Ω} (hω : t ω ∈ Ico (0 : ℝ) l) (i : ℕ) :
    t (S^[i] ω) = t ω + i - total l (t ω) i * l := by
  induction i with
  | zero => rw [total_zero hl hω]; simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', hstep, ih, ← turns_total hl (t ω) i]
    push_cast; ring

/-- The bounded number of turns. -/
noncomputable def turnSymbol (l t : ℝ) : Fin (⌊(l + 1) / l⌋₊ + 1) :=
  ⟨min (turns l t) ⌊(l + 1) / l⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

omit hl in
lemma measurable_turnSymbol : Measurable (turnSymbol l) :=
  (measurable_of_countable fun n : ℕ => (⟨min n ⌊(l + 1) / l⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
    Fin (⌊(l + 1) / l⌋₊ + 1))).comp measurable_turns

lemma turnSymbol_val {t : ℝ} (ht : t ≤ l) : (turnSymbol l t).1 = turns l t :=
  min_eq_left (Nat.floor_mono (by gcongr))

omit [IsProbabilityMeasure P] mΩ in
include hstep in
lemma turnSymbol_iterate {ω : Ω} (hω : t ω ∈ Ico (0 : ℝ) l) (i : ℕ) :
    (turnSymbol l (t (S^[i] ω))).1 + total l (t ω) i = total l (t ω) (i + 1) := by
  rw [iterate_phase hl hstep hω, turnSymbol_val hl (phase_mem_Ico hl hω.1 i).2.le, turns_total hl (t ω)]

omit [IsProbabilityMeasure P] mΩ in
include hstep in
lemma sum_turnSymbol {ω : Ω} (hω : t ω ∈ Ico (0 : ℝ) l) (i : ℕ) :
    ∑ j ∈ Finset.range i, (turnSymbol l (t (S^[j] ω))).1 = total l (t ω) i := by
  induction i with
  | zero => rw [total_zero hl hω]; rfl
  | succ i ih => rw [Finset.sum_range_succ, ih, add_comm]; exact turnSymbol_iterate hl hstep hω i

/-- The schedule observables. -/
noncomputable def sched (l : ℝ) (S : Ω → Ω) (t : Ω → ℝ) (r : ℕ) : Ω → (Fin r → Fin (⌊(l + 1) / l⌋₊ + 1)) :=
  block S (fun ω => turnSymbol l (t ω)) r

include hS ht in
omit hl [IsProbabilityMeasure P] in
lemma measurable_sched (r : ℕ) : Measurable (sched l S t r) :=
  measurable_block hS.measurable (measurable_turnSymbol.comp ht) r

include hS ht hmem hstep in
/-- Words of the schedule have logarithmic entropy. -/
lemma H_sched_le (r m : ℕ) : H P ⊥ (block S (sched l S t r) m) ≤ log ((m + r + 2 : ℕ) : ℝ) := by
  classical
  set N : Ω → Fin (m + r + 2) := fun ω =>
    ⟨((Finset.range (m + r + 1)).filter fun i => thr l i ≤ t ω).card, by
      have := Finset.card_filter_le (Finset.range (m + r + 1)) fun i => thr l i ≤ t ω
      rw [Finset.card_range] at this; omega⟩ with hN
  have hNm : Measurable N := by
    have h1 : Measurable fun s : ℝ => ((Finset.range (m + r + 1)).filter fun i => thr l i ≤ s).card := by
      have e : (fun s : ℝ => ((Finset.range (m + r + 1)).filter fun i => thr l i ≤ s).card)
          = fun s => ∑ i ∈ Finset.range (m + r + 1), if thr l i ≤ s then 1 else 0 := by
        ext s; rw [Finset.card_filter]
      rw [e]
      exact Finset.measurable_sum _ fun i _ => Measurable.ite measurableSet_Ici measurable_const measurable_const
    exact measurable_iff_comap_le.2 (by
      refine Measurable.comap_le ?_
      refine measurable_to_countable' fun j => ?_
      have e : N ⁻¹' {j} = t ⁻¹' ((fun s : ℝ =>
          ((Finset.range (m + r + 1)).filter fun i => thr l i ≤ s).card) ⁻¹' {j.1}) := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, hN, Fin.ext_iff]
      rw [e]
      exact ht (h1 (measurableSet_singleton _)))
  have hBm := measurable_block hS.measurable (measurable_sched (l := l) hS ht r) m
  have key : ∀ ω ω', t ω ∈ Ico (0 : ℝ) l → t ω' ∈ Ico (0 : ℝ) l → N ω = N ω' →
      block S (sched l S t r) m ω = block S (sched l S t r) m ω' := by
    intro ω ω' h h' hNN
    have h1 : ∀ i ≤ m + r, total l (t ω) i = total l (t ω') i := fun i hi =>
      total_eq_of_card hl h h' (congrArg Fin.val hNN) hi
    funext i j
    simp only [block, sched]
    refine Fin.ext ?_
    have h2 := turnSymbol_iterate hl hstep h (j + i)
    have h3 := turnSymbol_iterate hl hstep h' (j + i)
    rw [Function.iterate_add_apply] at h2 h3
    rw [h1 _ (by omega), h1 _ (by omega)] at h2
    omega
  have hne : Nonempty Ω := P.nonempty_of_neZero
  set g : Fin (m + r + 2) → (Fin m → Fin r → Fin (⌊(l + 1) / l⌋₊ + 1)) := fun j =>
    if hj : ∃ ω, t ω ∈ Ico (0 : ℝ) l ∧ N ω = j then block S (sched l S t r) m hj.choose
    else fun _ _ => 0 with hg
  have hfac : block S (sched l S t r) m =ᵐ[P] fun ω => g (N ω) := by
    filter_upwards [hmem] with ω hω
    have hj : ∃ ω', t ω' ∈ Ico (0 : ℝ) l ∧ N ω' = N ω := ⟨ω, hω, rfl⟩
    simp only [hg, dite_eq_left hj]
    exact key _ _ hω hj.choose_spec.1 hj.choose_spec.2.symm
  rw [H_congr_ae hfac]
  refine (H_comp_le bot_le hNm g).trans ((H_le_log bot_le hNm).trans_eq ?_)
  rw [Fintype.card_fin]

include hS ht hmem hstep in
/-- **The phase carries a sublinear amount of information** about the observations of the system. -/
theorem info_phase_isLittleO (hirr : Irrational l) {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {D : Ω → ι} (hD : Measurable D) :
    (fun m : ℕ => info P (MeasurableSpace.comap t inferInstance) ⊥ (block S D m))
      =o[atTop] fun m : ℕ => (m : ℝ) := by
  have hUm := measurable_sched (l := l) hS ht
  set 𝓤 := fun r : ℕ => MeasurableSpace.comap (sched l S t r) inferInstance with h𝓤
  have h𝓤le : ⨆ r, 𝓤 r ≤ mΩ := iSup_le fun r => (hUm r).comap_le
  have h1 := info_block_isLittleO (P := P) hS hD (𝓛 := ⊥) bot_le (by rw [MeasurableSpace.comap_bot]; exact bot_le)
    (U := sched l S t) hUm
    (monotone_nat_of_le_succ fun r => by
      have := block_shift_le (S := S) (D := fun ω => turnSymbol l (t ω)) (i := 0) (d := r) (j := r + 1) (by omega)
      exact this)
    (by
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun r => le_trans ?_ (le_iSup _ (r + 1))
      rw [MeasurableSpace.comap_comp]
      exact block_shift_le (S := S) (D := fun ω => turnSymbol l (t ω)) (i := 1) (d := r) (j := r + 1) (by omega))
    (fun r => by
      have h2 : (fun m : ℕ => log ((m + r + 2 : ℕ) : ℝ)) =o[atTop] fun m : ℕ => (m : ℝ) := by
        have h3 : (fun m : ℕ => log ((m + r + 2 : ℕ) : ℝ)) =o[atTop] fun m : ℕ => ((m + r + 2 : ℕ) : ℝ) :=
          isLittleO_log_id_atTop.comp_tendsto
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (r + 2)))
        refine h3.trans_isBigO (Asymptotics.IsBigO.of_bound (r + 3) ?_)
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        push_cast
        nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      refine (Asymptotics.IsBigO.of_norm_le fun m => ?_).trans_isLittleO h2
      rw [Real.norm_of_nonneg (H_nonneg bot_le (measurable_block hS.measurable (hUm r) m))]
      exact H_sched_le hl hS ht hmem hstep r m)
  refine (Asymptotics.IsBigO.of_norm_le fun m => ?_).trans_isLittleO h1
  have hBm := measurable_block hS.measurable hD m
  rw [Real.norm_of_nonneg (info_nonneg bot_le ht.comap_le hBm), info, info]
  refine sub_le_sub_left ?_ _
  -- the phase is determined by the schedule
  set t' : Ω → ℝ := fun ω => ⨆ i : ℕ, (if ⌊(i : ℝ) / l⌋₊ < ∑ j : Fin i, (sched l S t i ω j).1 then thr l i else 0)
    with ht'
  have hm𝓤 : Measurable[⨆ r, 𝓤 r] t' := by
    refine measurable_iSup_real fun i => ?_
    have h2 : Measurable fun w : Fin i → Fin (⌊(l + 1) / l⌋₊ + 1) =>
        (if ⌊(i : ℝ) / l⌋₊ < ∑ j : Fin i, (w j).1 then thr l i else 0) := measurable_of_countable _
    exact (h2.comp (comap_measurable (sched l S t i))).mono (le_iSup 𝓤 i) le_rfl
  have hae : t =ᵐ[P] t' := by
    filter_upwards [hmem] with ω hω
    rw [ht', ← phase_eq_iSup hl hirr hω]
    refine congrArg _ (funext fun i => ?_)
    have : ∑ j : Fin i, (sched l S t i ω j).1 = total l (t ω) i := by
      rw [← sum_turnSymbol hl hstep hω i, Finset.sum_range]; rfl
    rw [this]
  rw [H_sup_congr bot_le hBm ht (hm𝓤.mono h𝓤le le_rfl) hae]
  exact H_anti (sup_le_sup_left hm𝓤.comap_le _) (sup_le bot_le h𝓤le) hBm

end system

end NormalityBeyondPisot
