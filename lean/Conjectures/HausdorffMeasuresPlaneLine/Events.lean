import Conjectures.HausdorffMeasuresPlaneLine.Tree

/-!
# Probabilities of exceptional events

Along almost every branch the limit point lies in all but finitely many of the pieces, and
exceptional sets of small area have small mass.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

theorem ofReal_ar {A : Set ℂ} (h : volume A ≠ ∞) : ENNReal.ofReal (ar A) = volume A :=
  ofReal_measureReal h

namespace Sys

variable {ι : Type*} {T : ι → Test} (S : Sys T)

/-- The limit point is conditionally distributed as the limit point of a chain that starts at the
state of level `i`, given everything that does not involve the branch after level `i`. -/
theorem prob_split (i : ℕ) (z : ℕ → I) {β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {Q : (List ℕ → U) → β} (hQ : Measurable Q)
    (hdep : ∀ ω ω', (∀ σ, (∀ k, S.pre z (i + k + 1) ≠ σ) → ω σ = ω' σ) → Q ω = Q ω')
    {A : β → Set ℂ} (hA : ∀ b, MeasurableSet (A b)) :
    PO {ω | S.pt ω z ∈ A (Q ω)} ≤
      ∫⁻ ω, 2 * ENNReal.ofReal (S.Psi i (S.sta ω z i) (A (Q ω))) ∂PO := by
  have hg : Function.Injective fun k => S.pre z (i + k + 1) := fun a b h => by
    have := congrArg List.length h
    simp only [length_pre] at this
    omega
  let H : St × β → (ℕ → U) → ℝ≥0∞ := fun b u =>
    {x : ℂ | x ∈ A b.2}.indicator 1 (S.run i b.1 u)
  have hH : Measurable fun p : (St × β) × (ℕ → U) => H p.1 p.2 := by
    refine measurable_from_prod_countable_right fun b => ?_
    exact (measurable_one.indicator (hA b.2)).comp (S.measurable_run_right i b.1)
  have hs : Measurable fun ω => S.sta ω z i := S.measurable_node _
  have h1 := lintegral_split volume hg (F := fun ω => (S.sta ω z i, Q ω)) (hs.prodMk hQ)
    (fun ω ω' h => by
      have h' : ∀ σ, (∀ k, S.pre z (i + k + 1) ≠ σ) → ω σ = ω' σ :=
        fun σ hσ => h σ (by rintro ⟨k, hk⟩; exact hσ k hk)
      refine Prod.ext (S.node_congr _ fun ρ _ hρ => h' ρ fun k hk => ?_) (hdep ω ω' h')
      have := hρ.length_le
      rw [← hk, length_pre, length_pre] at this
      omega) hH
  have hm : MeasurableSet {ω | S.pt ω z ∈ A (Q ω)} := by
    have h2 : Measurable fun p : β × ℂ => (A p.1).indicator (1 : ℂ → ℝ≥0∞) p.2 :=
      measurable_from_prod_countable_right fun b => measurable_one.indicator (hA b)
    have h3 := (h2.comp (hQ.prodMk (S.measurable_pt_left z))) (measurableSet_singleton 1)
    convert h3 using 1
    ext ω
    by_cases h : S.pt ω z ∈ A (Q ω) <;> simp [h]
  have h2 : PO {ω | S.pt ω z ∈ A (Q ω)} =
      ∫⁻ ω, H (S.sta ω z i, Q ω) (fun k => ω (S.pre z (i + k + 1))) ∂PO := by
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun ω => ?_
    simp only [H, ← S.pt_eq ω z i]; rfl
  rw [h2, h1]
  refine lintegral_mono fun ω => ?_
  refine le_trans (le_of_eq ?_) (S.law_run_le (S.sta_V ω z i) (hA (Q ω)))
  have h3 : MeasurableSet {u | S.run i (S.sta ω z i) u ∈ A (Q ω)} :=
    S.measurable_run_right i (S.sta ω z i) (hA (Q ω))
  rw [← lintegral_indicator_one h3]
  rfl

theorem lintegral_sta (i : ℕ) (z : ℕ → I) (φ : St → ℝ≥0∞) :
    ∫⁻ ω, φ (S.sta ω z i) ∂PO = ∑ st ∈ S.sts i, PO {ω | S.sta ω z i = st} * φ st := by
  have hs : Measurable fun ω => S.sta ω z i := S.measurable_node _
  have h1 : ∀ ω, φ (S.sta ω z i) =
      ∑ st ∈ S.sts i, {ω | S.sta ω z i = st}.indicator (fun _ => φ st) ω := fun ω => by
    rw [Finset.sum_eq_single_of_mem _ (S.sta_V ω z i).mem_sts]
    · simp
    · intro b _ hb
      exact indicator_of_notMem (fun h => hb h.symm) _
  have hm : ∀ st, MeasurableSet {ω | S.sta ω z i = st} := fun st => hs (measurableSet_singleton st)
  simp only [h1]
  rw [lintegral_finsetSum _ fun st _ => measurable_const.indicator (hm st)]
  refine Finset.sum_congr rfl fun st _ => ?_
  rw [lintegral_indicator_const (hm st), mul_comm]

/-- The product measure for the tree and the branch. -/
noncomputable abbrev PP : Measure ((List ℕ → U) × (ℕ → I)) := PO.prod PZ

theorem prob_prod_le {A : Set ((List ℕ → U) × (ℕ → I))} (hA : MeasurableSet A) {c : ℝ≥0∞}
    (h : ∀ z, PO {ω | (ω, z) ∈ A} ≤ c) : PP A ≤ c := by
  rw [Measure.prod_apply_symm hA]
  calc ∫⁻ z, PO ((fun ω => (ω, z)) ⁻¹' A) ∂PZ ≤ ∫⁻ _, c ∂PZ := lintegral_mono h
    _ = c := by simp

theorem measurableSet_pt_mem (i : ℕ) {A : St → Set ℂ} (hA : ∀ b, MeasurableSet (A b)) :
    MeasurableSet {p : (List ℕ → U) × (ℕ → I) | S.pt p.1 p.2 ∈ A (S.sta p.1 p.2 i)} := by
  have h2 : Measurable fun p : St × ℂ => (A p.1).indicator (1 : ℂ → ℝ≥0∞) p.2 :=
    measurable_from_prod_countable_right fun b => measurable_one.indicator (hA b)
  have h3 := (h2.comp ((S.measurable_sta i).prodMk S.measurable_pt)) (measurableSet_singleton 1)
  convert h3 using 1
  ext p
  by_cases h : S.pt p.1 p.2 ∈ A (S.sta p.1 p.2 i) <;> simp [h]

theorem mul_Psi_compl_le (i : ℕ) (st : St) :
    ar (S.P i st) * S.Psi i st (S.P i st)ᶜ ≤ defect (S.n (i + 1)) (S.P i st) := by
  rw [Core.Psi, defect, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hc := ar_cell_pos (S.n (i + 1)) c
  have hf := volume_cell_ne_top (S.n (i + 1)) c
  have h1 : ar (cell (S.n (i + 1)) c ∩ S.P i st) ≤ ar (cell (S.n (i + 1)) c) :=
    ar_mono inter_subset_left hf
  have h2 : ar (cell (S.n (i + 1)) c \ S.P i st) ≤ ar (cell (S.n (i + 1)) c) :=
    ar_mono sdiff_subset hf
  rw [← sdiff_eq]
  have h3 := ar_nonneg (cell (S.n (i + 1)) c ∩ S.P i st)
  have h4 := ar_nonneg (cell (S.n (i + 1)) c \ S.P i st)
  by_cases h0 : ar (S.P i st) = 0
  · rw [h0, zero_mul]; exact le_min h3 h4
  have h5 : ar (S.P i st) * (ar (cell (S.n (i + 1)) c ∩ S.P i st) / ar (S.P i st) *
      (ar (cell (S.n (i + 1)) c \ S.P i st) / ar (cell (S.n (i + 1)) c))) =
      ar (cell (S.n (i + 1)) c ∩ S.P i st) * ar (cell (S.n (i + 1)) c \ S.P i st) /
        ar (cell (S.n (i + 1)) c) := by field_simp
  rw [h5, div_le_iff₀ hc]
  refine (le_min ?_ ?_).trans_eq (min_mul_of_nonneg _ _ hc.le).symm
  · exact mul_le_mul_of_nonneg_left h2 h3
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 h4

private theorem summable_aux (c : ℝ≥0∞) (hc : c ≠ ∞) :
    ∑' i : ℕ, c * ENNReal.ofReal ((1 / 2) ^ i) ≠ ∞ := by
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top hc ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
  exact ENNReal.ofReal_ne_top

theorem ae_eventually_of_le {A : Type*} [MeasurableSpace A] {μ : Measure A} {E : ℕ → Set A}
    (c : ℝ≥0∞) (hc : c ≠ ∞) (h : ∀ i, μ (E i) ≤ c * ENNReal.ofReal ((1 / 2) ^ i)) :
    ∀ᵐ x ∂μ, ∀ᶠ i in atTop, x ∉ E i :=
  ae_eventually_notMem (ne_top_of_le_ne_top (summable_aux c hc) (ENNReal.tsum_le_tsum h))

/-- Almost surely the limit point lies in all but finitely many of its pieces. -/
theorem ae_mem_piece : ∀ᵐ p ∂PP, ∀ᶠ i in atTop, S.pt p.1 p.2 ∈ S.P i (S.sta p.1 p.2 i) := by
  classical
  let A : ℕ → St → Set ℂ := fun i st => if st.2 ≤ (S.F i).K then (S.P i st)ᶜ else ∅
  have hA : ∀ i st, MeasurableSet (A i st) := fun i st => by
    by_cases h : st.2 ≤ (S.F i).K
    · simp only [A, h, ite_true]; exact (S.measurableSet_P h).compl
    · simp only [A, h, ite_false]; exact MeasurableSet.empty
  have h1 : ∀ i, PP {p | S.pt p.1 p.2 ∈ A i (S.sta p.1 p.2 i)} ≤
      4 * ENNReal.ofReal ((1 / 2) ^ i) := by
    intro i
    refine prob_prod_le (S.measurableSet_pt_mem i (hA i)) fun z => ?_
    refine (S.prob_split i z (Q := fun ω => S.sta ω z i) (S.measurable_node _) (fun ω ω' h =>
      S.node_congr _ fun ρ _ hρ => h ρ fun k hk => ?_) (hA i)).trans ?_
    · have := hρ.length_le
      rw [← hk, length_pre, length_pre] at this
      omega
    rw [S.lintegral_sta i z fun st => 2 * ENNReal.ofReal (S.Psi i st (A i st))]
    calc _ ≤ ∑ st ∈ S.sts i, 4 * ENNReal.ofReal (defect (S.n (i + 1)) (S.P i st)) := by
          refine Finset.sum_le_sum fun st hst => ?_
          have hA' : A i st = (S.P i st)ᶜ := by simp only [A, (S.mem_sts.1 hst).2, ite_true]
          rw [hA']
          calc _ ≤ 2 * ENNReal.ofReal (ar (S.P i st)) *
                (2 * ENNReal.ofReal (S.Psi i st (S.P i st)ᶜ)) :=
                mul_le_mul_left (S.prob_sta_le z i hst) _
            _ = 4 * ENNReal.ofReal (ar (S.P i st) * S.Psi i st (S.P i st)ᶜ) := by
                rw [ENNReal.ofReal_mul (ar_nonneg _)]; ring
            _ ≤ _ := mul_le_mul_right (ENNReal.ofReal_le_ofReal (S.mul_Psi_compl_le i st)) _
      _ ≤ 4 * ENNReal.ofReal ((1 / 2) ^ i) := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => defect_nonneg _ _]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (S.split i)) _
  filter_upwards [ae_eventually_of_le 4 (by norm_num) h1] with p hp
  filter_upwards [hp] with i hi
  have h2 := (S.sta_V p.1 p.2 i).2.1
  simp only [A, h2, ite_true, notMem_compl_iff] at hi
  exact hi

/-- Almost surely the limit point lies in the half-open squares. -/
theorem ae_mem_cell : ∀ᵐ p ∂PP, ∀ i, S.pt p.1 p.2 ∈ cell (S.n i) (S.sta p.1 p.2 i).1 := by
  let B : Set ℂ := ⋃ n : ℕ, ⋃ k : ℕ, {x : ℂ | x.re = k / 2 ^ n} ∪ {x : ℂ | x.im = k / 2 ^ n}
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k =>
    (measurableSet_eq_fun Complex.measurable_re measurable_const).union
      (measurableSet_eq_fun Complex.measurable_im measurable_const)
  have hB : volume B = 0 := by
    refine measure_iUnion_null fun n => measure_iUnion_null fun k => measure_union_null ?_ ?_
    · have h : {x : ℂ | x.re = k / 2 ^ n} = Complex.measurableEquivRealProd ⁻¹'
          ({(k / 2 ^ n : ℝ)} ×ˢ univ) := by ext x; simp
      rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
        ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod]; simp
    · have h : {x : ℂ | x.im = k / 2 ^ n} = Complex.measurableEquivRealProd ⁻¹'
          (univ ×ˢ {(k / 2 ^ n : ℝ)}) := by ext x; simp
      rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod]; simp
  have h1 : PP {p | S.pt p.1 p.2 ∈ B} = 0 := by
    refine le_antisymm (prob_prod_le (S.measurable_pt hBm) fun z =>
      (S.prob_pt_le z hBm).trans_eq ?_) zero_le
    rw [show ar (unitSq ∩ B) = 0 by
      rw [ar, Measure.real, measure_mono_null inter_subset_right hB]; rfl]
    simp
  have h2 : ∀ᵐ p ∂PP, S.pt p.1 p.2 ∉ B := by
    rw [ae_iff]; simpa using h1
  filter_upwards [h2] with p hp i
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := S.pt_mem p.1 p.2 i
  have hq : (0 : ℝ) < 2 ^ S.n i := by positivity
  refine ⟨⟨a1, lt_of_le_of_ne a2 fun h => hp ?_⟩, a3, lt_of_le_of_ne a4 fun h => hp ?_⟩
  · refine mem_iUnion₂.2 ⟨S.n i, (S.sta p.1 p.2 i).1.1 + 1, Or.inl ?_⟩
    simp only [mem_ofPred_eq]; push_cast; rw [eq_div_iff hq.ne', mul_comm]; exact h
  · refine mem_iUnion₂.2 ⟨S.n i, (S.sta p.1 p.2 i).1.2 + 1, Or.inr ?_⟩
    simp only [mem_ofPred_eq]; push_cast; rw [eq_div_iff hq.ne', mul_comm]; exact h

/-! ### The measures on the limit set and their approximations -/

/-- The image of the uniform distribution of the branches. -/
noncomputable def mu (ω : List ℕ → U) : Measure ℂ := PZ.map (S.pt ω)

instance (ω : List ℕ → U) : IsProbabilityMeasure (S.mu ω) :=
  (Measure.isProbabilityMeasure_map_iff (S.measurable_pt_right ω).aemeasurable).2 inferInstance

theorem mu_apply (ω : List ℕ → U) {A : Set ℂ} (hA : MeasurableSet A) :
    S.mu ω A = PZ {z | S.pt ω z ∈ A} := Measure.map_apply (S.measurable_pt_right ω) hA

/-- Mass `w i`, uniformly distributed on the piece of a state of level `i`. -/
noncomputable def be (i : ℕ) (st : St) : Measure ℂ :=
  ENNReal.ofReal (S.w i / ar (S.P i st)) • volume.restrict (S.P i st)

theorem be_apply (i : ℕ) (st : St) {A : Set ℂ} (hA : MeasurableSet A) :
    S.be i st A = ENNReal.ofReal (S.w i / ar (S.P i st) * ar (A ∩ S.P i st)) := by
  rw [be, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul,
    ENNReal.ofReal_mul (div_nonneg (S.w_pos i).le (ar_nonneg _)), ofReal_ar]
  exact ne_top_of_le_ne_top (Fam.piece_finite _ _) (measure_mono inter_subset_right)

theorem be_univ_le (i : ℕ) (st : St) : S.be i st univ ≤ ENNReal.ofReal (S.w i) := by
  rw [S.be_apply i st MeasurableSet.univ, univ_inter]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : ar (S.P i st) = 0
  · rw [h, mul_zero]; exact (S.w_pos i).le
  · rw [div_mul_cancel₀ _ h]

/-- The approximation of level `i` of the measure on the limit set. -/
noncomputable def mui (i : ℕ) (ω : List ℕ → U) : Measure ℂ :=
  ∑ σ ∈ S.lev i, S.be i (S.node ω σ)

theorem exists_pre {i : ℕ} {σ : List ℕ} (h : σ ∈ S.lev i) : ∃ z, S.pre z i = σ := by
  by_contra hc
  push Not at hc
  have h1 := S.lintegral_pre i (({σ} : Set (List ℕ)).indicator 1)
  have h2 : ∀ z, ({σ} : Set (List ℕ)).indicator (1 : List ℕ → ℝ≥0∞) (S.pre z i) = 0 := fun z =>
    indicator_of_notMem (fun h => hc z (mem_singleton_iff.1 h)) _
  simp only [h2, lintegral_zero] at h1
  have h3 := (Finset.sum_eq_zero_iff.1 h1.symm) σ h
  simp only [indicator_of_mem (mem_singleton σ), Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h3
  exact absurd (S.w_pos i) (not_lt.2 h3)

theorem measurable_mui (i : ℕ) (A : Set ℂ) : Measurable fun ω => S.mui i ω A := by
  simp only [mui, Measure.finsetSum_apply]
  exact Finset.measurable_fun_sum _ fun σ _ =>
    (measurable_of_countable fun st => S.be i st A).comp (S.measurable_node σ)

theorem lintegral_mui_le (i : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    ∫⁻ ω, S.mui i ω A ∂PO ≤ 2 * ENNReal.ofReal (ar (unitSq ∩ A)) := by
  simp only [mui, Measure.finsetSum_apply]
  have hm : ∀ σ ∈ S.lev i, Measurable fun ω => S.be i (S.node ω σ) A := fun σ _ =>
    (measurable_of_countable fun st => S.be i st A).comp (S.measurable_node σ)
  rw [lintegral_finsetSum _ hm]
  have h1 : ∀ σ ∈ S.lev i, ∫⁻ ω, S.be i (S.node ω σ) A ∂PO ≤
      ENNReal.ofReal (S.w i) * (2 * ENNReal.ofReal (ar (unitSq ∩ A))) := by
    intro σ hσ
    obtain ⟨z, rfl⟩ := S.exists_pre hσ
    have h2 := S.lintegral_sta i z fun st => S.be i st A
    simp only [sta] at h2
    rw [h2]
    calc _ ≤ ∑ st ∈ S.sts i, 2 * ENNReal.ofReal (S.w i * ar (A ∩ S.P i st)) := by
          refine Finset.sum_le_sum fun st hst => ?_
          refine (mul_le_mul_left (S.prob_sta_le z i hst) _).trans ?_
          rw [S.be_apply i st hA, mul_assoc, ← ENNReal.ofReal_mul (ar_nonneg _)]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          by_cases h : ar (S.P i st) = 0
          · rw [h, zero_mul]; exact mul_nonneg (S.w_pos i).le (ar_nonneg _)
          · refine le_of_eq ?_; field_simp
      _ = _ := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ =>
            mul_nonneg (S.w_pos i).le (ar_nonneg _), ← Finset.mul_sum, Core.sts,
            Finset.sum_product]
          have h3 : ∀ c ∈ cells (S.n i), ∑ p ∈ Finset.range ((S.F i).K + 1),
              ar (A ∩ S.P i (c, p)) = ar (cell (S.n i) c ∩ A) := fun c _ => by
            rw [inter_comm _ A, ← (S.valid i).sum_piece c hA]; rfl
          rw [Finset.sum_congr rfl h3, sum_ar_cell hA, ENNReal.ofReal_mul (S.w_pos i).le]
          ring
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), S.card_lev, ENNReal.ofReal_one, one_mul]

theorem measurable_mu {A : Set ℂ} (hA : MeasurableSet A) : Measurable fun ω => S.mu ω A := by
  simp only [S.mu_apply _ hA]
  exact measurable_measure_prodMk_left (S.measurable_pt hA)

theorem lintegral_mu_le {A : Set ℂ} (hA : MeasurableSet A) :
    ∫⁻ ω, S.mu ω A ∂PO ≤ 2 * ENNReal.ofReal (ar (unitSq ∩ A)) := by
  simp only [S.mu_apply _ hA]
  have h1 := Measure.prod_apply (μ := PO) (ν := PZ) (S.measurable_pt hA)
  refine h1.symm.trans_le ?_
  exact prob_prod_le (S.measurable_pt hA) fun z => S.prob_pt_le z hA

/-- Sets of area at most `2⁻ⁱ γ i` have mass less than `γ i` for all large `i`. -/
theorem ae_small_error {B : ℕ → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (hBa : ∀ i, ar (unitSq ∩ B i) ≤ (1 / 2) ^ i * S.γ i) :
    ∀ᵐ ω ∂PO, ∀ᶠ i in atTop, S.mu ω (B i) < ENNReal.ofReal (S.γ i) ∧
      S.mui i ω (B i) < ENNReal.ofReal (S.γ i) := by
  have key : ∀ g : ℕ → (List ℕ → U) → ℝ≥0∞, (∀ i, Measurable (g i)) →
      (∀ i, ∫⁻ ω, g i ω ∂PO ≤ 2 * ENNReal.ofReal (ar (unitSq ∩ B i))) →
      ∀ᵐ ω ∂PO, ∀ᶠ i in atTop, g i ω < ENNReal.ofReal (S.γ i) := by
    intro g hg hi
    have h1 : ∀ i, PO {ω | ENNReal.ofReal (S.γ i) ≤ g i ω} ≤ 2 * ENNReal.ofReal ((1 / 2) ^ i) := by
      intro i
      have hγ : ENNReal.ofReal (S.γ i) ≠ 0 := by simpa using S.γ_pos i
      refine (meas_ge_le_lintegral_div (hg i).aemeasurable hγ ENNReal.ofReal_ne_top).trans ?_
      refine ENNReal.div_le_of_le_mul ((hi i).trans ?_)
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hBa i)) _
    filter_upwards [ae_eventually_of_le 2 (by norm_num) h1] with ω hω
    filter_upwards [hω] with i h using not_le.1 h
  filter_upwards [key (fun i ω => S.mu ω (B i)) (fun i => S.measurable_mu (hB i))
    (fun i => S.lintegral_mu_le (hB i)), key (fun i ω => S.mui i ω (B i))
    (fun i => S.measurable_mui i _) (fun i => S.lintegral_mui_le i (hB i))] with ω h1 h2
  filter_upwards [h1, h2] with i a b using ⟨a, b⟩

end Sys

end HausdorffMeasuresPlaneLine
