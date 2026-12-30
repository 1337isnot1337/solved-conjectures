import Conjectures.HausdorffMeasuresPlaneLine.Events
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.InfinitePi

/-!
# Comparison of the measure on the limit set with its approximations

By Chebyshev's inequality the mass of every union of dyadic squares of order `n (i + 1)` is almost
bounded by the approximation of level `i`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- Chebyshev's inequality for the number of independent events that occur. -/
theorem prob_count_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {p : κ → Set X} (hp : ∀ k, MeasurableSet (p k)) {m : κ → ℝ}
    (hm : ∀ k, μ.real (p k) ≤ m k) {t : ℝ} (ht : 0 < t) :
    prodM μ κ {u | ∑ k, m k + t ≤ ∑ k, (p k).indicator (1 : X → ℝ) (u k)} ≤
      ENNReal.ofReal (Fintype.card κ / t ^ 2) := by
  have hXm : ∀ k, Measurable ((p k).indicator (1 : X → ℝ)) := fun k =>
    measurable_one.indicator (hp k)
  let Y : κ → (κ → X) → ℝ := fun k u => (p k).indicator (1 : X → ℝ) (u k)
  have hYm : ∀ k, Measurable (Y k) := fun k => (hXm k).comp (measurable_pi_apply k)
  have hY01 : ∀ k u, 0 ≤ Y k u ∧ Y k u ≤ 1 := fun k u => by
    by_cases h : u k ∈ p k <;> simp [Y, h]
  have hYL : ∀ k, MemLp (Y k) 2 (prodM μ κ) := fun k =>
    MemLp.of_bound (hYm k).aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY01 k u).1]; exact (hY01 k u).2)
  have hind : iIndepFun Y (prodM μ κ) := iIndepFun_infinitePi hXm
  have hE : ∀ k, ∫ u, Y k u ∂(prodM μ κ) = μ.real (p k) := fun k => by
    have h1 := (measurePreserving_eval_infinitePi (fun _ : κ => μ) k).map_eq
    have h2 : ∫ u, Y k u ∂(prodM μ κ) = ∫ x, (p k).indicator (1 : X → ℝ) x ∂μ := by
      conv_rhs => rw [← h1]
      rw [integral_map (measurable_pi_apply k).aemeasurable (hXm k).aestronglyMeasurable]
    rw [h2, integral_indicator_one (hp k)]
  have hvar : variance (∑ k, Y k) (prodM μ κ) ≤ Fintype.card κ := by
    rw [IndepFun.variance_sum (fun k _ => hYL k) fun j _ k _ hjk => hind.indepFun hjk]
    calc _ ≤ ∑ _k : κ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (variance_le_expectation_sq (hYm k).aestronglyMeasurable).trans ?_
          calc _ ≤ ∫ _, (1 : ℝ) ∂(prodM μ κ) := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
                  (integrable_const _) (Eventually.of_forall fun u => ?_)
                exact pow_le_one₀ (hY01 k u).1 (hY01 k u).2
            _ = 1 := by simp
      _ = _ := by simp
  have hsum : MemLp (∑ k, Y k) 2 (prodM μ κ) := memLp_finsetSum' _ fun k _ => hYL k
  have hES : ∫ u, (∑ k, Y k) u ∂(prodM μ κ) = ∑ k, μ.real (p k) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (hYL k).integrable (by norm_num)]
    exact Finset.sum_congr rfl fun k _ => hE k
  refine le_trans (measure_mono fun u hu => ?_) ((meas_ge_le_variance_div_sq hsum ht).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg t))))
  simp only [mem_ofPred_eq] at hu ⊢
  rw [hES]
  refine le_trans ?_ (le_abs_self _)
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hm k
  simp only [Finset.sum_apply, Y]
  linarith

namespace Sys

variable {ι : Type*} {T : ι → Test} (S : Sys T)

/-- The union of the squares of order `n (i + 1)` with indices in `J`. -/
def un (i : ℕ) (J : Finset (ℕ × ℕ)) : Set ℂ := ⋃ c ∈ J, cell (S.n (i + 1)) c

theorem measurableSet_un (i : ℕ) (J : Finset (ℕ × ℕ)) : MeasurableSet (S.un i J) :=
  Finset.measurableSet_biUnion _ fun c _ => measurableSet_cell _ c

theorem prob_stp_le {i : ℕ} {st : St} (h : S.V i st) {J : Finset (ℕ × ℕ)}
    (hJ : J ⊆ cells (S.n (i + 1))) :
    (volume : Measure U).real {u | (S.stp i st u).1 ∈ J} ≤
      (1 - (1 / 4) ^ (i + 1))⁻¹ * (ar (S.un i J ∩ S.P i st) / ar (S.P i st)) := by
  classical
  have hs : Measurable fun u => S.stp i st u := by
    have h := (S.measurable_stp i).comp (measurable_prodMk_left (x := st) (β := U))
    simp only [Function.comp_def] at h
    exact h
  have hm : MeasurableSet {u | (S.stp i st u).1 ∈ J} :=
    hs (Set.to_countable {s : St | s.1 ∈ J}).measurableSet
  have h0 : 0 < (1 - (1 / 4 : ℝ) ^ (i + 1))⁻¹ := inv_pos.2 (by linarith [Core.eps_lt i])
  have h1 := (S.stp_bounds h ({s : St | s.1 ∈ J}.indicator 1)).2
  have h2 : ∑ st' ∈ S.sts (i + 1), ENNReal.ofReal (S.toCore.w i st st') *
      {s : St | s.1 ∈ J}.indicator 1 st' = ENNReal.ofReal (ar (S.un i J ∩ S.P i st) / ar (S.P i st)) := by
    have h3 : ∀ st' ∈ S.sts (i + 1), ENNReal.ofReal (S.toCore.w i st st') *
        {s : St | s.1 ∈ J}.indicator 1 st' =
        ENNReal.ofReal (if st'.1 ∈ J then S.toCore.w i st st' else 0) := fun st' _ => by
      by_cases hc : st'.1 ∈ J <;> simp [hc]
    rw [Finset.sum_congr rfl h3, ← ENNReal.ofReal_sum_of_nonneg fun st' _ => by
      split_ifs
      · exact S.w_nonneg _ _ _
      · exact le_rfl]
    congr 1
    rw [Core.sts, Finset.sum_product]
    have h4 : ∀ c ∈ cells (S.n (i + 1)), ∑ p ∈ Finset.range ((S.F (i + 1)).K + 1),
        (if c ∈ J then S.toCore.w i st (c, p) else 0) =
        if c ∈ J then ar (cell (S.n (i + 1)) c ∩ S.P i st) / ar (S.P i st) else 0 := by
      intro c _
      split_ifs
      · have : ∀ p, S.toCore.w i st (c, p) = ar (cell (S.n (i + 1)) c ∩ S.P i st) /
            ar (S.P i st) * S.share (i + 1) (c, p) := fun p => rfl
        simp only [this]
        rw [← Finset.mul_sum, S.sum_share, mul_one]
      · simp
    rw [Finset.sum_congr rfl h4, Finset.sum_ite_mem, Finset.inter_eq_right.2 hJ,
      ← Finset.sum_div, un, iUnion₂_inter]
    congr 1
    exact (measureReal_biUnion_finset
      (fun c _ d _ h => (cell_disjoint h).mono inter_subset_left inter_subset_left)
      (fun c _ => (measurableSet_cell _ c).inter (S.measurableSet_P h.2.1))
      (fun c _ => ne_top_of_le_ne_top (volume_cell_ne_top _ c)
        (measure_mono inter_subset_left))).symm
  have h5 : ∫⁻ u, {s : St | s.1 ∈ J}.indicator 1 (S.stp i st u) =
      volume {u | (S.stp i st u).1 ∈ J} := by
    rw [← lintegral_indicator_one hm]; rfl
  rw [h2, h5, ← ENNReal.ofReal_mul h0.le] at h1
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg h0.le (div_nonneg (ar_nonneg _) (ar_nonneg _))) h1

theorem prob_branch (ω : List ℕ → U) (i : ℕ) (J : Finset (ℕ × ℕ)) :
    PZ {z | (S.sta ω z i).1 ∈ J} =
      ENNReal.ofReal (S.w i * ∑ σ ∈ S.lev i, {s : St | s.1 ∈ J}.indicator (1 : St → ℝ) (S.node ω σ)) := by
  classical
  have h1 := S.lintegral_pre i fun σ => {s : St | s.1 ∈ J}.indicator 1 (S.node ω σ)
  have hm : MeasurableSet {z | (S.sta ω z i).1 ∈ J} :=
    (S.measurable_pre i) (Set.to_countable {σ | (S.node ω σ).1 ∈ J}).measurableSet
  rw [← lintegral_indicator_one hm]
  refine Eq.trans (Eq.trans ?_ h1) ?_
  · rfl
  · rw [← Finset.mul_sum, ENNReal.ofReal_mul (S.w_pos i).le, ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : (S.node ω σ).1 ∈ J <;> simp [h]
    · exact fun σ _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem mui_un (ω : List ℕ → U) (i : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    S.mui i ω A = ENNReal.ofReal
      (S.w i * ∑ σ ∈ S.lev i, ar (A ∩ S.P i (S.node ω σ)) / ar (S.P i (S.node ω σ))) := by
  rw [mui, Measure.finsetSum_apply, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun σ _ =>
    mul_nonneg (S.w_pos i).le (div_nonneg (ar_nonneg _) (ar_nonneg _))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [S.be_apply i _ hA]; congr 1; ring

/-- The nodes of level `i + 1` as a type. -/
abbrev Nd (i : ℕ) : Type := {τ // τ ∈ S.lev (i + 1)}

theorem prob_deviation (i : ℕ) {J : Finset (ℕ × ℕ)} (hJ : J ⊆ cells (S.n (i + 1))) :
    PO {ω | ENNReal.ofReal (1 - (1 / 4) ^ (i + 1))⁻¹ * S.mui i ω (S.un i J) +
      ENNReal.ofReal (S.γ i) < PZ {z | (S.sta ω z (i + 1)).1 ∈ J}} ≤
      ENNReal.ofReal (S.w (i + 1) / S.γ i ^ 2) := by
  classical
  set E := (1 - (1 / 4 : ℝ) ^ (i + 1))⁻¹
  have hE : 0 < E := inv_pos.2 (by linarith [Core.eps_lt i])
  have hw := S.w_pos (i + 1)
  have hγ := S.γ_pos i
  let t : ℝ := S.γ i / S.w (i + 1)
  have ht : 0 < t := div_pos hγ hw
  let mm : St → ℝ := fun st => E * (ar (S.un i J ∩ S.P i st) / ar (S.P i st))
  let p : St → Set U := fun st => {u | (S.stp i st u).1 ∈ J}
  have hpm : ∀ st, MeasurableSet (p st) := fun st => by
    have h := (S.measurable_stp i).comp (measurable_prodMk_left (x := st) (β := U))
    simp only [Function.comp_def] at h
    exact h (Set.to_countable {s : St | s.1 ∈ J}).measurableSet
  let D : (S.Nd i → St) → Set (S.Nd i → U) := fun ns =>
    {u | ∑ k, mm (ns k) + t ≤ ∑ k, (p (ns k)).indicator (1 : U → ℝ) (u k)}
  have hDm : ∀ ns, MeasurableSet (D ns) := fun ns => by
    refine measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun k _ => ?_)
    exact (measurable_one.indicator (hpm (ns k))).comp (measurable_pi_apply k)
  let Q : (List ℕ → U) → S.Nd i → St := fun ω k => S.node ω k.1.tail
  have hQ : Measurable Q := measurable_pi_iff.2 fun k => S.measurable_node _
  have hlen : ∀ k : S.Nd i, k.1.length = i + 1 := fun k => S.length_of_mem_lev k.2
  have hs := lintegral_split (volume : Measure U) (g := fun k : S.Nd i => k.1)
    Subtype.val_injective hQ (fun ω ω' h => by
      ext1 k
      refine S.node_congr _ fun ρ _ hρ => h ρ ?_
      rintro ⟨k', rfl⟩
      have := hρ.length_le
      rw [List.length_tail] at this
      simp only [hlen] at this
      omega) (H := fun ns u => (D ns).indicator 1 u)
    (measurable_from_prod_countable_right fun ns => measurable_one.indicator (hDm ns))
  have hsub : {ω | ENNReal.ofReal E * S.mui i ω (S.un i J) +
      ENNReal.ofReal (S.γ i) < PZ {z | (S.sta ω z (i + 1)).1 ∈ J}} ⊆
      {ω | (fun k : S.Nd i => ω k.1) ∈ D (Q ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    have hsn : 0 ≤ ∑ σ ∈ S.lev i, ar (S.un i J ∩ S.P i (S.node ω σ)) / ar (S.P i (S.node ω σ)) :=
      Finset.sum_nonneg fun _ _ => div_nonneg (ar_nonneg _) (ar_nonneg _)
    rw [S.mui_un ω i (S.measurableSet_un i J), S.prob_branch, ← ENNReal.ofReal_mul hE.le,
      ← ENNReal.ofReal_add (mul_nonneg hE.le (mul_nonneg (S.w_pos i).le hsn)) hγ.le] at hω
    have hω' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (add_nonneg (mul_nonneg hE.le (mul_nonneg (S.w_pos i).le hsn)) hγ.le)).1 hω
    have e1 : ∑ k : S.Nd i, mm (Q ω k) = S.N i * ∑ σ ∈ S.lev i, mm (S.node ω σ) := by
      rw [Finset.sum_coe_sort (S.lev (i + 1)) fun τ => mm (S.node ω τ.tail), S.sum_lev,
        Finset.mul_sum]
      simp
    have e2 : ∑ k : S.Nd i, (p (Q ω k)).indicator (1 : U → ℝ) (ω k.1) =
        ∑ τ ∈ S.lev (i + 1), {s : St | s.1 ∈ J}.indicator (1 : St → ℝ) (S.node ω τ) := by
      rw [← Finset.sum_coe_sort (S.lev (i + 1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨τ, hτ⟩ := k
      have hl := S.length_of_mem_lev hτ
      cases τ with
      | nil => simp at hl
      | cons a σ =>
        have hσ : σ.length = i := by simpa using hl
        simp only [indicator_apply, p, Q, List.tail_cons, mem_ofPred_eq, node, hσ, Pi.one_apply]
    simp only [D, mem_ofPred_eq]
    rw [e1, e2]
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) hω'.le) hw
    simp only [mm]
    rw [← Finset.mul_sum, ← S.w_succ i]
    simp only [t]
    field_simp
  have hDm' : MeasurableSet {ω | (fun k : S.Nd i => ω k.1) ∈ D (Q ω)} := by
    have h2 : Measurable fun q : (S.Nd i → St) × (S.Nd i → U) => (D q.1).indicator (1 : (S.Nd i → U) → ℝ≥0∞) q.2 :=
      measurable_from_prod_countable_right fun ns => measurable_one.indicator (hDm ns)
    have h3 := (h2.comp (hQ.prodMk (measurable_pi_iff.2 fun k : S.Nd i =>
      measurable_pi_apply (k.1 : List ℕ)))) (measurableSet_singleton 1)
    convert h3 using 1
    ext ω
    by_cases h : (fun k : S.Nd i => ω k.1) ∈ D (Q ω) <;> simp [h]
  refine (measure_mono hsub).trans ?_
  have h4 : PO {ω | (fun k : S.Nd i => ω k.1) ∈ D (Q ω)} =
      ∫⁻ ω, (D (Q ω)).indicator 1 (fun k : S.Nd i => ω k.1) ∂PO := by
    rw [← lintegral_indicator_one hDm']; rfl
  rw [h4, hs]
  have hcard : (Fintype.card (S.Nd i) : ℝ) * S.w (i + 1) = 1 := by
    rw [Fintype.card_coe]; exact S.card_lev (i + 1)
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (S.w (i + 1) / S.γ i ^ 2) ∂PO := by
        refine lintegral_mono fun ω => ?_
        rw [lintegral_indicator_one (hDm (Q ω))]
        refine (prob_count_le volume (fun k => hpm (Q ω k)) (m := fun k => mm (Q ω k)) (fun k => ?_)
          ht).trans_eq ?_
        · have hV := S.node_V ω k.1.tail
          rw [List.length_tail, hlen] at hV
          exact S.prob_stp_le hV hJ
        · have : (Fintype.card (S.Nd i) : ℝ) = 1 / S.w (i + 1) := by
            rw [eq_div_iff hw.ne']; exact hcard
          rw [this]; simp only [t]; congr 1; field_simp
    _ = _ := by simp

/-- Almost surely the mass of all unions of squares is controlled for all large `i`. -/
theorem ae_mass_le : ∀ᵐ ω ∂PO, ∀ᶠ i in atTop, ∀ J ⊆ cells (S.n (i + 1)),
    PZ {z | (S.sta ω z (i + 1)).1 ∈ J} ≤
      ENNReal.ofReal (1 - (1 / 4) ^ (i + 1))⁻¹ * S.mui i ω (S.un i J) + ENNReal.ofReal (S.γ i) := by
  have h1 : ∀ i, PO (⋃ J ∈ (cells (S.n (i + 1))).powerset,
      {ω | ENNReal.ofReal (1 - (1 / 4) ^ (i + 1))⁻¹ * S.mui i ω (S.un i J) +
      ENNReal.ofReal (S.γ i) < PZ {z | (S.sta ω z (i + 1)).1 ∈ J}}) ≤
      1 * ENNReal.ofReal ((1 / 2) ^ i) := by
    intro i
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun J hJ =>
      S.prob_deviation i (Finset.mem_powerset.1 hJ)).trans ?_)
    rw [Finset.sum_const, Finset.card_powerset, card_cells, nsmul_eq_mul, one_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos (S.γ_pos i) 2)]
    exact S.w_small i
  filter_upwards [ae_eventually_of_le 1 (by norm_num) h1] with ω hω
  filter_upwards [hω] with i hi J hJ
  by_contra hc
  exact hi (mem_iUnion₂.2 ⟨J, Finset.mem_powerset.2 hJ, not_le.1 hc⟩)

end Sys

end HausdorffMeasuresPlaneLine
