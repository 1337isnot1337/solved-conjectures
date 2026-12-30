import Conjectures.HausdorffMeasuresPlaneLine.Limit

/-!
# Curves given by the labels

For given labels the limit point is a function `S.crv a v` of its second coordinate `v`. For a
given second coordinate its first coordinate is distributed at most like Lebesgue measure, and for
given labels the distribution of the second coordinate is at most twice Lebesgue measure.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- The product measure on sequences of labels or of other choices. -/
noncomputable abbrev PS : Measure (ℕ → I) := prodM volume ℕ

/-- Splitting off the coordinate `j` from a function of the earlier coordinates. -/
theorem lintegral_snoc {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (j : ℕ) {F : (ℕ → I) → β} (hF : Measurable F)
    (hdep : ∀ b b', (∀ i < j, b i = b' i) → F b = F b') {H : β → I → ℝ≥0∞}
    (hH : ∀ x, Measurable (H x)) :
    ∫⁻ b, H (F b) (b j) ∂PS = ∫⁻ b, (∫⁻ u, H (F b) u) ∂PS := by
  have h1 := lintegral_split (volume : Measure I) (g := fun _ : Unit => j)
    (fun _ _ _ => rfl) hF (fun b b' h => hdep b b' fun i hi => h i (by simp; omega))
    (H := fun x u => H x (u ())) (measurable_from_prod_countable_right fun x =>
      (hH x).comp (measurable_pi_apply ()))
  have h2 : ∀ x, ∫⁻ u, H x (u ()) ∂(prodM (volume : Measure I) Unit) = ∫⁻ u, H x u := fun x =>
    (measurePreserving_eval_infinitePi (fun _ : Unit => (volume : Measure I)) ()).lintegral_comp
      (hH x)
  simp only [h2] at h1
  exact h1

/-- A random number whose dyadic digits are nearly uniform is distributed at most like a multiple of
Lebesgue measure. -/
theorem law_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {K : ℕ → Ω → ℕ}
    (hK : ∀ j ω, (K j ω : ℝ) ≤ 2 ^ n j * X ω ∧ 2 ^ n j * X ω ≤ K j ω + 1)
    (hlt : ∀ j ω, K j ω < 2 ^ n j) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : ∀ j l, P {ω | K j ω = l} ≤ B * ENNReal.ofReal ((1 / 2) ^ n j)) {A : Set ℝ}
    (hA : MeasurableSet A) : P {ω | X ω ∈ A} ≤ B * volume.restrict (Icc 0 1) A := by
  classical
  have hm : ∀ {C : Set ℝ}, MeasurableSet C → P {ω | X ω ∈ C} = P.map X C :=
    fun hC => (Measure.map_apply hX hC).symm
  have hf1 : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map _ _
  have hf2 : IsFiniteMeasure (B • (volume : Measure ℝ).restrict (Icc 0 1)) :=
    Measure.smul_finite _ hB
  have key : P.map X ≤ B • (volume : Measure ℝ).restrict (Icc 0 1) := by
    refine measure_le_of_cthickening fun C hC δ hδ => ?_
    rw [← hm hC.measurableSet]
    have h0 : Tendsto (fun j => (1 / 2 : ℝ) ^ n j) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hn
    obtain ⟨j, hj⟩ := (h0.eventually (gt_mem_nhds hδ)).exists
    have hp : (0 : ℝ) < 2 ^ n j := by positivity
    have hpp : (1 / 2 : ℝ) ^ n j * 2 ^ n j = 1 := by rw [← mul_pow]; norm_num
    let D : ℕ → Set ℝ := fun l => {x | (l : ℝ) ≤ 2 ^ n j * x ∧ 2 ^ n j * x < l + 1}
    have hD : ∀ l, D l = Ico (l / 2 ^ n j : ℝ) ((l + 1) / 2 ^ n j) := fun l => by
      ext v
      simp only [D, mem_ofPred_eq, mem_Ico, div_le_iff₀' hp, lt_div_iff₀' hp]
    have hDm : ∀ l, MeasurableSet (D l) := fun l => by rw [hD]; exact measurableSet_Ico
    have hDv : ∀ l, volume (D l) = ENNReal.ofReal ((1 / 2) ^ n j) := fun l => by
      rw [hD, Real.volume_Ico]
      congr 1
      rw [one_div, inv_pow]; field_simp; ring
    have hDd : ∀ l l', l ≠ l' → Disjoint (D l) (D l') := fun l l' hl => by
      refine Set.disjoint_left.2 fun x hx hy => hl ?_
      have h1 : (l : ℝ) < l' + 1 := hx.1.trans_lt hy.2
      have h2 : (l' : ℝ) < l + 1 := hy.1.trans_lt hx.2
      norm_cast at h1 h2
      omega
    let J := (Finset.range (2 ^ n j)).filter fun l : ℕ =>
      ∃ x ∈ C, (l : ℝ) ≤ 2 ^ n j * x ∧ 2 ^ n j * x ≤ l + 1
    calc P {ω | X ω ∈ C} ≤ P (⋃ l ∈ J, {ω | K j ω = l}) := measure_mono fun ω hω =>
          mem_iUnion₂.2 ⟨K j ω, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt j ω), X ω, hω, hK j ω⟩,
            rfl⟩
      _ ≤ ∑ l ∈ J, P {ω | K j ω = l} := measure_biUnion_finset_le _ _
      _ ≤ ∑ l ∈ J, B * volume (D l) := Finset.sum_le_sum fun l _ => by rw [hDv]; exact h j l
      _ = B * volume (⋃ l ∈ J, D l) := by
          rw [← Finset.mul_sum, measure_biUnion_finset (fun l _ l' _ h => hDd l l' h)
            fun l _ => hDm l]
      _ ≤ B * volume.restrict (Icc 0 1) (Metric.cthickening δ C) := by
          rw [Measure.restrict_apply Metric.isClosed_cthickening.measurableSet]
          refine mul_le_mul_right (measure_mono (iUnion₂_subset fun l hl x hx =>
            mem_inter ?_ ?_)) _
          · obtain ⟨y, hyC, hy⟩ := (Finset.mem_filter.1 hl).2
            refine Metric.mem_cthickening_of_dist_le x y δ C hyC ?_
            refine le_trans ?_ hj.le
            have h1 : |2 ^ n j * (x - y)| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
            rw [abs_mul, abs_of_pos hp] at h1
            rw [Real.dist_eq]
            calc |x - y| = (1 / 2 : ℝ) ^ n j * (2 ^ n j * |x - y|) := by rw [← mul_assoc, hpp, one_mul]
              _ ≤ (1 / 2 : ℝ) ^ n j * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = _ := mul_one _
          · have h1 : (l : ℝ) + 1 ≤ 2 ^ n j := by
              exact_mod_cast Finset.mem_range.1 (Finset.mem_filter.1 hl).1
            have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            constructor
            · by_contra hc
              push Not at hc
              nlinarith [hx.1]
            · by_contra hc
              push Not at hc
              nlinarith [hx.2]
      _ = _ := by rw [Measure.smul_apply, smul_eq_mul]
  rw [hm hA]
  exact (Measure.le_iff.1 key A hA).trans_eq (by rw [Measure.smul_apply, smul_eq_mul])

namespace Core

variable (S : Core)

/-- The square of order `n j` in the row `l` that the labels `a` determine. -/
noncomputable def sq (a : ℕ → I) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | j + 1, l => child (2 ^ S.d j) (sq a j (l / 2 ^ S.d j))
      ((S.lab j (a j) + S.sh j (sq a j (l / 2 ^ S.d j)) (l % 2 ^ S.d j)) % 2 ^ S.d j)
        (l % 2 ^ S.d j)

theorem div_lt {j l : ℕ} (h : l < 2 ^ S.n (j + 1)) : l / 2 ^ S.d j < 2 ^ S.n j := by
  rw [S.n_succ, pow_add] at h
  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

theorem sq_snd (a : ℕ → I) (j : ℕ) : ∀ l < 2 ^ S.n j, (S.sq a j l).2 = l := by
  induction j with
  | zero => intro l hl; rw [S.n_zero] at hl; simp only [sq]; omega
  | succ j ih =>
    intro l hl
    simp only [sq, child]
    rw [ih _ (S.div_lt hl)]
    exact Nat.div_add_mod l _

theorem sq_mem (a : ℕ → I) (j : ℕ) : ∀ l < 2 ^ S.n j, S.sq a j l ∈ cells (S.n j) := by
  induction j with
  | zero => intro l _; simp [sq, mem_cells]
  | succ j ih =>
    intro l hl
    rw [S.n_succ]
    exact child_mem_cells (ih _ (S.div_lt hl)) (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem sq_congr {a a' : ℕ → I} (j : ℕ) (h : ∀ i < j, a i = a' i) (l : ℕ) :
    S.sq a j l = S.sq a' j l := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    simp only [sq]
    rw [ih (fun i hi => h i (by omega)), h j (Nat.lt_succ_self j)]

theorem measurable_sq (j : ℕ) : ∀ l, Measurable fun a => S.sq a j l := by
  induction j with
  | zero => intro l; exact measurable_const
  | succ j ih =>
    intro l
    have h1 : Measurable fun a : ℕ → I => (S.sq a j (l / 2 ^ S.d j), S.lab j (a j)) :=
      (ih _).prodMk ((S.measurable_lab j).comp (measurable_pi_apply j))
    exact (measurable_of_countable fun p : (ℕ × ℕ) × ℕ => child (2 ^ S.d j) p.1
      ((p.2 + S.sh j p.1 (l % 2 ^ S.d j)) % 2 ^ S.d j) (l % 2 ^ S.d j)).comp h1

/-- The column is uniformly distributed. -/
theorem prob_column (j : ℕ) : ∀ l k, PS {a | (S.sq a j l).1 = k} ≤
    ENNReal.ofReal ((1 / 2) ^ S.n j) := by
  induction j with
  | zero => intro l k; rw [S.n_zero]; simpa using prob_le_one
  | succ j ih =>
    intro l k
    set b := 2 ^ S.d j with hb
    have hb0 : 0 < b := Nat.two_pow_pos _
    let H : ℕ × ℕ → I → ℝ≥0∞ := fun c u =>
      if b * c.1 + (S.lab j u + S.sh j c (l % b)) % b = k then 1 else 0
    have hH : ∀ c, Measurable (H c) := fun c =>
      (measurable_of_countable fun t : ℕ => if b * c.1 + (t + S.sh j c (l % b)) % b = k then
        (1 : ℝ≥0∞) else 0).comp (S.measurable_lab j)
    have h1 : PS {a | (S.sq a (j + 1) l).1 = k} = ∫⁻ a, H (S.sq a j (l / b)) (a j) ∂PS := by
      have hm : MeasurableSet {a | (S.sq a (j + 1) l).1 = k} := (S.measurable_sq (j + 1) l)
        (Set.to_countable {c : ℕ × ℕ | c.1 = k}).measurableSet
      rw [← lintegral_indicator_one hm]
      simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
      rfl
    have h2 : ∀ c : ℕ × ℕ, ∫⁻ u, H c u ≤
        ENNReal.ofReal ((1 / 2) ^ S.d j) * (if c.1 = k / b then 1 else 0) := by
      intro c
      have h4 : ∫⁻ u, H c u = _ := (S.lab_spec j).2.2 fun t =>
        if b * c.1 + (t + S.sh j c (l % b)) % b = k then (1 : ℝ≥0∞) else 0
      rw [h4, ← hb,
        sum_shift hb0 (S.sh j c (l % b)) fun t => ENNReal.ofReal (1 / b) *
          (if b * c.1 + t = k then (1 : ℝ≥0∞) else 0), ← Finset.mul_sum]
      have h3 : ENNReal.ofReal (1 / (b : ℝ)) = ENNReal.ofReal ((1 / 2) ^ S.d j) := by
        rw [hb]; push_cast; rw [one_div, one_div, inv_pow]
      rw [h3]
      refine mul_le_mul_right ?_ _
      by_cases hc : c.1 = k / b
      · rw [ite_eq_left hc]
        calc _ ≤ ∑ t ∈ Finset.range b, if t = k % b then (1 : ℝ≥0∞) else 0 := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht := Finset.mem_range.1 ht
              by_cases h : b * c.1 + t = k
              · have : t = k % b := by rw [← h, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
                rw [ite_eq_left h, ite_eq_left this]
              · simp [h]
          _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> simp
      · rw [Finset.sum_eq_zero]
        · exact zero_le
        · intro t ht
          have ht := Finset.mem_range.1 ht
          refine ite_eq_right fun h => hc ?_
          rw [← h, Nat.mul_add_div hb0, Nat.div_eq_of_lt ht, add_zero]
    rw [h1, lintegral_snoc j (S.measurable_sq j _) (fun a a' h => S.sq_congr j h _) hH]
    calc _ ≤ ∫⁻ a, ENNReal.ofReal ((1 / 2) ^ S.d j) *
          (if (S.sq a j (l / b)).1 = k / b then 1 else 0) ∂PS := lintegral_mono fun a => h2 _
      _ = ENNReal.ofReal ((1 / 2) ^ S.d j) * PS {a | (S.sq a j (l / b)).1 = k / b} := by
          have hm : MeasurableSet {a | (S.sq a j (l / b)).1 = k / b} := (S.measurable_sq j _)
            (Set.to_countable {c : ℕ × ℕ | c.1 = k / b}).measurableSet
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator_one hm]
          simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
      _ ≤ ENNReal.ofReal ((1 / 2) ^ S.d j) * ENNReal.ofReal ((1 / 2) ^ S.n j) :=
          mul_le_mul_right (ih _ _) _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), S.n_succ, pow_add, mul_comm]

/-- The state after `j` steps for the labels `a` and the other choices `b`. -/
noncomputable def tr (a b : ℕ → I) (j : ℕ) : St := S.traj 0 st0 (fun k => (a k, b k)) j

theorem tr_succ (a b : ℕ → I) (j : ℕ) :
    S.tr a b (j + 1) = S.G j (S.tr a b j) (S.lab j (a j)) (b j) := by
  rw [tr, traj, zero_add]; rfl

theorem tr_V (a b : ℕ → I) (j : ℕ) : S.V j (S.tr a b j) := by
  have := S.traj_V S.V_st0 (fun k => (a k, b k)) j
  rwa [zero_add] at this

theorem tr_congr (a : ℕ → I) {b b' : ℕ → I} (j : ℕ) (h : ∀ i < j, b i = b' i) :
    S.tr a b j = S.tr a b' j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tr_succ, tr_succ, ih fun i hi => h i (by omega), h j (Nat.lt_succ_self j)]

theorem measurable_tr (a : ℕ → I) (j : ℕ) : Measurable fun b => S.tr a b j := by
  have h1 : Measurable fun b : ℕ → I => (st0, fun k => (a k, b k)) :=
    measurable_const.prodMk (measurable_pi_iff.2 fun k =>
      measurable_const.prodMk (measurable_pi_apply k))
  exact (S.measurable_traj 0 j).comp h1

/-- The square of the state is determined by the labels and by its row. -/
theorem tr_sq (a b : ℕ → I) (j : ℕ) : (S.tr a b j).1 = S.sq a j (S.tr a b j).1.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨l, hl, h1⟩ := (((S.G_spec j).2 _ (S.tr_V a b j) _ (S.lab_lt j (a j))).1 (b j)).2
    change (S.G j (S.tr a b j) (S.lab j (a j)) (b j)).1 = _ at h1
    rw [tr_succ, h1]
    have hb := Nat.two_pow_pos (S.d j)
    have e1 : (2 ^ S.d j * (S.tr a b j).1.2 + l) / 2 ^ S.d j = (S.tr a b j).1.2 := by
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hl, add_zero]
    have e2 : (2 ^ S.d j * (S.tr a b j).1.2 + l) % 2 ^ S.d j = l := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
    simp only [sq, child, e1, e2, ← ih]

/-- The probability of a step for a given label. -/
theorem step_le {j : ℕ} {st : St} (h : S.V j st) {t : ℕ} (ht : t < 2 ^ S.d j) {s : St}
    (hs : s ∈ S.sts (j + 1)) :
    ∫⁻ u, (if S.G j st t u = s then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (2 ^ S.d j / (1 - (1 / 4) ^ (j + 1)) / ar (S.P j st) *
        ar (cell (S.n (j + 1)) s.1 ∩ S.P j st) * S.share (j + 1) s) := by
  have he := eps_lt j
  have hP : 0 < ar (S.P j st) := h.2.2
  have hbal := (S.bal j st h t ht).1
  have hb0 := (S.bal j).pos he h ht
  have h1 : ∫⁻ u, (if S.G j st t u = s then (1 : ℝ≥0∞) else 0) = _ :=
    ((S.G_spec j).2 st h t ht).2 fun s' => if s' = s then (1 : ℝ≥0∞) else 0
  rw [h1]
  simp only [← S.n_succ]
  set c := fun l => child (2 ^ S.d j) st.1 ((t + S.sh j st.1 l) % 2 ^ S.d j) l
  have hc : ∀ l l', c l = c l' → l = l' := fun l l' hl => by
    have := congrArg Prod.snd hl
    simp only [c, child] at this
    omega
  by_cases hl : ∃ l ∈ Finset.range (2 ^ S.d j), c l = s.1
  · obtain ⟨l, hl, hls⟩ := hl
    rw [Finset.sum_eq_single_of_mem l hl, Finset.sum_eq_single_of_mem s.2
      (Finset.mem_product.1 hs).2]
    · change ENNReal.ofReal (ar (cell (S.n (j + 1)) (c l) ∩ S.P j st) / _ *
        (ar ((S.F (j + 1)).piece (S.n (j + 1)) (c l) s.2) / ar (cell (S.n (j + 1)) (c l)))) *
          (if (c l, s.2) = s then 1 else 0) ≤ _
      rw [hls, ite_eq_left rfl, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_right ?_ (S.share_nonneg _ _)
      have hD : (0 : ℝ) < 2 ^ S.d j := by positivity
      have h5 : 0 < 1 - (1 / 4 : ℝ) ^ (j + 1) := by linarith
      calc ar (cell (S.n (j + 1)) s.1 ∩ S.P j st) / rowSum (S.F j) (S.n j) (S.d j) (S.sh j) st t
          ≤ ar (cell (S.n (j + 1)) s.1 ∩ S.P j st) /
            ((1 - (1 / 4) ^ (j + 1)) * (ar (S.P j st) / 2 ^ S.d j)) :=
            div_le_div_of_nonneg_left (ar_nonneg _) (by positivity) hbal
        _ = _ := by field_simp
    · intro p _ hp
      rw [ite_eq_right, mul_zero]
      exact fun h => hp (congrArg Prod.snd h)
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [ite_eq_right, mul_zero]
      exact fun h => hl' (hc _ _ ((congrArg Prod.fst h).trans hls.symm))
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro l hl'
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [ite_eq_right, mul_zero]
      exact fun h => hl ⟨l, hl', congrArg Prod.fst h⟩

theorem mul_const_le (j : ℕ) :
    (2 - (1 / 2) ^ j) / (1 - (1 / 4 : ℝ) ^ (j + 1)) ≤ 2 - (1 / 2) ^ (j + 1) := by
  have h1 : (1 / 4 : ℝ) ^ (j + 1) = ((1 / 2) ^ j) ^ 2 / 4 := by
    rw [← pow_mul, mul_comm, pow_mul, pow_succ]; norm_num; ring
  have h2 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
  have h3 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : (0 : ℝ) < (1 / 2) ^ j := by positivity
  rw [h1, h2]
  set y : ℝ := (1 / 2) ^ j
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg h4.le (sub_nonneg.2 h3), mul_pos (mul_pos h4 h4) h4]

theorem sum_ar_state (j : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    ∑ st ∈ S.sts j, ar (A ∩ S.P j st) = ar (unitSq ∩ A) := by
  rw [sts, Finset.sum_product, ← sum_ar_cell hA (S.n j)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inter_comm (cell _ _)]
  exact (S.valid j).sum_piece c hA

/-- The distribution of the state for given labels. -/
theorem prob_state (a : ℕ → I) (j : ℕ) : ∀ s ∈ S.sts j, PS {b | S.tr a b j = s} ≤
    ENNReal.ofReal ((2 - (1 / 2) ^ j) * (1 / 2) ^ S.n j * S.share j s) := by
  induction j with
  | zero =>
    intro s hs
    obtain ⟨h1, h2⟩ := S.mem_sts.1 hs
    rw [S.n_zero, mem_cells] at h1
    rw [S.K_zero] at h2
    have : s = st0 := by
      obtain ⟨⟨s1, s2⟩, s3⟩ := s
      simp only [pow_zero] at h1 h2
      simp only [st0, Prod.mk.injEq]
      omega
    rw [this, share, S.P_st0, S.n_zero]
    change _ ≤ ENNReal.ofReal (_ * (ar unitSq / ar unitSq))
    rw [ar_unitSq]
    norm_num
    exact prob_le_one
  | succ j ih =>
    intro s hs
    set M : ℝ := 2 - (1 / 2) ^ j
    have hM : 0 < M := by
      have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [M]; linarith
    have hE : 0 < 1 - (1 / 4 : ℝ) ^ (j + 1) := by linarith [eps_lt j]
    let H : St → I → ℝ≥0∞ := fun st u => if S.G j st (S.lab j (a j)) u = s then 1 else 0
    have hH : ∀ st, Measurable (H st) := fun st =>
      (measurable_of_countable fun s' : St => if s' = s then (1 : ℝ≥0∞) else 0).comp
        ((S.G_spec j).1 st _)
    have hm : ∀ i s', MeasurableSet {b | S.tr a b i = s'} := fun i s' =>
      S.measurable_tr a i (measurableSet_singleton s')
    have h1 : PS {b | S.tr a b (j + 1) = s} = ∫⁻ b, H (S.tr a b j) (b j) ∂PS := by
      rw [← lintegral_indicator_one (hm _ _)]
      simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply, tr_succ]
      rfl
    have h2 : ∀ b, (∫⁻ u, H (S.tr a b j) u) = ∑ st ∈ S.sts j,
        {b | S.tr a b j = st}.indicator (fun _ => ∫⁻ u, H st u) b := fun b => by
      rw [Finset.sum_eq_single_of_mem _ (S.tr_V a b j).mem_sts]
      · simp
      · intro b' _ hb
        exact indicator_of_notMem (fun h => hb h.symm) _
    set C : ℝ := M / (1 - (1 / 4) ^ (j + 1)) * (1 / 2) ^ S.n j * 2 ^ S.d j * 4 ^ S.n j *
      S.share (j + 1) s with hC
    have hC0 : 0 ≤ C := by have := S.share_nonneg (j + 1) s; positivity
    rw [h1, lintegral_snoc j (S.measurable_tr a j) (fun b b' h => S.tr_congr a j h) hH]
    simp only [h2]
    rw [lintegral_finsetSum _ fun st _ => measurable_const.indicator (hm j st)]
    calc _ ≤ ∑ st ∈ S.sts j, ENNReal.ofReal (C * ar (cell (S.n (j + 1)) s.1 ∩ S.P j st)) := by
          refine Finset.sum_le_sum fun st hst => ?_
          rw [lintegral_indicator_const (hm j st)]
          by_cases hV : S.V j st
          · have hP : 0 < ar (S.P j st) := hV.2.2
            refine (mul_le_mul' (S.step_le hV (S.lab_lt j (a j)) hs) (ih st hst)).trans_eq ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) (ar_nonneg _))
              (S.share_nonneg _ _))]
            congr 1
            have h4 : S.share j st = ar (S.P j st) * 4 ^ S.n j := by
              rw [share, ar_cell, one_div, inv_pow, div_inv_eq_mul]
            rw [h4, hC]
            field_simp
          · have : {b | S.tr a b j = st} = ∅ := by
              ext b
              simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
              rintro rfl
              exact hV (S.tr_V a b j)
            rw [this, measure_empty, mul_zero]
            exact zero_le
      _ = ENNReal.ofReal (C * (1 / 4) ^ S.n (j + 1)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun st _ => mul_nonneg hC0 (ar_nonneg _),
            ← Finset.mul_sum, S.sum_ar_state j (measurableSet_cell _ _),
            inter_eq_right.2 (cell_subset_unitSq (S.mem_sts.1 hs).1), ar_cell]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : (1 / 2 : ℝ) ^ S.n j * 2 ^ S.d j * 4 ^ S.n j * (1 / 4) ^ S.n (j + 1) =
              (1 / 2) ^ S.n (j + 1) := by
            have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [S.n_succ, pow_add, pow_add, h4, one_div_pow, one_div_pow, one_div_pow, one_div_pow,
              ← pow_mul, ← pow_mul, mul_comm 2 (S.n j), mul_comm 2 (S.d j), pow_mul, pow_mul]
            field_simp
          calc C * (1 / 4) ^ S.n (j + 1) = M / (1 - (1 / 4) ^ (j + 1)) *
                ((1 / 2 : ℝ) ^ S.n j * 2 ^ S.d j * 4 ^ S.n j * (1 / 4) ^ S.n (j + 1)) *
                  S.share (j + 1) s := by rw [hC]; ring
            _ ≤ _ := by
                rw [h5]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_const_le j) (by positivity))
                  (S.share_nonneg _ _)

/-- The distribution of the row for given labels. -/
theorem prob_row (a : ℕ → I) (j l : ℕ) : PS {b | (S.tr a b j).1.2 = l} ≤
    2 * ENNReal.ofReal ((1 / 2) ^ S.n j) := by
  by_cases hl : l < 2 ^ S.n j
  · calc PS {b | (S.tr a b j).1.2 = l} ≤ PS (⋃ p ∈ Finset.range ((S.F j).K + 1),
          {b | S.tr a b j = (S.sq a j l, p)}) := measure_mono fun b hb => by
          refine mem_iUnion₂.2 ⟨(S.tr a b j).2, Finset.mem_range.2
            (Nat.lt_succ_iff.2 (S.tr_V a b j).2.1), ?_⟩
          have h1 := S.tr_sq a b j
          rw [show (S.tr a b j).1.2 = l from hb] at h1
          exact Prod.ext h1 rfl
      _ ≤ ∑ p ∈ Finset.range ((S.F j).K + 1), ENNReal.ofReal
            (2 * (1 / 2) ^ S.n j * S.share j (S.sq a j l, p)) := by
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          refine (S.prob_state a j _ (Finset.mem_product.2 ⟨S.sq_mem a j l hl, hp⟩)).trans
            (ENNReal.ofReal_le_ofReal ?_)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (S.share_nonneg _ _)
          have : (0 : ℝ) < (1 / 2) ^ j := by positivity
          linarith
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (by positivity)
            (S.share_nonneg _ _), ← Finset.mul_sum, S.sum_share, mul_one,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · have : {b | (S.tr a b j).1.2 = l} = ∅ := by
      ext b
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro rfl
      exact hl (mem_cells.1 (S.tr_V a b j).1).2
    rw [this, measure_empty]
    exact zero_le

end Core

end HausdorffMeasuresPlaneLine
