import Conjectures.InterleavingConvexCurves.Cauchy

/-!
# The Lemma on random sign changes

Section 1 of the written proof. Let `Y` be a finite set of vectors with coordinate sum `0` such
that every coordinate is positive in some vector of `Y`. For independent standard Cauchy
variables `c`, the numbers `⟨c, y⟩`, `y ∈ Y`, take both signs with probability at least `δ`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace InterleavingConvexCurves

open HadamardGapDeficiency (P dens dens_pos continuous_dens P_eq integrable_dens)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum `S_j` of the written proof: the coordinate `j` is left out. -/
def rest (y : ι → ℝ) (j : ι) (c : ι → ℝ) : ℝ := ∑ i, Function.update y j 0 i * c i

lemma measurable_rest (y : ι → ℝ) (j : ι) : Measurable (rest y j) := by
  unfold rest; fun_prop

lemma measurable_abs_rest (y : ι → ℝ) (j : ι) : Measurable fun c => |rest y j c| :=
  continuous_abs.measurable.comp (measurable_rest y j)

lemma rest_eq (y : ι → ℝ) (j : ι) (c : ι → ℝ) :
    rest y j c = ∑ i ∈ Finset.univ.erase j, y i * c i := by
  unfold rest
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma sum_eq_rest (y : ι → ℝ) (j : ι) (c : ι → ℝ) :
    ∑ i, y i * c i = y j * c j + rest y j c := by
  rw [rest_eq, Finset.add_sum_erase _ (fun i => y i * c i) (Finset.mem_univ j)]

lemma rest_congr (y : ι → ℝ) (j : ι) {c c' : ι → ℝ} (h : ∀ i ≠ j, c i = c' i) :
    rest y j c = rest y j c' := by
  rw [rest_eq, rest_eq]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

/-- The event `R_j < t` of the written proof. -/
def small (y : ι → ℝ) (j : ι) (t : ℝ) : Set (ι → ℝ) :=
  {c | |rest y j c| < t ∧ ∀ l, l ≠ j → |y l * c l| < t}

omit [Fintype ι] [DecidableEq ι] in
lemma measurableSet_coord [Countable ι] (y : ι → ℝ) (j : ι) {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    MeasurableSet {c : ι → ℝ | ∀ l, l ≠ j → |y l * c l| < f c} := by
  have : {c : ι → ℝ | ∀ l, l ≠ j → |y l * c l| < f c}
      = ⋂ l, {c : ι → ℝ | l ≠ j → |y l * c l| < f c} := by ext; simp
  rw [this]
  refine MeasurableSet.iInter fun l => ?_
  by_cases h : l = j
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, true_implies]
    exact measurableSet_lt (by fun_prop) hf

/-- Step 2. -/
lemma small_bound (y : ι → ℝ) (hy : ∑ i, |y i| = 2) (j : ι) {t : ℝ} (ht : 0 < t) :
    1 - 6 / π / t ≤ (mu ι).real (small y j t) := by
  have hpi := pi_pos
  have hm : MeasurableSet (small y j t) :=
    (measurableSet_lt (measurable_abs_rest y j) measurable_const).inter
      (measurableSet_coord y j measurable_const)
  have h0 : ∑ i, |Function.update y j 0 i| ≤ 2 := by
    rw [← hy]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  let B : ι → Set (ι → ℝ) := fun l => {c | t ≤ |y l * c l|} ∩ {c | |rest y j c| < t}
  have hcover : (small y j t)ᶜ ⊆ {c | t ≤ |rest y j c|} ∪ ⋃ l ∈ Finset.univ.erase j, B l := by
    intro c hc
    by_cases h : |rest y j c| < t
    · right
      have : ∃ l, l ≠ j ∧ t ≤ |y l * c l| := by
        by_contra hcon
        push Not at hcon
        exact hc ⟨h, hcon⟩
      obtain ⟨l, hl, hl'⟩ := this
      exact mem_iUnion₂.2 ⟨l, by simp [hl], hl', h⟩
    · exact Or.inl (not_lt.1 h)
  have hB : ∀ l ∈ Finset.univ.erase j, (mu ι).real (B l) ≤ |y l| / (π * t) := by
    intro l hl
    have hlj := Finset.ne_of_mem_erase hl
    have hmB : MeasurableSet (B l) :=
      (measurableSet_le measurable_const (by fun_prop)).inter
        (measurableSet_lt (measurable_abs_rest y j) measurable_const)
    have hdisj : Disjoint (B l) (flip l ⁻¹' B l) := by
      rw [Set.disjoint_left]
      rintro c ⟨h1, h2⟩ ⟨-, h4⟩
      simp only [mem_ofPred_eq] at h1 h2 h4
      have h5 : rest y j c - rest y j (flip l c) = 2 * (y l * c l) := by
        rw [rest_eq, rest_eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem l hl]
        · rw [flip_same]; ring
        · intro b _ hb; rw [flip_ne hb]; ring
      have h6 : |2 * (y l * c l)| < 2 * t := by
        rw [← h5]
        calc _ ≤ |rest y j c| + |rest y j (flip l c)| := abs_sub _ _
          _ < 2 * t := by linarith
      rw [abs_mul, abs_two] at h6
      linarith
    have hsub : B l ∪ flip l ⁻¹' B l ⊆ {c | t ≤ |∑ i, (Pi.single l (y l) : ι → ℝ) i * c i|} := by
      intro c hc
      have hs : ∑ i, (Pi.single l (y l) : ι → ℝ) i * c i = y l * c l := by
        rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
        · simp
        · intro b _ hb; simp [hb]
      simp only [mem_ofPred_eq, hs]
      rcases hc with hc | hc
      · exact hc.1
      · have := hc.1
        simpa [abs_mul] using this
    have h1 := (measureReal_mono hsub).trans (tail (Pi.single l (y l)) ht)
    rw [measureReal_union hdisj ((measurePreserving_flip l).measurable hmB),
      (measurePreserving_flip l).measureReal_preimage hmB.nullMeasurableSet,
      Finset.sum_eq_single_of_mem l (Finset.mem_univ l) (fun b _ hb => by simp [hb])] at h1
    simp only [Pi.single_eq_same] at h1
    have : 2 * |y l| / (π * t) = 2 * (|y l| / (π * t)) := by ring
    linarith
  have h1 : (mu ι).real (small y j t)ᶜ ≤ 6 / π / t := by
    calc _ ≤ _ := measureReal_mono hcover
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 2 * 2 / (π * t) + ∑ l ∈ Finset.univ.erase j, |y l| / (π * t) := by
          refine add_le_add ((tail _ ht).trans (by gcongr)) ?_
          exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hB)
      _ ≤ 2 * 2 / (π * t) + 2 / (π * t) := by
          rw [← Finset.sum_div]
          gcongr
          rw [← hy]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun i _ _ => abs_nonneg _
      _ = _ := by field_simp; norm_num
  have h2 := probReal_compl_eq_one_sub (μ := mu ι) hm
  linarith

/-- The event `c_j |y_j| > R_j` of the written proof. -/
def big (y : ι → ℝ) (j : ι) : Set (ι → ℝ) := {c | c ∈ small y j (|y j| * c j)}

lemma measurableSet_big (y : ι → ℝ) (j : ι) : MeasurableSet (big y j) :=
  (measurableSet_lt (measurable_abs_rest y j) (measurable_const.mul (measurable_pi_apply j))).inter
    (measurableSet_coord y j (measurable_const.mul (measurable_pi_apply j)))

/-- Step 3. -/
lemma big_bound (y : ι → ℝ) (hy : ∑ i, |y i| = 2) (j : ι) (hj : y j ≠ 0) (hj1 : |y j| ≤ 1) :
    |y j| * delta ≤ (mu ι).real (big y j) := by
  have hpi := pi_pos
  have hb : 0 < |y j| := abs_pos.2 hj
  set b := |y j| with hbdef
  have h1 : mu ι (big y j) = ∫⁻ s, mu ι (small y j (b * s)) ∂P := by
    rw [← (measurePreserving_resample j).measure_preimage (measurableSet_big y j).nullMeasurableSet,
      Measure.prod_apply ((measurePreserving_resample j).measurable (measurableSet_big y j))]
    refine lintegral_congr fun s => ?_
    congr 1
    ext c
    simp only [mem_preimage, big, small, mem_ofPred_eq, Function.update_self]
    rw [rest_congr y j (c' := c) (fun i hi => by rw [Function.update_of_ne hi])]
    refine and_congr Iff.rfl (forall_congr' fun l => ?_)
    refine imp_congr_right fun hl => ?_
    rw [Function.update_of_ne hl]
  have h2 : ENNReal.ofReal (b * delta) ≤ mu ι (big y j) := by
    rw [h1, P_eq, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (continuous_dens.measurable.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (ENNReal.ofReal_le_ofReal (integral_scaled hb hj1)).trans ?_
    have hpos : ∀ s ∈ Ioi (6 / π / b), 0 ≤ 1 - 6 / π / (b * s) := by
      intro s hs
      have hs' : 6 / π < b * s := by
        have := (div_lt_iff₀ hb).1 (mem_Ioi.1 hs); linarith
      rw [sub_nonneg, div_le_one (lt_trans (by positivity) hs')]
      exact hs'.le
    have hint : IntegrableOn (fun s => (1 - 6 / π / (b * s)) * dens s) (Ioi (6 / π / b)) := by
      have := integrableOn_kernel (b := 1) (a := 6 / π / b) one_pos (by positivity)
      simpa only [div_one, div_div, mul_assoc] using this
    rw [ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => mul_nonneg (hpos s hs) (dens_pos s).le))]
    refine (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun s hs => ?_)).trans
      (setLIntegral_le_lintegral (Ioi (6 / π / b)) _)
    have hs0 : 0 < s := lt_trans (by positivity) (mem_Ioi.1 hs)
    rw [mul_comm, ENNReal.ofReal_mul (dens_pos s).le, Pi.mul_apply]
    gcongr
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact small_bound y hy j (by positivity)
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2

/-- The numbers `⟨c, y⟩`, `y ∈ Y`, take both signs. -/
def bothSigns (Y : Finset (ι → ℝ)) : Set (ι → ℝ) :=
  {c | (∃ y ∈ Y, 0 < ∑ i, y i * c i) ∧ ∃ y ∈ Y, ∑ i, y i * c i < 0}

omit [DecidableEq ι] in
lemma measurableSet_bothSigns (Y : Finset (ι → ℝ)) : MeasurableSet (bothSigns Y) := by
  have e : bothSigns Y = (⋃ y ∈ Y, {c : ι → ℝ | 0 < ∑ i, y i * c i})
      ∩ ⋃ y ∈ Y, {c : ι → ℝ | ∑ i, y i * c i < 0} := by
    ext c; simp [bothSigns]
  rw [e]
  exact (Finset.measurableSet_biUnion _ fun y _ => measurableSet_lt measurable_const (by fun_prop)).inter
    (Finset.measurableSet_biUnion _ fun y _ => measurableSet_lt (by fun_prop) measurable_const)

/-- Step 1. -/
lemma step_one (Y : Finset (ι → ℝ)) (hpos : ∀ j, ∃ y ∈ Y, 0 < y j) {y : ι → ℝ} (hyY : y ∈ Y)
    (j : ι) (hj : y j < 0) :
    ∃ G : Set (ι → ℝ), MeasurableSet G ∧ G ⊆ bothSigns Y ∧
      G ⊆ {c | ∀ l, l ≠ j → |y l * c l| < |y j * c j|} ∧ (mu ι).real G = (mu ι).real (big y j) := by
  obtain ⟨z, hzY, hz⟩ := hpos j
  have hb : 0 < |y j| := abs_pos.2 hj.ne
  have hyj : y j = -|y j| := by rw [abs_of_neg hj]; ring
  let H : Set (ι → ℝ) := {c | -rest z j c / z j ≤ rest y j c / |y j|}
  have hH : MeasurableSet H :=
    measurableSet_le ((measurable_rest z j).neg.div_const _) ((measurable_rest y j).div_const _)
  have hr : ∀ (w c : ι → ℝ), rest w j (flip j c) = rest w j c := fun w c =>
    rest_congr w j fun i hi => flip_ne hi c
  have hf := measurePreserving_flip j (ι := ι)
  have hG := measurableSet_big y j
  refine ⟨big y j ∩ H ∪ flip j ⁻¹' (big y j ∩ Hᶜ), (hG.inter hH).union
    (hf.measurable (hG.inter hH.compl)), ?_, ?_, ?_⟩
  · rintro c (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h3 : |rest y j c| < |y j| * c j := h1.1
      have h4 : -rest z j c / z j < c j :=
        lt_of_le_of_lt h2 (by rw [div_lt_iff₀ hb]; linarith [le_abs_self (rest y j c)])
      rw [div_lt_iff₀ hz] at h4
      refine ⟨⟨z, hzY, ?_⟩, ⟨y, hyY, ?_⟩⟩
      · rw [sum_eq_rest z j]; linarith
      · rw [sum_eq_rest y j, hyj]; linarith [le_abs_self (rest y j c)]
    · have h3 : |rest y j (flip j c)| < |y j| * flip j c j := h1.1
      have h2 : ¬ -rest z j (flip j c) / z j ≤ rest y j (flip j c) / |y j| := h2
      rw [hr, flip_same] at h3
      rw [hr, hr, not_le] at h2
      have h4 : c j < -rest z j c / z j :=
        lt_trans (by rw [lt_div_iff₀ hb]; linarith [neg_abs_le (rest y j c)]) h2
      rw [lt_div_iff₀ hz] at h4
      refine ⟨⟨y, hyY, ?_⟩, ⟨z, hzY, ?_⟩⟩
      · rw [sum_eq_rest y j, hyj]; linarith [neg_abs_le (rest y j c)]
      · rw [sum_eq_rest z j]; linarith
  · rintro c (⟨h1, -⟩ | ⟨h1, -⟩) l hl
    · refine (h1.2 l hl).trans_le ?_
      rw [abs_mul]; gcongr; exact le_abs_self _
    · have h3 := h1.2 l hl
      rw [flip_ne hl, flip_same] at h3
      refine h3.trans_le ?_
      rw [abs_mul]; gcongr; exact neg_le_abs _
  · have hdisj : Disjoint (big y j ∩ H) (flip j ⁻¹' (big y j ∩ Hᶜ)) := by
      rw [Set.disjoint_left]
      rintro c ⟨-, h1⟩ ⟨-, h2⟩
      apply h2
      change -rest z j (flip j c) / z j ≤ rest y j (flip j c) / |y j|
      rw [hr, hr]; exact h1
    rw [measureReal_union hdisj (hf.measurable (hG.inter hH.compl)),
      hf.measureReal_preimage (hG.inter hH.compl).nullMeasurableSet,
      ← measureReal_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
        (hG.inter hH.compl), inter_union_compl]

/-- The Lemma for a set that contains a vector with absolute sum `2`. -/
lemma sign_lemma_normalized (Y : Finset (ι → ℝ)) (hpos : ∀ j, ∃ y ∈ Y, 0 < y j) {y : ι → ℝ}
    (hyY : y ∈ Y) (hsum : ∑ i, y i = 0) (hy : ∑ i, |y i| = 2) :
    delta ≤ (mu ι).real (bothSigns Y) := by
  classical
  set N := Finset.univ.filter fun j => y j < 0 with hN
  have hN1 : ∑ j ∈ N, |y j| = 1 := by
    have h1 : ∑ j, (|y j| - y j) / 2 = 1 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, hy]; norm_num
    rw [← h1, hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  have hmem : ∀ j : N, y j < 0 := fun j => (Finset.mem_filter.1 j.2).2
  choose G hGm hG1 hG2 hG3 using fun j : N => step_one Y hpos hyY j (hmem j)
  have hdisj : Pairwise fun i j => Disjoint (G i) (G j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro c hi hj
    have hne : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
    exact lt_asymm (hG2 i hi j hne.symm) (hG2 j hj i hne)
  calc delta = ∑ j ∈ N, |y j| * delta := by rw [← Finset.sum_mul, hN1, one_mul]
    _ = ∑ j : N, |y j| * delta := (Finset.sum_coe_sort N fun j => |y j| * delta).symm
    _ ≤ ∑ j : N, (mu ι).real (G j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hG3 j]
        refine big_bound y hy j (hmem j).ne ?_
        rw [← hN1]
        exact Finset.single_le_sum (f := fun j => |y j|) (fun i _ => abs_nonneg _) j.2
    _ = (mu ι).real (⋃ j, G j) := by
        rw [measureReal_iUnion_fintype hdisj hGm]
    _ ≤ _ := measureReal_mono (iUnion_subset hG1)

omit [DecidableEq ι] in
/-- **The Lemma of Section 1.** Let `Y` be a finite set of vectors with coordinate sum `0` such
that for each coordinate `j` some `y ∈ Y` has `0 < y j`. If the coordinates of `c` are independent
standard Cauchy variables, then `⟨c, y⟩` takes a positive and a negative value on `Y` with
probability at least `δ = (arctan (π/6) - (3/π) log (1 + π²/36)) / π`. -/
theorem sign_lemma [Nonempty ι] (Y : Finset (ι → ℝ)) (hsum : ∀ y ∈ Y, ∑ i, y i = 0)
    (hpos : ∀ j, ∃ y ∈ Y, 0 < y j) :
    1 / π * (arctan (π / 6) - 3 / π * log (1 + π ^ 2 / 36)) ≤
      (Measure.pi fun _ : ι => cauchyMeasure 0 1).real
        {c | (∃ y ∈ Y, 0 < ∑ i, y i * c i) ∧ ∃ y ∈ Y, ∑ i, y i * c i < 0} := by
  classical
  change delta ≤ (mu ι).real (bothSigns Y)
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨y, hyY, hyj⟩ := hpos j
  have hs : 0 < ∑ i, |y i| :=
    Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨j, Finset.mem_univ j, abs_pos.2 hyj.ne'⟩
  set lam := 2 / ∑ i, |y i| with hlam
  have hl : 0 < lam := by positivity
  have hscale : ∀ z c : ι → ℝ, ∑ i, (lam • z) i * c i = lam * ∑ i, z i * c i := by
    intro z c
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
  have hneg : ∀ t : ℝ, lam * t < 0 ↔ t < 0 := fun t => by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hl, neg_pos]
  have e : bothSigns (Y.image fun z => lam • z) = bothSigns Y := by
    ext c
    simp only [bothSigns, mem_ofPred_eq, Finset.exists_mem_image, hscale, mul_pos_iff_of_pos_left hl, hneg]
  rw [← e]
  refine sign_lemma_normalized (y := lam • y) _ (fun j => ?_) (Finset.mem_image_of_mem _ hyY) ?_ ?_
  · obtain ⟨z, hz, hzj⟩ := hpos j
    exact ⟨lam • z, Finset.mem_image_of_mem _ hz, by simpa using mul_pos hl hzj⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum y hyY, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, abs_of_pos hl]
    rw [hlam]; field_simp

end InterleavingConvexCurves
