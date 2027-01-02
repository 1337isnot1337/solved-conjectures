module

public import Conjectures.ErdosBarrierHeights.ModelLimit

/-!
# Independence of the winner and the crossing count in the Poisson model

The winner is found among the indices `h ≤ L / 2`, where with probability tending to one every
Poisson variable exceeds its index. The crossing count is therefore determined, up to an event of
vanishing probability, by the disjoint set of later indices.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

/-- The number of indices `h ∈ I` with `h < y_h`, as a real number. -/
noncomputable def crossing (I : Finset ℕ) (y : ↥I → ℕ) : ℝ :=
  ∑ h : ↥I, if (h : ℕ) < y h then 1 else 0

theorem poisson_low_le (r : ℝ≥0) (m : ℕ) :
    (poissonMeasure r).real (Iic m) ≤ 2 ^ m * Real.exp (-r / 2) := by
  have e : (Iic m : Set ℕ) = ↑(Finset.range (m + 1)) := by ext n; simp
  rw [e, ← sum_measureReal_singleton]
  calc ∑ n ∈ Finset.range (m + 1), (poissonMeasure r).real {n}
      ≤ ∑ n ∈ Finset.range (m + 1), 2 ^ m * Real.exp (-r) * ((r / 2 : ℝ) ^ n / n.factorial) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [poissonMeasure_real_singleton]
        have h1 : (2 : ℝ) ^ n ≤ 2 ^ m :=
          pow_le_pow_right₀ (by norm_num) (by simp only [Finset.mem_range] at hn; omega)
        have h2 : (r : ℝ) ^ n = 2 ^ n * (r / 2 : ℝ) ^ n := by rw [← mul_pow]; congr 1; ring
        rw [h2]
        have h3 : 0 ≤ Real.exp (-(r : ℝ)) * ((r / 2 : ℝ) ^ n / n.factorial) := by positivity
        calc _ = 2 ^ n * (Real.exp (-(r : ℝ)) * ((r / 2 : ℝ) ^ n / n.factorial)) := by ring
          _ ≤ 2 ^ m * (Real.exp (-(r : ℝ)) * ((r / 2 : ℝ) ^ n / n.factorial)) := by gcongr
          _ = _ := by ring
    _ = 2 ^ m * Real.exp (-r) * ∑ n ∈ Finset.range (m + 1), (r / 2 : ℝ) ^ n / n.factorial := by
        rw [Finset.mul_sum]
    _ ≤ 2 ^ m * Real.exp (-r) * Real.exp (r / 2) := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) _
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The coordinates in `1, …, m`, with value zero at indices outside `I`. -/
def early (I : Finset ℕ) (m : ℕ) (y : ↥I → ℕ) : ↥(Finset.Icc 1 m) → ℕ :=
  fun j => if h : j.1 ∈ I then y ⟨j.1, h⟩ else 0

theorem winner_early {D m c : ℕ} (hm : m ≤ D) {y : ↥(Finset.Icc 1 D) → ℕ}
    (hy : y ∈ decided (Finset.Icc 1 D) c) (hw : (winner (Finset.Icc 1 D) c y).2 ≤ m) :
    winner (Finset.Icc 1 m) c (early (Finset.Icc 1 D) m y) = winner (Finset.Icc 1 D) c y := by
  apply winner_eq
  obtain ⟨⟨hh, he⟩, ho⟩ := winner_mem hy
  set q := winner (Finset.Icc 1 D) c y
  have hsub : ∀ j ∈ Finset.Icc 1 m, j ∈ Finset.Icc 1 D := fun j hj => by
    simp only [Finset.mem_Icc] at hj ⊢; omega
  have hq : q.2 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hh).1, hw⟩
  refine ⟨⟨hq, ?_⟩, fun j hj => ?_⟩
  · simp only [early]; rw [dite_eq_left hh]; exact he
  · simp only [early]; rw [dite_eq_left (hsub j.1 j.2)]
    exact ho ⟨j.1, hsub j.1 j.2⟩ hj

/-- The crossing count with every index up to `m` counted. -/
noncomputable def lateCrossing (I : Finset ℕ) (m : ℕ) (y : ↥I → ℕ) : ℝ :=
  ∑ h : ↥I, if (h : ℕ) ≤ m then 1 else if (h : ℕ) < y h then 1 else 0

theorem early_late_indep (I : Finset ℕ) (r : ℝ≥0) (m : ℕ) {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] (φ : (↥(Finset.Icc 1 m) → ℕ) → E) (ψ : ℝ → F) :
    IndepFun (fun y => φ (early I m y)) (fun y => ψ (lateCrossing I m y))
      (poissonRow I r : Measure (↥I → ℕ)) := by
  classical
  have h0 : iIndepFun (fun (i : ↥I) (y : ↥I → ℕ) => y i)
      (Measure.pi fun _ : ↥I => poissonMeasure r) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  set S : Finset ↥I := Finset.univ.filter fun i => i.1 ≤ m
  set T : Finset ↥I := Finset.univ.filter fun i => ¬ i.1 ≤ m
  have hST : Disjoint S T := Finset.disjoint_filter_filter_not _ _ _
  have h1 := h0.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  set g : (↥S → ℕ) → E := fun z => φ fun j =>
    if h : ∃ hj : j.1 ∈ I, (⟨j.1, hj⟩ : ↥I) ∈ S then z ⟨⟨j.1, h.choose⟩, h.choose_spec⟩ else 0
  set k : (↥T → ℕ) → F := fun z => ψ (∑ h : ↥I, if (h : ℕ) ≤ m then 1 else
    if (h : ℕ) < (if hT : h ∈ T then z ⟨h, hT⟩ else 0) then 1 else 0)
  have h2 := h1.comp (φ := g) (ψ := k) .of_discrete .of_discrete
  convert h2 using 1
  · ext y
    simp only [Function.comp, g]
    congr 1
    ext j
    have hjm : j.1 ≤ m := (Finset.mem_Icc.1 j.2).2
    simp only [early]
    by_cases hj : j.1 ∈ I
    · rw [dite_eq_left hj, dite_eq_left ⟨hj, by simp [S, hjm]⟩]
    · rw [dite_eq_right hj, dite_eq_right (fun h => hj h.choose)]
  · ext y
    simp only [Function.comp, k, lateCrossing]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hm : h.1 ≤ m
    · simp [hm]
    · have hT : h ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ h, hm⟩
      rw [ite_eq_right hm, ite_eq_right hm, dite_eq_left hT]
  · rfl

section

variable {L : ℕ → ℝ} {r : ℕ → ℝ≥0} {D c : ℕ → ℕ}

theorem early_low_tendsto (hL : Tendsto L atTop atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in atTop, |(r i : ℝ) - L i| ≤ C * Real.log (L i)) :
    Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i) :
      Measure (↥(Finset.Icc 1 (D i)) → ℕ))
      {y | ∃ h : ↥(Finset.Icc 1 (D i)), h.1 ≤ ⌊L i / 2⌋₊ ∧ y h ≤ h.1}) atTop (𝓝 0) := by
  have hrat := mean_ratio_tendsto hL hC
  have hlim : Tendsto (fun i => L i * Real.exp (-(1 / 10) * L i)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hL.atTop_div_const (show (0 : ℝ) < 10 by norm_num))).const_mul 10
    rw [mul_zero] at h
    refine h.congr fun i => ?_
    simp only [Function.comp, pow_one]
    rw [show -(L i / 10) = -(1 / 10) * L i by ring]
    ring
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hrat.eventually_const_lt (show (9 / 10 : ℝ) < 1 by norm_num),
    hL.eventually_gt_atTop 0] with i h1 h0
  rw [lt_div_iff₀ h0] at h1
  set m := ⌊L i / 2⌋₊ with hm
  have hmL : (m : ℝ) ≤ L i / 2 := Nat.floor_le (by positivity)
  have hsub : {y : ↥(Finset.Icc 1 (D i)) → ℕ | ∃ h : ↥(Finset.Icc 1 (D i)),
      h.1 ≤ m ∧ y h ≤ h.1} ⊆
      ⋃ h ∈ (Finset.univ.filter fun h : ↥(Finset.Icc 1 (D i)) => h.1 ≤ m),
        (fun y => y h) ⁻¹' (Iic m) := by
    rintro y ⟨h, h2, h3⟩
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_preimage, mem_Iic]
    exact ⟨h, h2, h3.trans h2⟩
  have hone : ∀ h : ↥(Finset.Icc 1 (D i)),
      (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure (↥(Finset.Icc 1 (D i)) → ℕ))
        ((fun y => y h) ⁻¹' (Iic m)) ≤ ENNReal.ofReal (2 ^ m * Real.exp (-(r i) / 2)) := by
    intro h
    have hmp := measurePreserving_eval (fun _ : ↥(Finset.Icc 1 (D i)) => poissonMeasure (r i)) h
    have e : (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure (↥(Finset.Icc 1 (D i)) → ℕ))
        ((fun y => y h) ⁻¹' (Iic m)) = poissonMeasure (r i) (Iic m) :=
      hmp.measure_preimage measurableSet_Iic.nullMeasurableSet
    rw [e, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (poisson_low_le _ _)
  have hcard : (Finset.univ.filter fun h : ↥(Finset.Icc 1 (D i)) => h.1 ≤ m).card ≤ m := by
    calc _ ≤ (Finset.Icc 1 m).card := by
          refine Finset.card_le_card_of_injOn (fun h => h.1) ?_ (fun a _ b _ h => Subtype.ext h)
          intro h hh
          have h1 := (Finset.mem_Icc.1 h.2).1
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hh
          simp only [Finset.coe_Icc, mem_Icc]; exact ⟨h1, hh⟩
      _ = m := by simp
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun h _ => hone h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  have h3 : (2 : ℝ) ^ m * Real.exp (-(r i) / 2) ≤ Real.exp (-(1 / 10) * L i) := by
    rw [h2, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := Real.log_two_lt_d9
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    nlinarith
  have h4 : ((Finset.univ.filter fun h : ↥(Finset.Icc 1 (D i)) => h.1 ≤ m).card : ℝ) ≤ L i := by
    have : ((Finset.univ.filter fun h : ↥(Finset.Icc 1 (D i)) => h.1 ≤ m).card : ℝ) ≤ m := by
      exact_mod_cast hcard
    linarith
  exact mul_le_mul h4 h3 (by positivity) h0.le

/-- **Joint limit in the Poisson model.** A weak limit of the crossing count, in any
normalization, holds jointly with that of the winner, and the two limits are independent. -/
theorem model_joint_tendsto (hL : Tendsto L atTop atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in atTop, |(r i : ℝ) - L i| ≤ C * Real.log (L i))
    (hD : ∀ᶠ i in atTop, L i ≤ D i)
    (hc : Tendsto (fun i => (c i : ℝ) / barrierScale (L i)) atTop (𝓝 0))
    (cc s : ℕ → ℝ) {Z : ProbabilityMeasure ℝ}
    (hW : Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i)).map
      (fun y => (crossing _ y - cc i) / s i)) atTop (𝓝 Z)) :
    Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i)).map
      (fun y => (winnerStat _ (c i) (L i) y, (crossing _ y - cc i) / s i)))
      atTop (𝓝 (heightLaw.prod Z)) := by
  have hLa : Tendsto (fun i => L i / barrierScale (L i)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.comp hL)
    filter_upwards [barrierScale_le_sqrt hL, hL.eventually_gt_atTop 0] with i h1 h0
    have ha := barrierScale_pos h0
    rw [le_div_iff₀ ha]
    calc √(L i) * barrierScale (L i) ≤ √(L i) * √(L i) := by gcongr
      _ = L i := Real.mul_self_sqrt h0.le
  have hDa : Tendsto (fun i => (D i : ℝ) / barrierScale (L i)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hLa
    filter_upwards [hD, hL.eventually_gt_atTop 0] with i h1 h0
    have := barrierScale_pos h0
    gcongr
  set m : ℕ → ℕ := fun i => ⌊L i / 2⌋₊ with hm
  have hma : Tendsto (fun i => (m i : ℝ) / barrierScale (L i)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hLa.atTop_div_const (show (0 : ℝ) < 4 by norm_num))
    filter_upwards [hL.eventually_ge_atTop 4] with i h1
    have := barrierScale_pos (show 0 < L i by linarith)
    rw [div_right_comm]
    have h2 := Nat.lt_floor_add_one (L i / 2)
    have h3 : L i / 4 ≤ m i := by simp only [hm]; linarith
    gcongr
  have hmD : ∀ᶠ i in atTop, m i ≤ D i := by
    filter_upwards [hD, hL.eventually_gt_atTop 0] with i h1 h0
    have := Nat.floor_le (show 0 ≤ L i / 2 by positivity)
    have h2 : (m i : ℝ) ≤ D i := by simp only [hm]; linarith
    exact_mod_cast h2
  set B : (i : ℕ) → Set (↥(Finset.Icc 1 (D i)) → ℕ) := fun i =>
    ((decided (Finset.Icc 1 (D i)) (c i))ᶜ ∪
      {y | m i < (winner (Finset.Icc 1 (D i)) (c i) y).2}) ∪
      {y | ∃ h : ↥(Finset.Icc 1 (D i)), h.1 ≤ ⌊L i / 2⌋₊ ∧ y h ≤ h.1} with hB
  have hB0 : Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure _) (B i)) atTop
      (𝓝 0) := by
    have h := ((undecided_tendsto hL hC hDa hc).add (late_winner_tendsto hL hC hDa hc hma)).add
      (early_low_tendsto (D := D) hL hC)
    simp only [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun i => ?_
    exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  have hT : ∀ᶠ i in atTop, ∀ y, y ∉ B i → winnerStat (Finset.Icc 1 (D i)) (c i) (L i) y =
      winnerStat (Finset.Icc 1 (m i)) (c i) (L i) (early _ (m i) y) := by
    filter_upwards [hmD] with i h1 y hy
    simp only [hB, mem_union, not_or, mem_compl_iff, not_not, mem_ofPred_eq, not_lt] at hy
    unfold winnerStat
    rw [winner_early h1 hy.1.1 hy.1.2]
  have hW' : ∀ i, ∀ y, y ∉ B i → (crossing (Finset.Icc 1 (D i)) y - cc i) / s i =
      (lateCrossing _ (m i) y - cc i) / s i := by
    intro i y hy
    simp only [hB, mem_union, not_or, mem_ofPred_eq, not_exists, not_and, not_le] at hy
    congr 2
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases h2 : h.1 ≤ m i
    · rw [ite_eq_left h2, ite_eq_left (hy.2 h h2)]
    · rw [ite_eq_right h2]
  have l1 := weak_of_eq (fun i => poissonRow (Finset.Icc 1 (D i)) (r i))
    (g := fun i y => winnerStat (Finset.Icc 1 (m i)) (c i) (L i) (early _ (m i) y))
    (fun _ => .of_discrete) (fun _ => .of_discrete) (winner_law_tendsto hL hC hDa hc) hT hB0
  have l2 := weak_of_eq (fun i => poissonRow (Finset.Icc 1 (D i)) (r i))
    (g := fun i y => (lateCrossing _ (m i) y - cc i) / s i)
    (fun _ => .of_discrete) (fun _ => .of_discrete) hW (.of_forall hW') hB0
  have l3 := (ProbabilityMeasure.continuous_prod.tendsto (heightLaw, Z)).comp (l1.prodMk_nhds l2)
  have l4 : Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i)).map
      (fun y => (winnerStat (Finset.Icc 1 (m i)) (c i) (L i) (early _ (m i) y),
        (lateCrossing _ (m i) y - cc i) / s i))) atTop (𝓝 (heightLaw.prod Z)) := by
    refine l3.congr fun i => ?_
    apply Subtype.ext
    have hind := early_late_indep (Finset.Icc 1 (D i)) (r i) (m i)
      (winnerStat (Finset.Icc 1 (m i)) (c i) (L i)) (fun w => (w - cc i) / s i)
    exact ((indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).1 hind).symm
  refine weak_of_eq (fun i => poissonRow (Finset.Icc 1 (D i)) (r i))
    (fun _ => .of_discrete) (fun _ => .of_discrete) l4 ?_ hB0
  filter_upwards [hT] with i h1 y hy
  rw [h1 y hy, hW' i y hy]

end

end ErdosBarrierHeights
