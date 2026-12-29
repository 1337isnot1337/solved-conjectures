import Conjectures.ErdosTuranConjugacyClassOrders.TheoremB

/-!
# The pair of counts and the limiting distribution
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ErdosTuranConjugacyClassOrders

/-- `N_-(x)`: the number of `q ≤ B_n(x)` of the chosen kind that do not divide `m`. -/
noncomputable def lowCount (Q : ℕ → Prop) (n : ℕ) (x : ℝ) (m : ℕ) : ℕ :=
  missingCount Q {q | (q : ℝ) ≤ lowerThreshold n x} m

/-- `N_+(y)`: the number of `q ≥ C_n(y)` of the chosen kind that divide `m`. -/
noncomputable def highCount (Q : ℕ → Prop) (n : ℕ) (y : ℝ) (m : ℕ) : ℕ :=
  dividingCount Q {q | upperThreshold n y ≤ q} m

/-- The common order of a class of `S_n` is not zero. -/
lemma classOrder_ne_zero {n : ℕ} (c : ConjClasses (Equiv.Perm (Fin n))) : classOrder c ≠ 0 := by
  obtain ⟨g⟩ := c
  exact (orderOf_pos g).ne'

section pair

lemma pi_pair (a b : ℝ≥0) (l : Fin 1 ⊕ Fin 1 → ℝ≥0) (ha : l (Sum.inl 0) = a)
    (hb : l (Sum.inr 0) = b) (E : Set (ℕ × ℕ)) :
    (Measure.pi fun c => poissonMeasure (l c)).real {f | (f (Sum.inl 0), f (Sum.inr 0)) ∈ E} =
      ((poissonMeasure a).prod (poissonMeasure b)).real E := by
  have hm : Measurable fun f : Fin 1 ⊕ Fin 1 → ℕ => (f (Sum.inl 0), f (Sum.inr 0)) := by fun_prop
  have h : (poissonMeasure a).prod (poissonMeasure b) =
      (Measure.pi fun c => poissonMeasure (l c)).map
        fun f => (f (Sum.inl 0), f (Sum.inr 0)) := by
    refine Measure.prod_eq fun s t _ _ => ?_
    rw [Measure.map_apply hm ((Set.to_countable _).measurableSet)]
    have e : (fun f : Fin 1 ⊕ Fin 1 → ℕ => (f (Sum.inl 0), f (Sum.inr 0))) ⁻¹' s ×ˢ t =
        Set.univ.pi (Sum.elim (fun _ => s) fun _ => t) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · rintro ⟨h1, h2⟩ (i | i)
        · rw [Subsingleton.elim i 0]; exact h1
        · rw [Subsingleton.elim i 0]; exact h2
      · intro h; exact ⟨h (Sum.inl 0), h (Sum.inr 0)⟩
    rw [e, Measure.pi_pi, Fintype.prod_sum_type]
    simp [ha, hb]
  rw [h, map_measureReal_apply hm (Set.to_countable _).measurableSet]
  rfl

/-- **Theorem B, the pair of counts.** For fixed `x` and `y`, the joint law of `N_-(x)` and
`N_+(y)` for a uniform conjugacy class of `S_n` is within `C (log log n)^2 / log n` of the law of
two independent Poisson variables of means `λ(x)` and `ν(y)`, uniformly over all events. Each count
may use all prime powers or primes only. -/
theorem pair_poisson {Q₁ Q₂ : ℕ → Prop}
    (hQ₁ : Q₁ = IsPrimePow ∨ Q₁ = Nat.Prime) (hQ₂ : Q₂ = IsPrimePow ∨ Q₂ = Nat.Prime)
    (x y : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ E : Set (ℕ × ℕ),
      |orderProb n {m | (lowCount Q₁ n x m, highCount Q₂ n y m) ∈ E} -
        ((poissonMeasure (lowMean x).toNNReal).prod
          (poissonMeasure (highMean y).toNNReal)).real E| ≤
        C * (log (log n) ^ 2 / log n) := by
  obtain ⟨C, hC, h⟩ := bands_poisson hQ₁ hQ₂ (x := fun _ : Fin 1 => x) (y := fun _ : Fin 1 => y)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  refine ⟨C, hC, fun n hn E => ?_⟩
  have h1 := h n hn {f | (f (Sum.inl 0), f (Sum.inr 0)) ∈ E}
  rw [pi_pair (lowMean x).toNNReal (highMean y).toNNReal _ (by simp [bandMeans, bandDiff])
    (by simp [bandMeans, bandDiff])] at h1
  have e : {m | bandCounts Q₁ Q₂ n (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) m ∈
      {f : Fin 1 ⊕ Fin 1 → ℕ | (f (Sum.inl 0), f (Sum.inr 0)) ∈ E}} =
      {m | (lowCount Q₁ n x m, highCount Q₂ n y m) ∈ E} := by
    ext m
    simp [bandCounts, lowCount, highCount, lowBand, highBand]
  rw [e] at h1
  exact h1

/-- Both counts vanish exactly when the least missing prime power exceeds `B_n(x)` and every prime
power dividing the order is less than `C_n(y)`. -/
theorem both_vanish_iff (n : ℕ) (x y : ℝ) {m : ℕ} (hm : m ≠ 0) :
    lowCount IsPrimePow n x m = 0 ∧ highCount IsPrimePow n y m = 0 ↔
      lowerThreshold n x < (sInf {q : ℕ | IsPrimePow q ∧ ¬ q ∣ m} : ℕ) ∧
        ∀ q : ℕ, IsPrimePow q → q ∣ m → (q : ℝ) < upperThreshold n y := by
  have hne : {q : ℕ | IsPrimePow q ∧ ¬ q ∣ m}.Nonempty := by
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (m + 1)
    exact ⟨p, hpp.isPrimePow, fun h => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h; omega⟩
  refine and_congr ?_ ?_
  · have hfin : {q : ℕ | q ∈ {q : ℕ | (q : ℝ) ≤ lowerThreshold n x} ∧ IsPrimePow q ∧
        ¬ q ∣ m}.Finite :=
      (Set.finite_Iic ⌊lowerThreshold n x⌋₊).subset fun q hq => Nat.le_floor hq.1
    rw [lowCount, missingCount, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
    constructor
    · intro h
      by_contra h1
      exact h _ ⟨not_lt.1 h1, Nat.sInf_mem hne⟩
    · rintro h q ⟨h1, h2⟩
      have h3 : ((sInf {q : ℕ | IsPrimePow q ∧ ¬ q ∣ m} : ℕ) : ℝ) ≤ q :=
        Nat.cast_le.2 (Nat.sInf_le h2)
      exact absurd (h.trans_le h3) (not_lt.2 h1)
  · have hfin : {q : ℕ | q ∈ {q : ℕ | upperThreshold n y ≤ q} ∧ IsPrimePow q ∧ q ∣ m}.Finite :=
      (Set.finite_Iic m).subset fun q hq => Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hq.2.2
    rw [highCount, dividingCount, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
    exact ⟨fun h q h1 h2 => not_le.1 fun h3 => h q ⟨h3, h1, h2⟩,
      fun h q ⟨h1, h2, h3⟩ => not_lt.2 h1 (h q h2 h3)⟩

end pair

/-- `K(n, x)`: the number of conjugacy classes of `S_n` whose common element order is divisible by
every prime power at most `B_n(x)`. -/
noncomputable def coveredClasses (n : ℕ) (x : ℝ) : ℕ :=
  Nat.card {c : ConjClasses (Equiv.Perm (Fin n)) //
    ∀ q : ℕ, IsPrimePow q → (q : ℝ) ≤ lowerThreshold n x → q ∣ classOrder c}

/-- The limiting distribution function. -/
noncomputable def limitLaw (x : ℝ) : ℝ := exp (-(8 * √π * exp (-x / 2)))

lemma covered_eq (n : ℕ) (x : ℝ) :
    (coveredClasses n x : ℝ) / Nat.card (Nat.Partition n) =
      orderProb n {m | m ≠ 0 ∧ lowCount IsPrimePow n x m = 0} := by
  rw [coveredClasses, orderProb, card_conjClasses]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  have hfin : {q : ℕ | q ∈ {q : ℕ | (q : ℝ) ≤ lowerThreshold n x} ∧ IsPrimePow q ∧
      ¬ q ∣ classOrder c}.Finite :=
    (Set.finite_Iic ⌊lowerThreshold n x⌋₊).subset fun q hq => Nat.le_floor hq.1
  rw [Set.mem_ofPred_eq, lowCount, missingCount, Set.ncard_eq_zero hfin,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · exact fun h => ⟨classOrder_ne_zero c, fun q ⟨h1, h2, h3⟩ => h3 (h q h2 h1)⟩
  · exact fun h q h1 h2 => not_not.1 fun h3 => h.2 q ⟨h2, h1, h3⟩

lemma orderProb_ne_zero (n : ℕ) (E : Set ℕ) :
    orderProb n {m | m ≠ 0 ∧ m ∈ E} = orderProb n E := by
  unfold orderProb
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c =>
    ⟨fun h => h.2, fun h => ⟨classOrder_ne_zero c, h⟩⟩)

/-- **The limit with a rate.** -/
theorem covered_rate (x : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    |(coveredClasses n x : ℝ) / Nat.card (Nat.Partition n) - limitLaw x| ≤
      C * (log (log n) ^ 2 / log n) := by
  obtain ⟨C, hC, h⟩ := pair_poisson (Or.inl rfl) (Or.inl rfl) x 0
  refine ⟨C, hC, fun n hn => ?_⟩
  have h1 := h n hn {z | z.1 = 0}
  have e : ((poissonMeasure (lowMean x).toNNReal).prod
      (poissonMeasure (highMean 0).toNNReal)).real {z | z.1 = 0} = limitLaw x := by
    have : {z : ℕ × ℕ | z.1 = 0} = {0} ×ˢ Set.univ := by ext; simp
    rw [this, measureReal_prod_prod, probReal_univ, mul_one, poissonMeasure_real_singleton,
      Real.coe_toNNReal _ (lowMean_pos x).le]
    simp [limitLaw, lowMean]
  rw [e] at h1
  have h2 : orderProb n {m | m ≠ 0 ∧ lowCount IsPrimePow n x m = 0} =
      orderProb n {m | lowCount IsPrimePow n x m = 0} :=
    orderProb_ne_zero n {m | lowCount IsPrimePow n x m = 0}
  rw [covered_eq, h2]
  exact h1

lemma tendsto_rateB : Tendsto rateB atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) :=
    (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  exact h1.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **The answer to the question of Erdős and Turán.** For every real `x`, the proportion of
conjugacy classes of `S_n` whose common element order is divisible by every prime power at most
`B_n(x)` tends to `exp (-8 √π e^{-x/2})`. -/
theorem covered_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (coveredClasses n x : ℝ) / Nat.card (Nat.Partition n)) atTop
      (𝓝 (exp (-(8 * √π * exp (-x / 2))))) := by
  obtain ⟨C, -, h⟩ := covered_rate x
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n =>
    norm_nonneg _) ?_ (by simpa using tendsto_rateB.const_mul C))
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact h n hn

/-- The same limit for uniform partitions of `n` and the least common multiple of the parts. -/
theorem covered_partitions_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (Nat.card {μ : Nat.Partition n // ∀ p r : ℕ, p.Prime → 1 ≤ r →
      ((p ^ r : ℕ) : ℝ) ≤ lowerThreshold n x → p ^ r ∣ μ.parts.lcm} : ℝ) /
        Nat.card (Nat.Partition n)) atTop (𝓝 (exp (-(8 * √π * exp (-x / 2))))) := by
  refine (covered_limit x).congr fun n => ?_
  have h := orderProb_eq n {m | ∀ q : ℕ, IsPrimePow q → (q : ℝ) ≤ lowerThreshold n x → q ∣ m}
  rw [orderProb, card_conjClasses, partProb] at h
  refine h.trans ?_
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun μ => ?_)
  constructor
  · exact fun h p r hp hr h1 => h _ (hp.isPrimePow.pow (by omega)) h1
  · intro h q hq h1
    obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff q).1 hq
    exact h p r hp hr h1

/-- The limit is a continuous strictly increasing distribution function. -/
theorem limitLaw_distribution : Continuous limitLaw ∧ StrictMono limitLaw ∧
    Tendsto limitLaw atBot (𝓝 0) ∧ Tendsto limitLaw atTop (𝓝 1) := by
  have hc : 0 < 8 * √π := by positivity
  refine ⟨by unfold limitLaw; fun_prop, fun x x' h => ?_, ?_, ?_⟩
  · unfold limitLaw
    have : exp (-x' / 2) < exp (-x / 2) := exp_lt_exp.2 (by linarith)
    exact exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left this hc))
  · have h1 : Tendsto (fun x : ℝ => -x / 2) atBot atTop :=
      tendsto_neg_atBot_atTop.atTop_div_const two_pos
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_exp_atTop.comp h1).const_mul_atTop hc)
  · have h1 : Tendsto (fun x : ℝ => -x / 2) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const two_pos
    have h2 := ((tendsto_exp_atBot.comp h1).const_mul (8 * √π)).neg
    have h3 := (continuous_exp.tendsto _).comp h2
    rw [mul_zero, neg_zero, exp_zero] at h3
    exact h3

/-- The band counts converge jointly to independent Poisson variables. -/
theorem bands_tendsto {Q₁ Q₂ : ℕ → Prop}
    (hQ₁ : Q₁ = IsPrimePow ∨ Q₁ = Nat.Prime) (hQ₂ : Q₂ = IsPrimePow ∨ Q₂ = Nat.Prime)
    {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : Monotone x) (hy : Monotone y)
    (E : Set (Fin I ⊕ Fin J → ℕ)) :
    Tendsto (fun n => orderProb n {m | bandCounts Q₁ Q₂ n x y m ∈ E}) atTop
      (𝓝 ((Measure.pi fun c => poissonMeasure (bandMeans x y c)).real E)) := by
  obtain ⟨C, -, h⟩ := bands_poisson hQ₁ hQ₂ hx hy
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n =>
    norm_nonneg _) ?_ (by simpa using tendsto_rateB.const_mul C))
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact h n hn E

end ErdosTuranConjugacyClassOrders
