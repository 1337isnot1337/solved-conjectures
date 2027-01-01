import Conjectures.PartialCubeProfiles.Long

/-! # Compactness of the set of profiles -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

lemma Prof.mono {h : Eu d → ℝ} {D D' : ℝ} {b b' : ℝ≥0∞} (H : Prof h D b) (h1 : D ≤ D') (h2 : b ≤ b') : Prof h D' b' :=
  ⟨H.meas, H.nonneg, H.hom.mono h1, H.mass.trans h2⟩

lemma cap_nonneg [NeZero d] (V : Pat d) : 0 ≤ cap V :=
  Finset.sum_nonneg fun u _ => mul_nonneg (by linarith [(wt_pat V).le_one u]) ((wt_pat V).futInf_nonneg u)

/-- The statistics of profiles of bounded energy are bounded. -/
lemma prof_bdd [NeZero d] (hd : 3 ≤ d) (D : ℝ) (i : Option (Pat d) × Tst d) : ∃ C : ℝ, ∀ h, Hom h D → |prof h i| ≤ C := by
  obtain ⟨o, φ, hφ, hc⟩ := i
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp hφ hc
  obtain ⟨R', hR'⟩ := hc.isCompact.isBounded.subset_ball 0
  set R := max R' 1
  have hR : tsupport φ ⊆ Metric.ball 0 R := hR'.trans (Metric.ball_subset_ball (le_max_left _ _))
  have key : ∀ c : ℝ, 0 ≤ c → ∀ h, Hom h D → ∀ f : Eu d → ℝ, (∀ x, |f x| ≤ c * h x ^ 2) → |∫ x, φ x * f x| ≤ M * c * (gA d D * R ^ 2) := by
    intro c hc0 h H f hf
    have g := H.grow hd
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := indicator (Metric.ball 0 R) fun x => M * c * h x ^ 2)
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (Integrable.const_mul (g.int R) _)) (ae_of_all _ fun x => ?_)).trans ?_
    · by_cases hx : x ∈ Metric.ball (0 : Eu d) R
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul (hM x) (hf x) (abs_nonneg _) hM0
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h' => hx (hR h')]; simp
    · rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (g.le R (le_max_right _ _)) (by positivity)
  cases o with
  | none => exact ⟨_, fun h H => key 1 zero_le_one h H _ fun x => by rw [one_mul, abs_of_nonneg (by positivity)]⟩
  | some V =>
    refine ⟨_, fun h H => key (cap V) (cap_nonneg V) h H _ fun x => ?_⟩
    have h1 : 0 ≤ cap V * h x ^ 2 := mul_nonneg (cap_nonneg V) (by positivity)
    have h2 := Real.add_one_le_exp (-(cap V * h x ^ 2))
    have h3 : Real.exp (-(cap V * h x ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by linarith)]; linarith

/-- Every profile is realised by a path meeting finitely many given constraints. -/
lemma exists_path [NeZero d] (hd : 3 ≤ d) {a : ℝ} {b : ℝ≥0∞} (hb : 0 < b) {h : Eu d → ℝ} (hp : Prof h (2 * d * a) b)
    {O : Set (Stat d)} (hO : IsOpen O) (hh : prof h ∈ O) (P : ℕ → ℝ → Site d → Steps d → ℕ → Prop)
    (hP : ∀ j, ∃ q > a, Good q (P j)) (n : ℕ) :
    ∃ r ≥ (n : ℝ), ∃ (ω : Steps d) (N : ℕ), ENNReal.ofReal (N / r ^ d) ≤ b ∧ (∀ j ≤ n, P j r 0 ω N) ∧ gam0 r 0 ω N ∈ O := by
  choose Q hQ hG using hP
  choose C hC hpr using fun j => (hG j).prob
  have h1 : ∀ᶠ q in 𝓝[>] a, ∀ j ∈ Finset.range (n + 1), q < Q j :=
    (Finset.eventually_all _).2 fun j _ => eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hQ j))
  obtain ⟨q, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨τ, hτ, hτb, hlow⟩ := fixed_lower hd hb hp hO hh (ξ := q - a) (sub_pos.2 h3)
  have hpow : Tendsto (fun r : ℝ => r ^ (d - 2)) atTop atTop := tendsto_pow_atTop (by omega)
  have h4 : Tendsto (fun r : ℝ => ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-((Q j - q) * r ^ (d - 2)))) atTop
      (𝓝 (∑ j ∈ Finset.range (n + 1), C j * 0)) := by
    refine tendsto_finsetSum _ fun j hj => Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (sub_pos.2 (h2 j hj)))
  simp only [mul_zero, Finset.sum_const_zero] at h4
  obtain ⟨r, a1, a2, a3, a4, a5⟩ := (hlow.and ((eventually_ge_atTop (n : ℝ)).and
    (((Finset.eventually_all (Finset.range (n + 1))).2 fun j _ => hpr j).and ((h4.eventually_lt_const zero_lt_one).and (eventually_gt_atTop 0))))).exists
  have h5 : ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-(Q j * r ^ (d - 2))) < Real.exp (-(q * r ^ (d - 2))) := by
    have e : ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-(Q j * r ^ (d - 2))) =
        (∑ j ∈ Finset.range (n + 1), C j * Real.exp (-((Q j - q) * r ^ (d - 2)))) * Real.exp (-(q * r ^ (d - 2))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e]; exact mul_lt_of_lt_one_left (Real.exp_pos _) a4
  rw [add_sub_cancel] at a1
  have h6 : ¬ {ω | ∀ M : ℕ, τ * r ^ d ≤ M + 1 → gam0 r 0 ω M ∈ O} ⊆ ⋃ j ∈ Finset.range (n + 1), {ω | ∃ N, ¬ P j r 0 ω N} := fun hsub => by
    have := a1.trans ((Pr_mono hsub).trans ((Pr_biUnion _ _).trans (Finset.sum_le_sum fun j hj => a3 j hj 0)))
    exact absurd this (not_le.2 h5)
  obtain ⟨ω, b1, b2⟩ := not_subset.1 h6
  simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_not] at b2
  refine ⟨r, a2, ω, ⌊τ * r ^ d⌋₊, ?_, fun j hj => b2 j (Finset.mem_range.2 (by omega)) _, b1 _ (Nat.lt_floor_add_one _).le⟩
  refine (ENNReal.ofReal_le_ofReal ?_).trans hτb.le
  rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)

/-- A point near profiles with almost the given bounds is the statistics of a profile with these bounds. -/
lemma target_of_near [NeZero d] (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} {y : Stat d}
    (hy : ∀ O : Set (Stat d), IsOpen O → y ∈ O → ∀ c > a, ∀ c' : ℝ≥0∞, 0 < c' → b ≤ c' → (b < ∞ → b < c') → (O ∩ target d c c').Nonempty) :
    y ∈ target d a b := by
  obtain ⟨F, hFc, hF, hlim⟩ := family hd ha
  have hT : Good (d := d) (a + 1) fun _ _ _ _ => True :=
    ⟨fun _ _ _ => dep_const _ _, ⟨0, le_rfl, Eventually.of_forall fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩,
      0, le_rfl, Eventually.of_forall fun _ _ => by simp [Pr]⟩
  obtain ⟨P, hPr⟩ := (hFc.insert fun _ _ _ _ => True).exists_eq_range (insert_nonempty _ _)
  have hPF : ∀ j, ∃ q > a, Good q (P j) := fun j => by
    have : P j ∈ insert (fun _ _ _ _ => True) F := hPr ▸ ⟨j, rfl⟩
    rcases this with h | h
    · exact ⟨a + 1, by simp, h ▸ hT⟩
    · exact hF _ h
  let κ := ℕ × {O : Set (Stat d) // IsOpen O ∧ y ∈ O}
  have hch : ∀ i : κ, ∃ r ≥ (i.1 : ℝ), ∃ (ω : Steps d) (N : ℕ), ENNReal.ofReal (N / r ^ d) ≤ b + ENNReal.ofReal (1 / ((i.1 : ℝ) + 1)) ∧
      (∀ j ≤ i.1, P j r 0 ω N) ∧ gam0 r 0 ω N ∈ i.2.1 := by
    intro i
    choose Q hQ hG using hPF
    have h1 : ∀ᶠ q in 𝓝[>] a, ∀ j ∈ Finset.range (i.1 + 1), q < Q j :=
      (Finset.eventually_all _).2 fun j _ => eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hQ j))
    obtain ⟨q, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    have h4 : 0 < ENNReal.ofReal (1 / ((i.1 : ℝ) + 1)) := ENNReal.ofReal_pos.2 (by positivity)
    have h5 : 0 < b + ENNReal.ofReal (1 / ((i.1 : ℝ) + 1)) := h4.trans_le le_add_self
    obtain ⟨z, hz, h, hp, rfl⟩ := hy i.2.1 i.2.2.1 i.2.2.2 q h3 _ h5 le_self_add fun h => ENNReal.lt_add_right h.ne h4.ne'
    obtain ⟨r, h6, ω, N, h7, h8, h9⟩ := exists_path hd h5 hp i.2.2.1 hz (fun j => P (min j i.1))
      (fun j => ⟨Q (min j i.1), h2 _ (Finset.mem_range.2 (by omega)), hG _⟩) i.1
    exact ⟨r, h6, ω, N, h7, fun j hj => by simpa [min_eq_left hj] using h8 j hj, h9⟩
  choose r hr ω N hN hj hO using hch
  let G : Filter κ := atTop ×ˢ (comap (fun O : {O : Set (Stat d) // IsOpen O ∧ y ∈ O} => O.1) (𝓝 y).smallSets)
  have : (comap (fun O : {O : Set (Stat d) // IsOpen O ∧ y ∈ O} => O.1) (𝓝 y).smallSets).NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨s, hs, hst⟩ := (eventually_smallSets.1 ht)
    obtain ⟨O, h1, h2, h3⟩ := mem_nhds_iff.1 hs
    exact ⟨⟨O, h2, h3⟩, hst O h1⟩
  let L : Ultrafilter κ := Ultrafilter.of G
  have hLG : (L : Filter κ) ≤ G := Ultrafilter.of_le G
  have l1 : Tendsto (fun i : κ => i.1) L atTop := tendsto_fst.mono_left hLG
  have l2 : Tendsto (fun i => gam0 (r i) 0 (ω i) (N i)) L (𝓝 y) := by
    refine fun U hU => ?_
    have h1 : ∀ᶠ i : κ in G, i.2.1 ⊆ U := (tendsto_comap.comp tendsto_snd).eventually (eventually_smallSets_subset.2 hU)
    exact (h1.filter_mono hLG).mono fun i hi => hi (hO i)
  obtain ⟨h, hp, h1, h2⟩ := hlim κ L r (fun _ => 0) ω N b
    (tendsto_atTop_mono hr (tendsto_natCast_atTop_atTop.comp l1))
    (by
      intro Q hQ
      obtain ⟨j, rfl⟩ : Q ∈ range P := hPr ▸ mem_insert_of_mem _ hQ
      exact (l1.eventually_ge_atTop j).mono fun n hn => hj n j hn)
    fun c hc => by
      have h1 : Tendsto (fun i : κ => b + ENNReal.ofReal (1 / ((i.1 : ℝ) + 1))) L (𝓝 (b + ENNReal.ofReal 0)) :=
        tendsto_const_nhds.add ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat.comp l1))
      rw [ENNReal.ofReal_zero, add_zero] at h1
      exact (h1.eventually_lt_const hc).mono fun i hi => (hN i).trans hi.le
  exact ⟨h, hp, tendsto_nhds_unique l2 (gam0_tendsto h1 h2)⟩

/-- The set of the statistics of profiles is closed. -/
theorem target_closed [NeZero d] (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} : IsClosed (target d a b) := by
  refine isClosed_of_closure_subset fun y hy => target_of_near hd ha fun O h1 h2 c hc c' _ h3 _ => ?_
  obtain ⟨z, hz, h, hp, rfl⟩ := mem_closure_iff.1 hy O h1 h2
  have hd0 := d_pos (d := d)
  exact ⟨_, hz, h, hp.mono (by gcongr) h3, rfl⟩

/-- **The set of the statistics of profiles is compact.** -/
theorem target_compact [NeZero d] (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} : IsCompact (target d a b) := by
  choose C hC using prof_bdd (d := d) hd (2 * d * a)
  refine (isCompact_univ_pi fun i => isCompact_Icc (a := -C i) (b := C i)).of_isClosed_subset (target_closed hd ha) ?_
  rintro _ ⟨h, hp, rfl⟩ i -
  exact abs_le.1 (hC i h hp.hom)

/-- Profiles of bounded cost have a limit along every ultrafilter, with the bounds in the limit. -/
theorem prof_limit [NeZero d] (hd : 3 ≤ d) {ι : Type*} (L : Ultrafilter ι) {h : ι → Eu d → ℝ} {a : ι → ℝ} {m : ι → ℝ≥0∞} {A : ℝ} {b : ℝ≥0∞}
    (hp : ∀ i, Prof (h i) (2 * d * a i) (m i)) (ha : ∀ c > A, ∀ᶠ i in L, a i ≤ c) (hA : 0 ≤ A) (hm : ∀ c > b, ∀ᶠ i in L, m i ≤ c) :
    ∃ h', Prof h' (2 * d * A) b ∧ Tendsto (fun i => prof (h i)) L (𝓝 (prof h')) := by
  have hd0 := d_pos (d := d)
  choose C hC using prof_bdd (d := d) hd (2 * d * (A + 1))
  obtain ⟨y, -, hy⟩ := (isCompact_univ_pi fun i => isCompact_Icc (a := -C i) (b := C i)).ultrafilter_le_nhds (L.map fun i => prof (h i))
    (by
      rw [le_principal_iff]
      change ∀ᶠ i in L, prof (h i) ∈ _
      refine (ha (A + 1) (by linarith)).mono fun i hi j _ => ?_
      exact abs_le.1 (hC j (h i) ((hp i).hom.mono (by gcongr))))
  have hy' : Tendsto (fun i => prof (h i)) L (𝓝 y) := hy
  obtain ⟨h', h1, rfl⟩ := target_of_near hd hA (b := b) (y := y) fun O h1 h2 c hc c' _ h3 h4 => by
    have hm' : ∀ᶠ i in L, m i ≤ c' := by
      rcases eq_or_ne b ∞ with hb | hb
      · rw [hb, top_le_iff] at h3; exact Eventually.of_forall fun _ => h3 ▸ le_top
      · exact hm c' (h4 hb.lt_top)
    obtain ⟨i, a1, a2, a3⟩ := ((hy'.eventually (h1.mem_nhds h2)).and ((ha c hc).and hm')).exists
    exact ⟨_, a1, h i, (hp i).mono (by gcongr) a3, rfl⟩
  exact ⟨h', h1, hy'⟩

end PartialCubeProfiles
