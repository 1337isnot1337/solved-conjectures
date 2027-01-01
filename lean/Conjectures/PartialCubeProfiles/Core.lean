import Conjectures.PartialCubeProfiles.Force

/-! # The lower bound for the occupation measure of a tilt -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

lemma pow_split (hd : 3 ≤ d) (k : ℝ) : k ^ d = k ^ (d - 2) * k ^ 2 ∧ k ^ (d - 2) = k ^ (d - 3) * k := by
  constructor
  · rw [← pow_add]; congr 1; omega
  · rw [← pow_succ]; congr 1; omega

/-- A weighted bound with a decaying rate tends to zero. -/
lemma decay_lim (hd : 3 ≤ d) (a C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => a * Real.exp (C / k * (k : ℝ) ^ (d - 2) - c * (k : ℝ) ^ (d - 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ (d - 2)) atTop atTop := (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => C / (k : ℝ) - c) atTop (𝓝 (0 - c)) := (tendsto_const_div_atTop_nhds_zero_nat C).sub_const c
  have h3 : Tendsto (fun k : ℕ => (k : ℝ) ^ (d - 2) * (C / (k : ℝ) - c)) atTop atBot := h1.atTop_mul_neg (by linarith) h2
  have h4 := (Real.tendsto_exp_atBot.comp h3).const_mul a
  rw [mul_zero] at h4
  refine h4.congr fun k => ?_
  simp only [Function.comp]; congr 2; ring

/-- Exponential moments of the occupation tests. -/
lemma test_mean [NeZero d] (hd : 3 ≤ d) {ψ : Eu d → ℝ} (h : Smooth ψ) (hc : HasCompactSupport ψ) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, (N : ℝ) ≤ m * (k : ℝ) ^ d →
      ∫ ω, Real.exp ((k : ℝ) ^ (d - 2) * occT k 0 ω N (tst ψ) / (2 * d)) ∂(W d) ≤ C * Real.exp (C / k * (k : ℝ) ^ (d - 2)) := by
  have hd0 := d_pos (d := d)
  obtain ⟨C₁, hC1, η₀, hη0, hav⟩ := avg_exp h hc
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp h.continuous hc
  refine ⟨max (Real.exp (2 * M)) (C₁ * m), (Real.exp_pos _).le.trans (le_max_left _ _), ?_⟩
  have t1 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [t1.eventually_le_const hη0, eventually_gt_atTop 0] with k h1 hk N hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨p1, p2⟩ := pow_split (d := d) hd (k : ℝ)
  set η := (k : ℝ)⁻¹ with hη
  have hηp : 0 < η := by positivity
  let w : Site d → ℝ := fun y => Real.exp (η ^ 2 * tst ψ (η • emb y) / (2 * d) - C₁ * η ^ 3)
  let g : Site d → ℝ := fun y => Real.exp (ψ (η • emb y))
  have h2 := chain_le (d := d) (w := w) (g := g) (fun y => (Real.exp_pos _).le) (fun y => by
    have e1 : avg (fun e => g (y + vec e)) = g y * avg (fun e => Real.exp (ψ (η • emb y + (η * sgn e) • ev e.1) - ψ (η • emb y))) := by
      rw [← avg_mul_left]; congr 1; funext e
      simp only [g]; rw [← Real.exp_add, emb_add, emb_vec, smul_add, smul_smul]; congr 1; ring
    rw [e1]
    calc _ ≤ w y * (g y * Real.exp (-(η ^ 2 * tst ψ (η • emb y) / (2 * d)) + C₁ * η ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hav η hηp h1 _) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = g y := by simp only [w, g]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring) N
  have h3 : ∀ ω : Steps d, Real.exp ((k : ℝ) ^ (d - 2) * occT k 0 ω N (tst ψ) / (2 * d)) ≤
      Real.exp (M + C₁ * m / k * (k : ℝ) ^ (d - 2)) * ((∏ j ∈ Finset.range N, w (pos ω j)) * g (pos ω N)) := fun ω => by
    simp only [w, g]
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e1 : (k : ℝ) ^ (d - 2) * occT k 0 ω N (tst ψ) / (2 * d) = ∑ j ∈ Finset.range N, η ^ 2 * tst ψ (η • emb (pos ω j)) / (2 * d) := by
      simp only [occT, zero_add]
      rw [← Finset.sum_div, ← Finset.mul_sum, p1, hη]; field_simp
    have e2 : (N : ℝ) * (C₁ * η ^ 3) ≤ C₁ * m / k * (k : ℝ) ^ (d - 2) := by
      calc _ ≤ m * (k : ℝ) ^ d * (C₁ * η ^ 3) := mul_le_mul_of_nonneg_right hN (by positivity)
        _ = _ := by rw [p1, hη]; field_simp
    have e3 := (abs_le.1 (hM (η • emb (pos ω N)))).1
    rw [e1]; linarith
  have hdep : Dep (d := d) N fun ω => (∏ j ∈ Finset.range N, w (pos ω j)) * g (pos ω N) :=
    (Dep.prod (f := fun j ω => w (pos ω j)) fun _ hj => (dep_pos (Finset.mem_range.1 hj).le).comp w).comp2 ((dep_pos le_rfl).comp g) (· * ·)
  have hdl : Dep (d := d) N fun ω => Real.exp ((k : ℝ) ^ (d - 2) * occT k 0 ω N (tst ψ) / (2 * d)) :=
    (dep_occT (k : ℝ) 0 N (tst ψ)).comp fun t => Real.exp ((k : ℝ) ^ (d - 2) * t / (2 * d))
  have hg0 : g 0 ≤ Real.exp M := Real.exp_le_exp.2 (abs_le.1 (hM _)).2
  calc _ ≤ ∫ ω, Real.exp (M + C₁ * m / k * (k : ℝ) ^ (d - 2)) * ((∏ j ∈ Finset.range N, w (pos ω j)) * g (pos ω N)) ∂(W d) :=
        integral_mono hdl.integrable (hdep.integrable.const_mul _) h3
    _ ≤ Real.exp (M + C₁ * m / k * (k : ℝ) ^ (d - 2)) * Real.exp M := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (h2.trans hg0) (Real.exp_pos _).le
    _ = Real.exp (2 * M) * Real.exp (C₁ * m / k * (k : ℝ) ^ (d - 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _

namespace TD

variable (T : TD d)

/-- The density of the tilted law, up to its value at the start. -/
noncomputable def Z (k : ℕ) (ω : Steps d) : ℝ := (∏ j ∈ Finset.range (T.N k), T.F k (pos ω j) / T.A k (pos ω j)) * T.F k (pos ω (T.N k))

lemma A_nonneg (k : ℕ) (x : Site d) : 0 ≤ T.A k x := avg_nonneg fun _ => T.F_nonneg _ _

lemma Z_nonneg (k : ℕ) (ω : Steps d) : 0 ≤ T.Z k ω :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (T.F_nonneg _ _) (T.A_nonneg _ _)) (T.F_nonneg _ _)

lemma Z_dep (k : ℕ) : Dep (T.N k) (T.Z k) :=
  (Dep.prod (f := fun j ω => T.F k (pos ω j) / T.A k (pos ω j)) fun _ hj =>
    (dep_pos (Finset.mem_range.1 hj).le).comp fun y => T.F k y / T.A k y).comp2 ((dep_pos le_rfl).comp (T.F k)) (· * ·)

lemma Z_box {k : ℕ} {ω : Steps d} (h : T.Z k ω ≠ 0) : ∀ i < T.N k, (k : ℝ)⁻¹ • emb (pos ω i) ∈ bxD d T.L := fun i hi => by
  by_contra hcon
  refine h ?_
  rw [Z, Finset.prod_eq_zero (Finset.mem_range.2 hi), zero_mul]
  rw [F, ite_eq_right hcon, zero_div]

/-- The mean and the size of the density. -/
lemma Z_bound [NeZero d] (hd : 3 ≤ d) : ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
    ∫ ω, T.Z k ω ∂(W d) = T.f 0 ∧ ∀ ω, T.Z k ω ≤ B * Real.exp ((k : ℝ) ^ (d - 2) * occT k 0 ω (T.N k) T.κc / (2 * d) + C / k * (k : ℝ) ^ (d - 2)) := by
  have hd0 := d_pos (d := d)
  obtain ⟨C, hC, hw⟩ := T.weight
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp T.smooth.continuous T.cpt
  have hm := T.m_pos
  have hε := T.hε
  have hfB : ∀ x ∈ bxD d T.L, T.f x ≤ M + T.ε := fun x hx => by
    have h1 := (abs_le.1 (hM x)).2
    have h2 : psi T.a x ≤ 1 := Finset.prod_le_one₀ (fun i _ => (T.cos_pos hx i).le) fun i _ => Real.cos_le_one _
    have := mul_le_mul_of_nonneg_left h2 T.hε.le
    rw [f]; linarith
  refine ⟨M + T.ε, C * T.m, by positivity, by positivity, ?_⟩
  filter_upwards [hw, eventually_gt_atTop 0] with k h1 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨p1, p2⟩ := pow_split (d := d) hd (k : ℝ)
  have h2 : ∀ x, T.F k x / T.A k x ≤ Real.exp (T.κc ((k : ℝ)⁻¹ • emb x) / (2 * d * k ^ 2) + C / k ^ 3) := fun x => by
    by_cases hx : (k : ℝ)⁻¹ • emb x ∈ bxD d T.L
    · rw [κc, T.chi_box hx, mul_one]
      refine div_le_of_le_mul₀ (T.A_nonneg _ _) (Real.exp_pos _).le ?_
      rw [mul_comm]; exact h1 x
    · rw [F, ite_eq_right hx, zero_div]; exact (Real.exp_pos _).le
  constructor
  · have h3 := chain_eq (d := d) (w := fun x => T.F k x / T.A k x) (g := T.F k) (fun y => by
      rcases eq_or_ne (T.A k y) 0 with h0 | h0
      · have := h1 y
        rw [h0, zero_mul] at this
        rw [le_antisymm this (T.F_nonneg _ _)]; simp
      · exact div_mul_cancel₀ _ h0) (T.N k)
    have h4 : (k : ℝ)⁻¹ • emb (0 : Site d) = 0 := by ext i; simp [emb]
    simp only [Z]; rw [h3, F, ite_eq_left, h4]
    rw [h4]; intro i; simpa using T.Lpos
  · intro ω
    have h3 : T.F k (pos ω (T.N k)) ≤ M + T.ε := by
      rw [F]; split_ifs with h
      · exact hfB _ h
      · positivity
    have h4 : ∏ j ∈ Finset.range (T.N k), T.F k (pos ω j) / T.A k (pos ω j) ≤
        Real.exp ((k : ℝ) ^ (d - 2) * occT k 0 ω (T.N k) T.κc / (2 * d) + C * T.m / k * (k : ℝ) ^ (d - 2)) := by
      refine (Finset.prod_le_prod₀ (fun _ _ => div_nonneg (T.F_nonneg _ _) (T.A_nonneg _ _)) fun j _ => h2 _).trans ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine add_le_add (le_of_eq ?_) ?_
      · simp only [occT, zero_add]; rw [← Finset.sum_div, p1]; field_simp
      · calc _ ≤ T.m * (k : ℝ) ^ d * (C / k ^ 3) := mul_le_mul_of_nonneg_right (T.N_le k) (by positivity)
          _ = _ := by rw [p1]; field_simp
    rw [Z, mul_comm]
    exact mul_le_mul h3 h4 (Finset.prod_nonneg fun _ _ => div_nonneg (T.F_nonneg _ _) (T.A_nonneg _ _)) (by positivity)

/-- **The lower bound for the occupation of a tilt**, at integer scales. -/
theorem core [NeZero d] (hd : 3 ≤ d) (Φ : Finset (Eu d → ℝ)) (hΦ : ∀ φ ∈ Φ, Continuous φ ∧ HasCompactSupport φ)
    {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) : ∀ᶠ k : ℕ in atTop,
      Real.exp (-((T.E / (2 * d) + ξ) * (k : ℝ) ^ (d - 2))) ≤
        Pr {ω | ∀ φ ∈ Φ, |occT k 0 ω (T.N k) φ - ∫ x, φ x * T.u x ^ 2| ≤ ε} := by
  classical
  have hd0 := d_pos (d := d)
  obtain ⟨B, C, hB, hC, hZ⟩ := T.Z_bound hd
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp T.κc_cont T.κc_supp
  have hm := T.m_pos
  have hf0 : 0 < T.f 0 := T.f_pos fun i => by simpa using T.Lpos
  set ε' := min ε ξ with hε'
  have hε0 : 0 < ε' := lt_min hε hξ
  set q := M * T.m / (2 * d) + C with hq
  have hq0 : 0 ≤ q := by positivity
  obtain ⟨n, P, ψ, hP, hψ, hfor⟩ := T.force hd hq0 (insert T.κc Φ) (by
    intro φ hφ
    rcases Finset.mem_insert.1 hφ with h | h
    · rw [h]; exact ⟨T.κc_cont, T.κc_supp⟩
    · exact hΦ φ h) hε0
  set δ := 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  choose Q hQ hG using hP
  choose K hK hKp using fun j => (hG j).prob
  choose K' hK' hKt using fun j => test_mean hd (hψ j).1 (hψ j).2 T.m
  -- the contributions of the bad events
  have l1 : ∀ j, Tendsto (fun k : ℕ => B * K j * Real.exp (0 / k * (k : ℝ) ^ (d - 2) - (Q j - q) * (k : ℝ) ^ (d - 2))) atTop (𝓝 0) :=
    fun j => decay_lim hd _ _ (sub_pos.2 (hQ j))
  have l2 : ∀ j, Tendsto (fun k : ℕ => B * K' j * Real.exp ((C + K' j) / k * (k : ℝ) ^ (d - 2) - δ / (2 * d) * (k : ℝ) ^ (d - 2))) atTop (𝓝 0) :=
    fun j => decay_lim hd _ _ (by positivity)
  have l3 := (tendsto_finsetSum (Finset.range (n + 1)) fun j _ => (l1 j).add (l2 j)).eventually_lt_const
    (show ∑ _j ∈ Finset.range (n + 1), ((0 : ℝ) + 0) < T.f 0 / 2 by simpa using hf0)
  have l4 : Tendsto (fun k : ℕ => 2 * B / T.f 0 * Real.exp (C / k * (k : ℝ) ^ (d - 2) - ξ / 2 * (k : ℝ) ^ (d - 2))) atTop (𝓝 0) :=
    decay_lim hd _ _ (by positivity)
  filter_upwards [hZ, l3, l4.eventually_le_const zero_lt_one, eventually_ge_atTop n, eventually_gt_atTop 0,
    (Finset.eventually_all (Finset.range (n + 1))).2 fun j _ => tendsto_natCast_atTop_atTop.eventually (hKp j),
    (Finset.eventually_all (Finset.range (n + 1))).2 fun j _ => hKt j] with k ⟨a1, a2⟩ a3 a4 a5 a6 a7 a8
  have hk0 : (0 : ℝ) < k := by exact_mod_cast a6
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast a6
  set s := (k : ℝ) ^ (d - 2) with hs
  have hs0 : 0 < s := by positivity
  have hCk : C / k * s ≤ C * s := mul_le_mul_of_nonneg_right (div_le_self hC hk1) hs0.le
  set N := T.N k
  let G' : Set (Steps d) := {ω | ∀ φ ∈ insert T.κc Φ, |occT k 0 ω N φ - ∫ x, φ x * T.u x ^ 2| ≤ ε'}
  let P1 : ℕ → Set (Steps d) := fun j => {ω | ¬ P j k 0 ω N}
  let P2 : ℕ → Set (Steps d) := fun j => {ω | ¬ occT k 0 ω N (tst (ψ j)) ≤ occT k 0 ω N T.κc + δ}
  have dG : Dep N (· ∈ G') := fun ω ω' H => by
    have : ∀ φ, occT k 0 ω N φ = occT k 0 ω' N φ := fun φ => dep_occT (k : ℝ) 0 N φ ω ω' H
    simp only [G', mem_ofPred_eq, this]
  have d1 : ∀ j, Dep N (· ∈ P1 j) := fun j => ((hG j).dep k 0 N).comp Not
  have d2 : ∀ j, Dep N (· ∈ P2 j) := fun j => (dep_occT (k : ℝ) 0 N (tst (ψ j))).comp2 (dep_occT (k : ℝ) 0 N T.κc) fun u v => ¬ u ≤ v + δ
  have iZ : ∀ {A : Set (Steps d)}, Dep N (· ∈ A) → Integrable (indicator A (T.Z k)) (W d) := fun hA =>
    (T.Z_dep k).integrable.indicator hA.measurableSet
  have h1 : ∀ ω, T.Z k ω ≤ indicator G' (T.Z k) ω + ∑ j ∈ Finset.range (n + 1), (indicator (P1 j) (T.Z k) ω + indicator (P2 j) (T.Z k) ω) := fun ω => by
    have hz := T.Z_nonneg k ω
    have hn1 : ∀ A : Set (Steps d), 0 ≤ indicator A (T.Z k) ω := fun A => indicator_nonneg (fun ω _ => T.Z_nonneg k ω) ω
    have hsum : 0 ≤ ∑ j ∈ Finset.range (n + 1), (indicator (P1 j) (T.Z k) ω + indicator (P2 j) (T.Z k) ω) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hn1 _) (hn1 _)
    by_cases h0 : T.Z k ω = 0
    · rw [h0]; exact add_nonneg (hn1 _) hsum
    by_cases hj : ∃ j ∈ Finset.range (n + 1), ω ∈ P1 j ∨ ω ∈ P2 j
    · obtain ⟨j, hj, h⟩ := hj
      have h2 : T.Z k ω ≤ indicator (P1 j) (T.Z k) ω + indicator (P2 j) (T.Z k) ω := by
        rcases h with h | h
        · rw [indicator_of_mem h]; linarith [hn1 (P2 j)]
        · rw [indicator_of_mem h]; linarith [hn1 (P1 j)]
      have h3 := Finset.single_le_sum (f := fun j => indicator (P1 j) (T.Z k) ω + indicator (P2 j) (T.Z k) ω)
        (fun j _ => add_nonneg (hn1 _) (hn1 _)) hj
      linarith [hn1 G']
    · push Not at hj
      have h2 : ω ∈ G' := hfor k a5 ω (T.Z_box h0) (fun j hj' => by simpa [P1] using (hj j (Finset.mem_range.2 (by omega))).1)
        fun j hj' => by simpa only [P2, mem_ofPred_eq, not_not] using (hj j (Finset.mem_range.2 (by omega))).2
      rw [indicator_of_mem h2]; linarith
  have b1 : ∀ j ∈ Finset.range (n + 1), ∫ ω, indicator (P1 j) (T.Z k) ω ∂(W d) ≤ B * K j * Real.exp (0 / k * s - (Q j - q) * s) := fun j hj => by
    have c1 : ∀ ω, indicator (P1 j) (T.Z k) ω ≤ indicator (P1 j) (fun _ => B * Real.exp (q * s)) ω := fun ω => by
      refine indicator_le_indicator ((a2 ω).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB.le
      have c2 : occT k 0 ω N T.κc ≤ M * T.m := by
        rw [occT, div_le_iff₀ (by positivity)]
        calc _ ≤ ∑ _i ∈ Finset.range N, M := Finset.sum_le_sum fun i _ => (abs_le.1 (hM _)).2
          _ = N * M := by simp
          _ ≤ T.m * (k : ℝ) ^ d * M := mul_le_mul_of_nonneg_right (T.N_le k) hM0
          _ = _ := by ring
      have c3 : s * occT k 0 ω N T.κc / (2 * d) ≤ M * T.m / (2 * d) * s := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right c2 hs0.le
      rw [hq, add_mul]; linarith
    refine (integral_mono (iZ (d1 j)) ((integrable_const _).indicator (d1 j).measurableSet) c1).trans ?_
    rw [integral_indicator_const _ (d1 j).measurableSet, smul_eq_mul]
    have c5 : P1 j ⊆ {ω | ∃ N, ¬ P j k 0 ω N} := fun ω hω => ⟨N, hω⟩
    have c4 : (W d).real (P1 j) ≤ K j * Real.exp (-(Q j * s)) := (Pr_mono c5).trans (a7 j hj 0)
    calc _ ≤ K j * Real.exp (-(Q j * s)) * (B * Real.exp (q * s)) := mul_le_mul_of_nonneg_right c4 (by positivity)
      _ = B * K j * (Real.exp (-(Q j * s)) * Real.exp (q * s)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have b2 : ∀ j ∈ Finset.range (n + 1), ∫ ω, indicator (P2 j) (T.Z k) ω ∂(W d) ≤
      B * K' j * Real.exp ((C + K' j) / k * s - δ / (2 * d) * s) := fun j hj => by
    have c1 : ∀ ω, indicator (P2 j) (T.Z k) ω ≤ B * Real.exp (C / k * s - δ / (2 * d) * s) * Real.exp (s * occT k 0 ω N (tst (ψ j)) / (2 * d)) := fun ω => by
      by_cases hω : ω ∈ P2 j
      · rw [indicator_of_mem hω]
        refine (a2 ω).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB.le
        have c2 : occT k 0 ω N T.κc + δ ≤ occT k 0 ω N (tst (ψ j)) := (not_le.1 hω).le
        have c3 : s * (occT k 0 ω N T.κc + δ) / (2 * d) ≤ s * occT k 0 ω N (tst (ψ j)) / (2 * d) := by gcongr
        have c4 : s * (occT k 0 ω N T.κc + δ) / (2 * d) = s * occT k 0 ω N T.κc / (2 * d) + δ / (2 * d) * s := by ring
        linarith
      · rw [indicator_of_notMem hω]; positivity
    have hdl : Dep (d := d) N fun ω => Real.exp (s * occT k 0 ω N (tst (ψ j)) / (2 * d)) :=
      (dep_occT (k : ℝ) 0 N (tst (ψ j))).comp fun t => Real.exp (s * t / (2 * d))
    refine (integral_mono (iZ (d2 j)) (hdl.integrable.const_mul _) c1).trans ?_
    rw [integral_const_mul]
    calc _ ≤ B * Real.exp (C / k * s - δ / (2 * d) * s) * (K' j * Real.exp (K' j / k * s)) :=
          mul_le_mul_of_nonneg_left (a8 j hj N (T.N_le k)) (by positivity)
      _ = B * K' j * (Real.exp (C / k * s - δ / (2 * d) * s) * Real.exp (K' j / k * s)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have b3 : ∫ ω, indicator G' (T.Z k) ω ∂(W d) ≤ B * Real.exp (s * (T.E + ε') / (2 * d) + C / k * s) * Pr G' := by
    have c1 : ∀ ω, indicator G' (T.Z k) ω ≤ indicator G' (fun _ => B * Real.exp (s * (T.E + ε') / (2 * d) + C / k * s)) ω := fun ω => by
      by_cases hω : ω ∈ G'
      · rw [indicator_of_mem hω, indicator_of_mem hω]
        refine (a2 ω).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB.le)
        have c2 : occT k 0 ω N T.κc ≤ T.E + ε' := by
          have := (abs_le.1 (hω _ (Finset.mem_insert_self _ _))).2
          have e : ∫ x, T.κc x * T.u x ^ 2 = T.E := integral_congr_ae (ae_of_all _ fun x => by
            by_cases hx : x ∈ bxD d T.L
            · simp only [κc, T.chi_box hx, mul_one]
            · simp only [u, indicator_of_notMem hx]; ring)
          rw [e] at this; linarith
        gcongr
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    refine (integral_mono (iZ dG) ((integrable_const _).indicator dG.measurableSet) c1).trans ?_
    rw [integral_indicator_const _ dG.measurableSet, smul_eq_mul, mul_comm]; rfl
  have h5 : T.f 0 ≤ B * Real.exp (s * (T.E + ε') / (2 * d) + C / k * s) * Pr G' + T.f 0 / 2 := by
    rw [← a1] at a3 ⊢
    have hint : ∀ j ∈ Finset.range (n + 1), Integrable (fun ω => indicator (P1 j) (T.Z k) ω + indicator (P2 j) (T.Z k) ω) (W d) :=
      fun j _ => (iZ (d1 j)).add (iZ (d2 j))
    calc _ ≤ ∫ ω, (indicator G' (T.Z k) ω + ∑ j ∈ Finset.range (n + 1), (indicator (P1 j) (T.Z k) ω + indicator (P2 j) (T.Z k) ω)) ∂(W d) :=
          integral_mono (T.Z_dep k).integrable ((iZ dG).add (integrable_finsetSum _ hint)) h1
      _ = (∫ ω, indicator G' (T.Z k) ω ∂(W d)) + ∑ j ∈ Finset.range (n + 1),
          ((∫ ω, indicator (P1 j) (T.Z k) ω ∂(W d)) + ∫ ω, indicator (P2 j) (T.Z k) ω ∂(W d)) := by
          rw [integral_add (iZ dG) (integrable_finsetSum _ hint), integral_finsetSum _ hint]
          congr 1; exact Finset.sum_congr rfl fun j _ => integral_add (iZ (d1 j)) (iZ (d2 j))
      _ ≤ _ := add_le_add b3 ((Finset.sum_le_sum fun j hj => add_le_add (b1 j hj) (b2 j hj)).trans a3.le)
  have h6 : Pr G' ≤ Pr {ω | ∀ φ ∈ Φ, |occT k 0 ω N φ - ∫ x, φ x * T.u x ^ 2| ≤ ε} :=
    Pr_mono fun ω hω φ hφ => (hω φ (Finset.mem_insert_of_mem hφ)).trans (min_le_left _ _)
  refine le_trans ?_ h6
  have hX : 0 < B * Real.exp (s * (T.E + ε') / (2 * d) + C / k * s) := by positivity
  have h7 : T.f 0 / 2 ≤ B * Real.exp (s * (T.E + ε') / (2 * d) + C / k * s) * Pr G' := by linarith
  rw [← div_le_iff₀' hX] at h7
  refine le_trans ?_ h7
  rw [le_div_iff₀ hX]
  have e1 : Real.exp (-((T.E / (2 * d) + ξ) * s)) * (B * Real.exp (s * (T.E + ε') / (2 * d) + C / k * s)) ≤
      B * Real.exp (C / k * s - ξ / 2 * s) := by
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB.le
    have g1 : ε' ≤ ξ := min_le_right _ _
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have g2 : s * ε' / (2 * d) ≤ ξ / 2 * s := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left g1 hs0.le
      have : 0 ≤ ξ * s := by positivity
      nlinarith
    have g3 : s * (T.E + ε') / (2 * d) = T.E / (2 * d) * s + s * ε' / (2 * d) := by ring
    rw [g3]; linarith
  refine e1.trans ?_
  have e2 : B * Real.exp (C / k * s - ξ / 2 * s) = T.f 0 / 2 * (2 * B / T.f 0 * Real.exp (C / k * s - ξ / 2 * s)) := by field_simp
  rw [e2]; exact mul_le_of_le_one_right (by positivity) a4

end TD

end PartialCubeProfiles
