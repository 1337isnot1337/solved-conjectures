module

public import Conjectures.PereiraPloskerTrumping.Catalyst

/-! # The exact criterion for countable catalysts: both directions -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ}

/-! ### Sufficiency -/

lemma sigma_const {m : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hs : Summable fun n => (m n : ℝ) * g n) :
    HasSum (fun i : Σ n, Fin (m n) => g i.1) (∑' n, (m n : ℝ) * g n) := by
  have h : Summable fun i : Σ n, Fin (m n) => g i.1 := by
    rw [summable_sigma_of_nonneg fun i => hg _]
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    simpa using hs
  convert h.hasSum using 1
  rw [h.tsum_sigma' fun n => (hasSum_fintype _).summable]
  simp

lemma hinge_eq {w s p : ℝ} (hw : 0 < w) (hs : 0 < s) (hp : 0 < p) :
    max (w * s - p) 0 = s * (w * max (1 - Real.exp (-Real.log w - (Real.log s - Real.log p))) 0) := by
  have e : Real.exp (-Real.log w - (Real.log s - Real.log p)) = p / (w * s) := by
    rw [show -Real.log w - (Real.log s - Real.log p) = Real.log p - (Real.log w + Real.log s) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_log hw, Real.exp_log hs, Real.exp_log hp]
  rw [e, ← mul_assoc, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  congr 1
  field_simp

lemma phi_scale_sub (hx : IsProb x) (hy : IsProb y) {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    ∑' i, max (y i * s - p) 0 - ∑' i, max (x i * s - p) 0 =
      s * hh (mass x y) (expo x y) (Real.log s - Real.log p) := by
  have h := diff_hasSum hx hy (fun z => max (z * s - p) 0) (by simp [hp.le])
    (summable_phi (fun i => mul_nonneg (hx.1 i) hs.le) (hx.2.summable.mul_right s) hp.le)
    (summable_phi (fun i => mul_nonneg (hy.1 i) hs.le) (hy.2.summable.mul_right s) hp.le)
  rw [← h.tsum_eq, hh, ← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [hinge_eq w.2.1 hs hp, mass, expo]; ring

lemma phi_tensor {γ : Type*} {c : γ → ℝ} (hx : IsProb x) (hc : IsProb c) {p : ℝ} (hp : 0 < p) :
    (Summable fun j => ∑' i, max (x i * c j - p) 0) ∧
      phi (tensor x c) p = ∑' j, ∑' i, max (x i * c j - p) 0 := by
  have h := summable_phi (hx.tensor hc).1 (hx.tensor hc).2.summable hp.le
  have h2 := ((Equiv.prodComm γ ι).summable_iff (f := fun q => max (tensor x c q - p) 0)).2 h
  constructor
  · exact h2.prod
  · unfold phi
    rw [← (Equiv.prodComm γ ι).tsum_eq (fun q => max (tensor x c q - p) 0)]
    exact h2.tsum_prod

/-- Existence of a catalyst from an integrable cumulative sum with positive integral. -/
theorem exists_catalyst_of_integrable (hx : IsProb x) (hy : IsProb y) (hne : ¬ SamePositive x y)
    (hI1 : Integrable (cum (mass x y) (expo x y))) (hI2 : 0 < ∫ t, cum (mass x y) (expo x y) t)
    (hZ : ∀ s > 1, powerSum x s < powerSum y s) :
    ∃ c : ℕ → ℝ, IsProb c ∧ (∀ n, 0 < c n) ∧ Majorized (tensor x c) (tensor y c) := by
  have := countable_diff hx hy
  obtain ⟨w₀, η, hη, hl⟩ := exists_dominant hx hy hne
  have ha := mass_summable hx hy
  have hg : ∀ u > 0, 0 < ∑' w, mass x y w * Real.exp (-u * expo x y w) := fun u hu => by
    rw [mass_transform hx hy hu]; exact sub_pos.2 (hZ _ (by linarith))
  obtain ⟨δ, -, m, -, hmpos, hDs, hD⟩ := exists_multiplier ha w₀
    (dominant_pos ha w₀ (mass_ne_zero _) hη hl hg) hη hl hg hI1 hI2
  have hcombo := combo_nonneg ha (fun n => by positivity) hDs δ hD
  set M := ∑' n, (m n : ℝ) * Real.exp (-(n * δ)) with hM
  have hM0 : 0 < M := hDs.tsum_pos (fun n => by positivity) 0
    (mul_pos (by exact_mod_cast hmpos 0) (Real.exp_pos _))
  set g : ℕ → ℝ := fun n => Real.exp (-(n * δ)) / M with hgdef
  have hg0 : ∀ n, 0 < g n := fun n => by positivity
  have hgs : Summable fun n => (m n : ℝ) * g n := by
    simpa only [hgdef, mul_div_assoc] using hDs.div_const M
  have hgsum : ∑' n, (m n : ℝ) * g n = 1 := by
    simp only [hgdef, ← mul_div_assoc]
    rw [tsum_div_const, div_self hM0.ne']
  set cI : (Σ n, Fin (m n)) → ℝ := fun i => g i.1 with hcI
  have hcP : IsProb cI := ⟨fun i => (hg0 _).le, by
    have := sigma_const (m := m) (fun n => (hg0 n).le) hgs; rwa [hgsum] at this⟩
  -- the inequality of hinge sums
  have hphi : ∀ p > 0, phi (tensor x cI) p ≤ phi (tensor y cI) p := by
    intro p hp
    obtain ⟨hs1, h1⟩ := phi_tensor hx hcP hp
    obtain ⟨hs2, h2⟩ := phi_tensor hy hcP hp
    rw [h1, h2, ← sub_nonneg, ← hs2.tsum_sub hs1]
    have e : ∀ j, ∑' i, max (y i * cI j - p) 0 - ∑' i, max (x i * cI j - p) 0 =
        g j.1 * hh (mass x y) (expo x y) (Real.log (g j.1) - Real.log p) := fun j =>
      phi_scale_sub hx hy (hg0 _) hp
    have hs := hs2.sub hs1
    simp only [e] at hs ⊢
    rw [hs.tsum_sigma' fun n => (hasSum_fintype _).summable]
    have h3 := div_nonneg (hcombo (-Real.log M - Real.log p)) hM0.le
    rw [← tsum_div_const] at h3
    refine h3.trans_eq (tsum_congr fun n => ?_)
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : Real.log (g n) = -(n * δ) - Real.log M := by
      rw [hgdef]; dsimp only
      rw [Real.log_div (Real.exp_pos _).ne' hM0.ne', Real.log_exp]
    rw [this, show -Real.log M - Real.log p - n * δ = -(n * δ) - Real.log M - Real.log p by ring,
      hgdef]
    ring
  -- relabel by the natural numbers
  have hinf : Infinite (Σ n, Fin (m n)) :=
    Infinite.of_injective (fun n => (⟨n, ⟨0, hmpos n⟩⟩ : Σ n, Fin (m n))) fun a b h =>
      congrArg Sigma.fst h
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Σ n, Fin (m n))
  have hcP' : IsProb (cI ∘ e) := ⟨fun n => hcP.1 _, e.hasSum_iff.2 hcP.2⟩
  refine ⟨cI ∘ e, hcP', fun n => hg0 _, ?_⟩
  rw [majorized_iff_phi (hx.tensor hcP').1 (hy.tensor hcP').1 (hx.tensor hcP').2.summable
    (hy.tensor hcP').2.summable (by rw [(hx.tensor hcP').2.tsum_eq, (hy.tensor hcP').2.tsum_eq])]
  intro p hp
  have hx' : phi (tensor x (cI ∘ e)) p = phi (tensor x cI) p :=
    ((Equiv.refl ι).prodCongr e).tsum_eq fun q => max (tensor x cI q - p) 0
  have hy' : phi (tensor y (cI ∘ e)) p = phi (tensor y cI) p :=
    ((Equiv.refl κ).prodCongr e).tsum_eq fun q => max (tensor y cI q - p) 0
  rw [hx', hy']
  exact hphi p hp

theorem exists_catalyst (hx : IsProb x) (hy : IsProb y) (hHx : FiniteEntropy x)
    (hHy : FiniteEntropy y) (hne : ¬ SamePositive x y) (hH : entropy y < entropy x)
    (hZ : ∀ s > 1, powerSum x s < powerSum y s) :
    ∃ c : ℕ → ℝ, IsProb c ∧ (∀ n, 0 < c n) ∧ Majorized (tensor x c) (tensor y c) := by
  have := countable_diff hx hy
  obtain ⟨hm1, hm2⟩ := mass_moment hx hy hHx hHy
  obtain ⟨hI1, hI2⟩ := cum_moment (mass_summable hx hy) (expo_nonneg hx hy) (mass_sum hx hy) hm1
  rw [hm2] at hI2
  exact exists_catalyst_of_integrable hx hy hne hI1 (by rw [hI2]; linarith) hZ

/-! ### Necessity -/

lemma layer {v s : ℝ} (hv : 0 ≤ v) (hs : 1 < s) :
    ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (s - 2)) * ENNReal.ofReal (v - p) =
      ENNReal.ofReal (v ^ s / (s * (s - 1))) := by
  have h1 : ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (s - 2)) * ENNReal.ofReal (v - p) =
      ∫⁻ p in Ioc (0 : ℝ) v, ENNReal.ofReal (p ^ (s - 2) * (v - p)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hv, lintegral_union measurableSet_Ioi
      (disjoint_left.2 fun p h h' => absurd h.2 (not_le.2 h')),
      setLIntegral_congr_fun (s := Ioi v) (g := fun _ => 0) measurableSet_Ioi (fun p hp => by
        dsimp only
        rw [ENNReal.ofReal_of_nonpos (p := v - p) (by linarith [mem_Ioi.1 hp]), mul_zero]),
      lintegral_zero, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioc fun p hp => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hp.1.le _)]
  have hi1 : IntervalIntegrable (fun p : ℝ => p ^ (s - 2) * v) volume 0 v :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const v
  have hi2 : IntervalIntegrable (fun p : ℝ => p ^ (s - 1)) volume 0 v :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcongr : EqOn (fun p : ℝ => p ^ (s - 2) * (v - p)) (fun p => p ^ (s - 2) * v - p ^ (s - 1))
      (Ioc 0 v) := fun p hp => by
    dsimp only
    rw [show s - 1 = (s - 2) + 1 by ring, Real.rpow_add hp.1, Real.rpow_one]; ring
  have hint : IntegrableOn (fun p : ℝ => p ^ (s - 2) * (v - p)) (Ioc 0 v) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv).1 (hi1.sub hi2)).congr_fun
      hcongr.symm measurableSet_Ioc
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun p hp =>
      mul_nonneg (Real.rpow_nonneg hp.1.le _) (by linarith [hp.2])))]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hv,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  have h2 : v ^ (s - 2 + 1) * v = v ^ s := by
    rcases hv.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith : s ≠ 0), mul_zero]
    · nth_rw 2 [← Real.rpow_one v]
      rw [← Real.rpow_add h]; congr 1; ring
  have hs1 : s - 1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  rw [sub_zero, sub_zero, div_mul_eq_mul_div, h2, show s - 2 + 1 = s - 1 by ring,
    show s - 1 + 1 = s by ring]
  field_simp
  ring

lemma powerSum_layer {γ : Type*} [Countable γ] {z : γ → ℝ} (hz : IsProb z) {s : ℝ} (hs : 1 < s) :
    ENNReal.ofReal (powerSum z s / (s * (s - 1))) =
      ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (s - 2)) * ENNReal.ofReal (phi z p) := by
  have h1 : ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (s - 2)) * ENNReal.ofReal (phi z p) =
      ∫⁻ p in Ioi (0 : ℝ), ∑' i, ENNReal.ofReal (p ^ (s - 2)) * ENNReal.ofReal (z i - p) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
    rw [ENNReal.tsum_mul_left, phi, ENNReal.ofReal_tsum_of_nonneg (fun i => le_max_right _ _)
      (summable_phi hz.1 hz.2.summable (le_of_lt hp))]
    congr 1
    refine tsum_congr fun i => ?_
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [h1, lintegral_tsum fun i => by fun_prop]
  have hpos : 0 < s * (s - 1) := mul_pos (by linarith) (by linarith)
  simp only [layer (hz.1 _) hs]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => div_nonneg (Real.rpow_nonneg (hz.1 i) _) hpos.le)
    ((hz.summable_rpow hs.le).div_const _), tsum_div_const, powerSum]

/-- The integrated gap between two families ordered by majorization. -/
noncomputable def gap {γ γ' : Type*} (z : γ → ℝ) (z' : γ' → ℝ) (p : ℝ) : ENNReal :=
  ENNReal.ofReal (phi z' p - phi z p)

lemma phi_antitone {γ : Type*} {z : γ → ℝ} (hz : IsProb z) : AntitoneOn (phi z) (Ioi 0) :=
  fun p hp q hq hpq => Summable.tsum_le_tsum (fun i => max_le_max (by linarith) le_rfl)
    (summable_phi hz.1 hz.2.summable (le_of_lt hq)) (summable_phi hz.1 hz.2.summable (le_of_lt hp))

lemma aemeasurable_phi {γ : Type*} {z : γ → ℝ} (hz : IsProb z) :
    AEMeasurable (phi z) (volume.restrict (Ioi 0)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (phi_antitone hz)

lemma gap_layer {γ γ' : Type*} [Countable γ] [Countable γ'] {z : γ → ℝ} {z' : γ' → ℝ}
    (hz : IsProb z) (hz' : IsProb z') (h : ∀ p > 0, phi z p ≤ phi z' p) {s : ℝ} (hs : 1 < s) :
    ENNReal.ofReal ((powerSum z' s - powerSum z s) / (s * (s - 1))) =
      ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (s - 2)) * gap z z' p := by
  have hpos : 0 < s * (s - 1) := mul_pos (by linarith) (by linarith)
  have h0 : ∀ p, 0 ≤ phi z p := fun p => tsum_nonneg fun i => le_max_right _ _
  have key : ENNReal.ofReal (powerSum z s / (s * (s - 1))) +
      ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (s - 2)) * gap z z' p =
      ENNReal.ofReal (powerSum z' s / (s * (s - 1))) := by
    rw [powerSum_layer hz hs, powerSum_layer hz' hs, ← lintegral_add_left' (by
      have := aemeasurable_phi hz
      fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
    dsimp only [gap]
    rw [← mul_add, ← ENNReal.ofReal_add (h0 p) (sub_nonneg.2 (h p hp))]
    congr 2; ring
  rw [sub_div, ENNReal.ofReal_sub _ (div_nonneg (hz.powerSum_pos hs.le).le hpos.le), ← key,
    ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- A catalyst forces a positive slope at one and strict inequalities of power sums. -/
theorem catalyst_necessity_of_slope [Countable ι] [Countable κ] {γ : Type*} [Countable γ]
    {c : γ → ℝ} (hx : IsProb x) (hy : IsProb y) {d : ℝ}
    (hd : Tendsto (fun u : ℝ => (powerSum y (1 + u) - powerSum x (1 + u)) / u) (𝓝[>] 0) (𝓝 d))
    (hne : ¬ SamePositive x y) (hc : IsProb c)
    (hmaj : Majorized (tensor x c) (tensor y c)) :
    0 < d ∧ ∀ s > 1, powerSum x s < powerSum y s := by
  have hX := hx.tensor hc
  have hY := hy.tensor hc
  have hphi := (majorized_iff_phi hX.1 hY.1 hX.2.summable hY.2.summable
    (by rw [hX.2.tsum_eq, hY.2.tsum_eq])).1 hmaj
  have hgm : AEMeasurable (gap (tensor x c) (tensor y c)) (volume.restrict (Ioi 0)) := by
    have h1 := aemeasurable_phi hX
    have h2 := aemeasurable_phi hY
    unfold gap; fun_prop
  -- strict inequality for the products
  have hstrict : ∀ s > 1, 0 < powerSum (tensor y c) s - powerSum (tensor x c) s := by
    intro s₀ hs₀
    by_contra hcon
    have hz : ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p ^ (s₀ - 2)) *
        gap (tensor x c) (tensor y c) p = 0 := by
      rw [← gap_layer hX hY hphi hs₀]
      exact ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon)
        (mul_pos (by linarith) (by linarith : (0 : ℝ) < s₀ - 1)).le)
    rw [lintegral_eq_zero_iff' (by fun_prop)] at hz
    have hz2 : gap (tensor x c) (tensor y c) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with p hp hp0
      rcases mul_eq_zero.1 hp with h | h
      · exact absurd h (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hp0 _)).ne'
      · exact h
    have hall : ∀ s > 1, powerSum y s = powerSum x s := by
      intro s hs
      have hpos : 0 < s * (s - 1) := mul_pos (by linarith) (by linarith)
      have h0 : ENNReal.ofReal ((powerSum (tensor y c) s - powerSum (tensor x c) s) /
          (s * (s - 1))) = 0 := by
        rw [gap_layer hX hY hphi hs, lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
        filter_upwards [hz2] with p hp
        rw [hp]; simp
      have h1 := ENNReal.ofReal_eq_zero.1 h0
      have h2 : ENNReal.ofReal (powerSum (tensor x c) s / (s * (s - 1))) ≤
          ENNReal.ofReal (powerSum (tensor y c) s / (s * (s - 1))) := by
        rw [powerSum_layer hX hs, powerSum_layer hY hs]
        exact setLIntegral_mono' measurableSet_Ioi fun p hp =>
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (hphi p hp)) _
      rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg (hY.powerSum_pos hs.le).le hpos.le),
        div_le_div_iff_of_pos_right hpos] at h2
      rw [div_nonpos_iff] at h1
      have h3 : powerSum (tensor y c) s = powerSum (tensor x c) s := by
        rcases h1 with h1 | h1
        · linarith [h1.2]
        · linarith [h1.1]
      rw [powerSum_tensor hx hc hs.le, powerSum_tensor hy hc hs.le] at h3
      exact mul_right_cancel₀ (hc.powerSum_pos hs.le).ne' h3
    obtain ⟨w₀, η, hη, hl⟩ := exists_dominant hx hy hne
    obtain ⟨u, hu, h⟩ := exists_ne_zero_of_dominant (mass_summable hx hy) w₀ (mass_ne_zero _) hη hl
    exact h (by rw [mass_transform hx hy hu, hall _ (by linarith), sub_self])
  constructor
  · -- compare the slope at one with the gap at two
    set G := powerSum (tensor y c) 2 - powerSum (tensor x c) 2 with hG
    have hG0 : 0 < G := hstrict 2 (by norm_num)
    have hzeroX : ∀ p, 1 ≤ p → phi (tensor x c) p = 0 := fun p hp =>
      (tsum_congr fun i => max_eq_right (by linarith [hX.le_one i])).trans tsum_zero
    have hzeroY : ∀ p, 1 ≤ p → phi (tensor y c) p = 0 := fun p hp =>
      (tsum_congr fun i => max_eq_right (by linarith [hY.le_one i])).trans tsum_zero
    have hbound : ∀ u ∈ Ioc (0 : ℝ) 1, G / 2 ≤
        (powerSum (tensor y c) (1 + u) - powerSum (tensor x c) (1 + u)) / u := by
      intro u hu
      have h2 := gap_layer hX hY hphi (s := 2) (by norm_num)
      have h1 := gap_layer hX hY hphi (s := 1 + u) (by linarith [hu.1])
      have hle : ENNReal.ofReal (G / (2 * (2 - 1))) ≤ ENNReal.ofReal
          ((powerSum (tensor y c) (1 + u) - powerSum (tensor x c) (1 + u)) /
            ((1 + u) * (1 + u - 1))) := by
        rw [hG, h2, h1]
        refine setLIntegral_mono' measurableSet_Ioi fun p hp => ?_
        rcases le_total 1 p with h | h
        · simp [gap, hzeroX p h, hzeroY p h]
        · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_ge hp h (by linarith [hu.2]))) _
      have hd := hstrict (1 + u) (by linarith [hu.1])
      have hu0 := hu.1
      rw [ENNReal.ofReal_le_ofReal_iff (by
        have : (0 : ℝ) < (1 + u) * (1 + u - 1) := mul_pos (by linarith) (by linarith)
        positivity)] at hle
      calc G / 2 = G / (2 * (2 - 1)) := by norm_num
        _ ≤ _ := hle
        _ ≤ _ := by
          refine div_le_div_of_nonneg_left hd.le hu0 ?_
          nlinarith
    have hlim : Tendsto (fun u : ℝ =>
        (powerSum (tensor y c) (1 + u) - powerSum (tensor x c) (1 + u)) / u) (𝓝[>] 0)
        (𝓝 d) := by
      have h := hd.mul (tendsto_powerSum_one hc)
      rw [mul_one] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu : 0 < u := hu
      rw [powerSum_tensor hx hc (by linarith), powerSum_tensor hy hc (by linarith)]
      field_simp
    have := ge_of_tendsto hlim (b := G / 2) (by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with u hu using hbound u hu)
    linarith
  · intro s hs
    have h := hstrict s hs
    rw [powerSum_tensor hx hc hs.le, powerSum_tensor hy hc hs.le, ← sub_mul] at h
    exact sub_pos.1 (pos_of_mul_pos_left h (hc.powerSum_pos hs.le).le)

/-- For finite entropies the slope of the difference of power sums at one is `H(x) - H(y)`. -/
lemma tendsto_slope_entropy (hx : IsProb x) (hy : IsProb y) (hHx : FiniteEntropy x)
    (hHy : FiniteEntropy y) :
    Tendsto (fun u : ℝ => (powerSum y (1 + u) - powerSum x (1 + u)) / u) (𝓝[>] 0)
      (𝓝 (entropy x - entropy y)) :=
  ((tendsto_entropy hx hHx).sub (tendsto_entropy hy hHy)).congr fun u => by ring

theorem catalyst_necessity [Countable ι] [Countable κ] {γ : Type*} [Countable γ] {c : γ → ℝ}
    (hx : IsProb x) (hy : IsProb y) (hHx : FiniteEntropy x)
    (hHy : FiniteEntropy y) (hne : ¬ SamePositive x y) (hc : IsProb c)
    (hmaj : Majorized (tensor x c) (tensor y c)) :
    entropy y < entropy x ∧ ∀ s > 1, powerSum x s < powerSum y s := by
  obtain ⟨h1, h2⟩ := catalyst_necessity_of_slope hx hy (tendsto_slope_entropy hx hy hHx hHy) hne
    hc hmaj
  exact ⟨sub_pos.1 h1, h2⟩

/-- **The exact criterion for countable catalysts.**  Let `x, y` be finite or countable probability
vectors of finite Shannon entropy whose multisets of positive entries differ.  There is a
countable probability vector `c` (entries zero allowed, so finite vectors are included) with
`x ⊗ c ≺ y ⊗ c` if and only if `H(x) > H(y)` and `∑ xᵢ^s < ∑ yᵢ^s` for every real `s > 1`.
No entropy assumption is made on `c`. -/
theorem countable_catalyst_iff [Countable ι] [Countable κ] {x : ι → ℝ} {y : κ → ℝ}
    (hx : IsProb x) (hy : IsProb y) (hHx : FiniteEntropy x) (hHy : FiniteEntropy y)
    (hne : ¬ SamePositive x y) :
    (∃ c : ℕ → ℝ, IsProb c ∧ Majorized (tensor x c) (tensor y c)) ↔
      entropy y < entropy x ∧ ∀ s : ℝ, 1 < s → powerSum x s < powerSum y s := by
  constructor
  · rintro ⟨c, hc, hmaj⟩
    exact catalyst_necessity hx hy hHx hHy hne hc hmaj
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc, -, h⟩ := exists_catalyst hx hy hHx hHy hne h1 h2
    exact ⟨c, hc, h⟩

end PereiraPloskerTrumping
