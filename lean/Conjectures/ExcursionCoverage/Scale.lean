import Conjectures.ExcursionCoverage.Order

/-! # Thinning, scaling and configurations with many points -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- Keep the points below `p` and rescale them to the unit interval. -/
noncomputable def thin (p : ℝ) (s : Multiset ℝ) : Multiset ℝ := (s.filter (· < p)).map (p⁻¹ * ·)

lemma M_mono {Φ Ψ : Multiset ℝ → ℝ≥0∞} (h : ∀ s, (∀ u ∈ s, u ∈ Ioo (0 : ℝ) 1) → Φ s ≤ Ψ s) : M Φ ≤ M Ψ :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (G_mono_on lam _ ae_lam fun s _ hs => h s hs) _

lemma M_add {Φ Ψ : Multiset ℝ → ℝ≥0∞} (h : Mm Φ) : M (fun s => Φ s + Ψ s) = M Φ + M Ψ := by
  rw [M, M, M, ← ENNReal.tsum_add]
  exact tsum_congr fun q => by rw [G_add lam _ h, mul_add]

lemma M_const_mul (c : ℝ≥0∞) {Φ : Multiset ℝ → ℝ≥0∞} (h : Mm Φ) : M (fun s => c * Φ s) = c * M Φ := by
  rw [M, M, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun q => by rw [G_const_mul lam _ c h]; ring

lemma M_sum {ι : Type*} (I : Finset ι) {Φ : ι → Multiset ℝ → ℝ≥0∞} (h : ∀ i, Mm (Φ i)) :
    M (fun s => ∑ i ∈ I, Φ i s) = ∑ i ∈ I, M (Φ i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [M, G]
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [M_add (h a), ih]

/-- The weights produced by thinning. -/
lemma thin_weight (i : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∑' j : ℕ, ((i + 1 + j : ℕ) : ℝ≥0∞)⁻¹ * (((i + 1 + j).choose (i + 1) : ℝ≥0∞) *
      (ENNReal.ofReal p ^ (i + 1) * ENNReal.ofReal (1 - p) ^ j)) = (i + 1 : ℝ≥0∞)⁻¹ := by
  have hr : ‖1 - p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one i hr).mul_left (p ^ (i + 1) / (i + 1))
  have e : ∀ j : ℕ, ((i + 1 + j : ℕ) : ℝ≥0∞)⁻¹ * (((i + 1 + j).choose (i + 1) : ℝ≥0∞) *
      (ENNReal.ofReal p ^ (i + 1) * ENNReal.ofReal (1 - p) ^ j)) =
      ENNReal.ofReal (p ^ (i + 1) / (i + 1) * (((j + i).choose i : ℝ) * (1 - p) ^ j)) := by
    intro j
    have h2 : ((i + 1 + j).choose (i + 1) : ℝ) * (i + 1) = (i + 1 + j : ℕ) * ((j + i).choose i : ℝ) := by
      have := Nat.add_one_mul_choose_eq (j + i) i
      rw [show j + i + 1 = i + 1 + j by ring] at this
      exact_mod_cast this.symm
    have h3 : (0 : ℝ) < (i + 1 + j : ℕ) := by exact_mod_cast (by omega : 0 < i + 1 + j)
    rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos h3, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4 : ((j + i).choose i : ℝ) = (i + 1 + j).choose (i + 1) * (i + 1) / (i + 1 + j : ℕ) := by
      rw [h2]; field_simp
    rw [h4]; field_simp
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by
    have : 0 ≤ 1 - p := by linarith
    positivity) h1.summable, h1.tsum_eq, sub_sub_cancel]
  have : ((i : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((i : ℝ) + 1)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
  rw [this]; congr 1; field_simp

lemma mm_thin (p : ℝ) {Ψ : Multiset ℝ → ℝ≥0∞} (hΨ : Mm Ψ) : Mm fun s => Ψ (thin p s) := by
  -- split according to the set of points below `p`
  intro q
  have h1 : ∀ u : Fin q → ℝ, Ψ (thin p (ms u)) = ∑ I : Finset (Fin q),
      {u : Fin q → ℝ | ∀ i, u i < p ↔ i ∈ I}.indicator
        (fun u => Ψ (I.val.map fun i => p⁻¹ * u i)) u := by
    intro u
    rw [Finset.sum_eq_single (Finset.univ.filter fun i => u i < p)]
    · rw [indicator_of_mem (by simp), thin, ms, Multiset.filter_map, Multiset.map_map]
      rfl
    · intro I _ hI
      refine indicator_of_notMem (fun h => hI ?_) _
      ext i; simpa using (h i).symm
    · simp
  simp only [h1]
  refine Finset.measurable_sum _ fun I _ => Measurable.indicator ?_ ?_
  · have h2 : ∀ u : Fin q → ℝ, (I.val.map fun i => p⁻¹ * u i) =
        ms fun j : Fin I.card => p⁻¹ * u (I.equivFin.symm j) := by
      intro u
      have h3 : ms (fun j : Fin I.card => p⁻¹ * u (I.equivFin.symm j)) =
          (Finset.univ : Finset I).val.map fun i : I => p⁻¹ * u i := by
        rw [ms, ← Finset.map_univ_equiv I.equivFin.symm, Finset.map_val, Multiset.map_map]; rfl
      rw [h3, Finset.univ_eq_attach]
      exact (Multiset.attach_map_val' I.val fun i => p⁻¹ * u i).symm
    simp only [h2]
    exact (hΨ _).comp (Measurable.of_eval fun j => (measurable_pi_apply _).const_mul _)
  · have : {u : Fin q → ℝ | ∀ i, u i < p ↔ i ∈ I} = ⋂ i, {u | u i < p ↔ i ∈ I} := by ext; simp
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ I
    · simpa [hi] using measurableSet_lt (measurable_pi_apply i) measurable_const
    · simpa [hi] using measurableSet_le measurable_const (measurable_pi_apply i)

lemma G_thin (q : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {Ψ : Multiset ℝ → ℝ≥0∞} (hΨ : Mm Ψ) :
    G lam q (fun s => Ψ (thin p s)) = ∑ x ∈ Finset.antidiagonal q, (q.choose x.1 : ℝ≥0∞) *
      (ENNReal.ofReal p ^ x.1 * ENNReal.ofReal (1 - p) ^ x.2) * G lam x.1 Ψ := by
  have hmeas := mm_thin p hΨ
  have hae1 : ∀ᵐ w ∂volume.restrict (Ioo 0 p), w ∈ Ioo 0 p := ae_restrict_mem measurableSet_Ioo
  have hae2 : ∀ᵐ w ∂big p, w ∈ Ioo p 1 := ae_restrict_mem measurableSet_Ioo
  nth_rw 1 [lam_split hp]
  rw [G_add_measure _ _ q hmeas]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc]; congr 1
  have hfin : IsFiniteMeasure (ENNReal.ofReal p • lam.map fun u => p * u) := by
    rw [← small_scale hp.1]; infer_instance
  have hmm : IsFiniteMeasure (lam.map fun u => p * u) := by infer_instance
  have hm2 : Mm fun s : Multiset ℝ => Ψ (s.map (p⁻¹ * ·)) := fun i => by
    simp only [map_ms]
    exact (hΨ i).comp (Measurable.of_eval fun j => (measurable_pi_apply _).const_mul _)
  have hb : big p univ = ENNReal.ofReal (1 - p) := by rw [big]; simp
  calc _ = G (volume.restrict (Ioo 0 p)) x.1 (fun s => G (big p) x.2 fun _ => Ψ (s.map (p⁻¹ * ·))) := by
        refine G_congr_on _ _ hae1 fun s _ hs1 => G_congr_on _ _ hae2 fun t _ ht => ?_
        rw [thin, Multiset.filter_add, Multiset.filter_eq_self.2 fun a ha => (hs1 a ha).2,
          Multiset.filter_eq_nil.2 fun a ha => not_lt.2 (ht a ha).1.le, add_zero]
    _ = ENNReal.ofReal (1 - p) ^ x.2 * G (volume.restrict (Ioo 0 p)) x.1
          fun s => Ψ (s.map (p⁻¹ * ·)) := by
        rw [← G_const_mul _ _ _ hm2]
        refine G_congr _ _ fun s _ => ?_
        rw [G, lintegral_const, mul_comm]
        congr 1
        rw [← hb, ← G_one (big p) x.2, G, lintegral_const, one_mul]
    _ = _ := by
        rw [small_scale hp.1, G_smul _ _ _ hm2, G_map lam (by fun_prop) _ hm2, mul_left_comm, mul_assoc]
        congr 2
        refine G_congr _ _ fun s _ => ?_
        rw [Multiset.map_map]
        congr 1
        conv_rhs => rw [← Multiset.map_id s]
        refine Multiset.map_congr rfl fun u _ => ?_
        have := hp.1.ne'
        simp only [Function.comp, id]; field_simp

/-- **Scaling.** The law `M` is invariant under thinning followed by rescaling. -/
theorem M_thin {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {Ψ : Multiset ℝ → ℝ≥0∞} (hΨ : Mm Ψ) (h0 : Ψ 0 = 0) :
    M (fun s => Ψ (thin p s)) = M Ψ := by
  set f : ℕ → ℕ → ℝ≥0∞ := fun i j => ((i + 1 + j : ℕ) : ℝ≥0∞)⁻¹ * (((i + 1 + j).choose (i + 1) : ℝ≥0∞) *
      (ENNReal.ofReal p ^ (i + 1) * ENNReal.ofReal (1 - p) ^ j)) * G lam (i + 1) Ψ with hf
  have e1 : ∀ q : ℕ, (q + 1 : ℝ≥0∞)⁻¹ * G lam (q + 1) (fun s => Ψ (thin p s)) =
      ∑ x ∈ Finset.antidiagonal q, f x.1 x.2 := by
    intro q
    rw [G_thin (q + 1) hp hΨ, Finset.Nat.sum_antidiagonal_succ]
    have : G lam 0 Ψ = 0 := by rw [G_zero]; exact h0
    rw [this, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.mem_antidiagonal.1 hx
    rw [hf]; dsimp only
    rw [show x.1 + 1 + x.2 = q + 1 by omega]
    push_cast; ring
  have e2 : ∑' q, ∑ x ∈ Finset.antidiagonal q, f x.1 x.2 = ∑' i, ∑' j, f i j := by
    rw [← ENNReal.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun q => ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort]; rfl
  rw [M, tsum_congr e1, e2, M]
  refine tsum_congr fun i => ?_
  rw [hf]; dsimp only
  rw [ENNReal.tsum_mul_right, thin_weight i hp.1 hp.2.le]

/-- Many points, none of them very large, form an exceptional set. -/
lemma M_tail {N Q : ℝ} (hN : 1 ≤ N) (hQ : 0 < Q) :
    M (fun s => if Q ≤ s.card ∧ ∀ u ∈ s, J u ≤ N then 1 else 0) ≤
      ENNReal.ofReal (2 * √N / Q * Real.exp (-(Q / (2 * √N)))) := by
  have hsN : 1 ≤ √N := Real.one_le_sqrt.2 hN
  set d := 1 / √N with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := (div_le_one (by positivity)).2 hsN
  have hone : ∫⁻ v, (if J v ≤ N then 1 else 0) ∂lam ≤ ENNReal.ofReal (1 - d) := by
    have : ∀ᵐ v ∂lam, (if J v ≤ N then (1 : ℝ≥0∞) else 0) ≤ (Ici d).indicator (fun _ => 1) v := by
      filter_upwards [ae_lam] with v hv
      split_ifs with h
      · rw [indicator_of_mem]
        rw [mem_Ici, hd, div_le_iff₀ (by positivity)]
        have h2 : 0 < v ^ 2 := pow_pos hv.1 2
        rw [J, inv_le_iff_one_le_mul₀ h2] at h
        refine (one_le_sq_iff₀ (by have := hv.1; positivity)).1 ?_
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      · exact zero_le
    refine (lintegral_mono_ae this).trans ?_
    rw [lintegral_indicator_const measurableSet_Ici, one_mul, lam, Measure.restrict_apply measurableSet_Ici]
    refine (measure_mono (show Ici d ∩ Ioo 0 1 ⊆ Ico d 1 from fun v hv => ⟨hv.1, hv.2.2⟩)).trans ?_
    rw [Real.volume_Ico]
  have hmeas : Measurable fun v => if J v ≤ N then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurable_J measurableSet_Iic) measurable_const measurable_const
  set z := Real.exp (-(d / 2)) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ q : ℕ, (q + 1 : ℝ≥0∞)⁻¹ * G lam (q + 1)
      (fun s => if Q ≤ s.card ∧ ∀ u ∈ s, J u ≤ N then 1 else 0) ≤
      ENNReal.ofReal (1 / Q * Real.exp (-(d * Q / 2)) * (z * z ^ q)) := by
    intro q
    by_cases hq : Q ≤ q + 1
    · have h1 : G lam (q + 1) (fun s => if Q ≤ s.card ∧ ∀ u ∈ s, J u ≤ N then 1 else 0) ≤
          ENNReal.ofReal ((1 - d) ^ (q + 1)) := by
        rw [ENNReal.ofReal_pow (by linarith)]
        refine le_trans ?_ (pow_le_pow_left' hone _)
        rw [← G_prod lam (q + 1) hmeas]
        refine G_mono lam _ fun s _ => ?_
        split_ifs with h
        · rw [Multiset.map_congr rfl fun u hu => ite_eq_left (h.2 u hu)]; simp
        · exact zero_le
      have h2 : (q + 1 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (q + 1)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_add (by positivity) (by norm_num)]; simp
      rw [h2]
      refine (mul_le_mul_right h1 _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc]
      refine mul_le_mul (one_div_le_one_div_of_le hQ hq) ?_ (pow_nonneg (by linarith) _) (by positivity)
      calc _ ≤ Real.exp (-d) ^ (q + 1) := by
            refine pow_le_pow_left₀ (by linarith) ?_ _
            linarith [Real.add_one_le_exp (-d)]
        _ = Real.exp (-(d * (q + 1) / 2)) * z ^ (q + 1) := by
            rw [hz, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; push_cast; ring
        _ ≤ _ := by
            rw [pow_succ']; gcongr
    · rw [G_congr lam (q + 1) (Ψ := fun _ => 0) fun s hs => ite_eq_right fun h => hq (by
        have := h.1; rw [hs] at this; push_cast at this; exact this)]
      rw [G]; simp
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  have hsum := ((hasSum_geometric_of_lt_one hz0.le hz1).mul_left z).mul_left
    (1 / Q * Real.exp (-(d * Q / 2)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hsum.summable, hsum.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : z * (1 - z)⁻¹ ≤ 2 / d := by
    have h4 : z * (1 + d / 2) ≤ 1 := by
      calc _ ≤ z * Real.exp (d / 2) := by gcongr; linarith [Real.add_one_le_exp (d / 2)]
        _ = 1 := by rw [hz, ← Real.exp_add]; simp
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hd0]; linarith
  calc _ ≤ 1 / Q * Real.exp (-(d * Q / 2)) * (2 / d) := by gcongr
    _ = _ := by
      rw [hd]
      have e : 1 / √N * Q / 2 = Q / (2 * √N) := by field_simp
      rw [e]; field_simp

/-- The exceptional set is negligible in comparison with `exp(-r k)`, once the scale is at least a
multiple of `k⁴`. -/
lemma M_tail' {D c r ε : ℝ} (hD : 0 < D) (hc : 0 < c) (hε : 0 < ε) : ∃ K, 1 ≤ K ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ t : ℝ, K * k ^ 4 ≤ t →
    M (fun s => if t / (D * k) ≤ s.card ∧ ∀ u ∈ s, J u ≤ c * t then 1 else 0) ≤
      ENNReal.ofReal (ε * Real.exp (-(r * k))) := by
  set z0 := max (2 * r) (2 / ε) with hz0
  have hz0p : 0 < z0 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨max (max 1 (1 / c)) ((z0 * D * √c) ^ 2), (le_max_left _ _).trans (le_max_left _ _),
    fun k hk t ht => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have ht1 : 1 / c ≤ t := by
    refine le_trans ?_ ht
    have := (le_max_right 1 (1 / c)).trans (le_max_left _ ((z0 * D * √c) ^ 2))
    have h0 : 0 ≤ max (max 1 (1 / c)) ((z0 * D * √c) ^ 2) := le_trans (by positivity) this
    nlinarith
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hct : 1 ≤ c * t := by rw [div_le_iff₀ hc] at ht1; linarith
  have h1 : z0 * D * √c * k ^ 2 ≤ √t := by
    refine Real.le_sqrt_of_sq_le ?_
    calc _ = (z0 * D * √c) ^ 2 * k ^ 4 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
      _ ≤ _ := ht
  refine (M_tail hct (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hst : 0 < √t := Real.sqrt_pos.2 htp
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  have h2 : z0 * k ≤ t / (D * k) / √(c * t) := by
    rw [Real.sqrt_mul hc.le, div_div, le_div_iff₀ (by positivity)]
    calc _ = z0 * D * √c * k ^ 2 * √t := by ring
      _ ≤ √t * √t := by gcongr
      _ = t := Real.mul_self_sqrt htp.le
  set y := t / (D * k) / √(c * t) with hy
  have hyp : 0 < y := by positivity
  have e1 : 2 * √(c * t) / (t / (D * k)) = 2 / y := by rw [hy]; field_simp
  have e2 : t / (D * k) / (2 * √(c * t)) = y / 2 := by rw [hy]; field_simp
  rw [e1, e2]
  have h3 : z0 ≤ y := le_trans (by nlinarith) h2
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hε.le
  · have : 2 / ε ≤ y := (le_max_right _ _).trans h3
    rw [div_le_iff₀ hε] at this; rw [div_le_iff₀ hyp]; linarith
  · have : 2 * r * k ≤ y := le_trans (by gcongr; exact le_max_left _ _) h2
    linarith

end ExcursionCoverage
