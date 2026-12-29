import Conjectures.BugeaudCantorSelfNormal.Counting
import Conjectures.BugeaudCantorSelfNormal.Translates

/-!
# Affine images give no mass to orbits with too many biased blocks

Points for which almost all of the first `N` blocks of `m` digits have a frequency bias are
covered by few neighbourhoods of translates of one self-similar set.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {b : ℝ}

/-- The points whose first `m` digits contain `w` with a frequency bias of at least `δ`. -/
def biasedSet (b : ℝ) (w : List ℕ) (δ : ℝ) (m : ℕ) : Set ℝ :=
  {y | δ * m ≤ |(occ w (digs b m y) : ℝ) - m * freq b w|}

open Classical in
/-- The number of the first `N` blocks of length `m` without a bias. -/
noncomputable def goodCount (b : ℝ) (w : List ℕ) (δ : ℝ) (m N : ℕ) (x : ℝ) : ℕ :=
  ((Finset.range N).filter fun k => (greedy b)^[m * k] x ∉ biasedSet b w δ m).card

/-- The possible values of words of length `n`. -/
noncomputable def vals (b : ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | n + 1 => Finset.image₂ (fun (a : ℕ) v => b⁻¹ * (a + v)) (Finset.range (⌊b⌋₊ + 1)) (vals b n)

lemma card_vals (b : ℝ) (n : ℕ) : (vals b n).card ≤ (⌊b⌋₊ + 1) ^ n := by
  induction n with
  | zero => simp [vals]
  | succ n ih =>
    refine (Finset.card_image₂_le _ _ _).trans ?_
    rw [Finset.card_range, pow_succ, mul_comm]
    gcongr

lemma val_mem_vals (hb : 1 < b) (n : ℕ) : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
    val b (digs b n x) ∈ vals b n := by
  induction n with
  | zero => intro x _; simp [vals, digs, val]
  | succ n ih =>
    intro x hx
    refine Finset.mem_image₂.2 ⟨⌊b * x⌋₊, ?_, _, ih (greedy_mem b x), rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (by nlinarith [hx.2])

/-- Expansion of a point into blocks of `m` digits. -/
lemma sum_blocks (hb : 1 < b) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    ∑ k : Fin N, ((b⁻¹) ^ m) ^ (k : ℕ) * val b (digs b m ((greedy b)^[m * k] x))
      = x - ((b⁻¹) ^ m) ^ N * (greedy b)^[m * N] x := by
  rw [← Finset.sum_range fun k => ((b⁻¹) ^ m) ^ k * val b (digs b m ((greedy b)^[m * k] x))]
  have h : ∀ k ∈ Finset.range N, ((b⁻¹) ^ m) ^ k * val b (digs b m ((greedy b)^[m * k] x))
      = ((b⁻¹) ^ m) ^ k * (greedy b)^[m * k] x
        - ((b⁻¹) ^ m) ^ (k + 1) * (greedy b)^[m * (k + 1)] x := by
    intro k _
    have h0 : 0 ≤ (greedy b)^[m * k] x := by
      rcases Nat.eq_zero_or_pos (m * k) with h | h
      · rw [h]; exact hx.1
      · exact (iterate_greedy_mem' b x h).1
    rw [val_digs hb _ h0, ← Function.iterate_add_apply, show m + m * k = m * (k + 1) by ring]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub' fun k => ((b⁻¹) ^ m) ^ k * (greedy b)^[m * k] x]
  simp

/-- The covering of the points with at most `E` unbiased blocks. -/
lemma exists_record (hb : 1 < b) {w : List ℕ} {δ : ℝ} {m M : ℕ} {t : Fin M → ℝ}
    (h0 : ∃ i, t i = 0) (hV : ∀ y ∈ Icc (0 : ℝ) 1, y ∈ biasedSet b w δ m →
      ∃ i, ∃ s ∈ drops b m, val b (digs b m y) = t i + s)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {N E : ℕ} (hE : goodCount b w δ m N x ≤ E) :
    ∃ T : Finset (Fin N), T.card ≤ E ∧
      ∃ s ∈ Fintype.piFinset (fun k => if k ∈ T then vals b m else drops b m),
      ∃ v : Fin N → Fin M,
        x ∈ Icc (∑ k : Fin N, ((b⁻¹) ^ m) ^ (k : ℕ) * s k + psum ((b⁻¹) ^ m) t v)
          (∑ k : Fin N, ((b⁻¹) ^ m) ^ (k : ℕ) * s k + psum ((b⁻¹) ^ m) t v + ((b⁻¹) ^ m) ^ N) := by
  classical
  have hb0 : 0 < b := by linarith
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  set T : Finset (Fin N) := Finset.univ.filter fun k =>
    (greedy b)^[m * k] x ∉ biasedSet b w δ m with hT
  have hTc : T.card = goodCount b w δ m N x := by
    rw [hT, goodCount, Finset.card_filter, Finset.card_filter, Finset.sum_range]
  have hmem : ∀ k, (greedy b)^[m * k] x ∈ Icc (0 : ℝ) 1 := fun k =>
    Ico_subset_Icc_self (iterate_mem_Ico hx _)
  have hch : ∀ k : Fin N, ∃ i, ∃ s ∈ (if k ∈ T then vals b m else drops b m),
      val b (digs b m ((greedy b)^[m * k] x)) = t i + s := by
    intro k
    by_cases hk : k ∈ T
    · obtain ⟨i, hi⟩ := h0
      rw [ite_eq_left hk]
      exact ⟨i, _, val_mem_vals hb m (hmem k), by rw [hi, zero_add]⟩
    · rw [ite_eq_right hk]
      refine hV _ (hmem k) ?_
      by_contra hc
      exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  choose v s hs hvs using hch
  refine ⟨T, hTc.le.trans hE, s, Fintype.mem_piFinset.2 hs, v, ?_⟩
  have h1 := sum_blocks hb m hx' N
  simp only [hvs, mul_add, Finset.sum_add_distrib] at h1
  have h2 : 0 < ((b⁻¹) ^ m) ^ N := by positivity
  have h3 := hmem N
  have h4 := mul_nonneg h2.le h3.1
  have h5 := mul_le_mul_of_nonneg_left h3.2 h2.le
  rw [psum]
  constructor <;> linarith

/-- The measure of the points with at most `E` unbiased blocks. -/
lemma measure_record_le (hb : 1 < b) {w : List ℕ} {δ : ℝ} {m M : ℕ} {t : Fin M → ℝ}
    (h0 : ∃ i, t i = 0) (hV : ∀ y ∈ Icc (0 : ℝ) 1, y ∈ biasedSet b w δ m →
      ∃ i, ∃ s ∈ drops b m, val b (digs b m y) = t i + s) {σ : Measure ℝ} {N E : ℕ} {B : ℝ}
    (hσ : ∀ x₀ : ℝ, σ {x | ∃ v : Fin N → Fin M, x ∈ Icc (x₀ + psum ((b⁻¹) ^ m) t v)
      (x₀ + psum ((b⁻¹) ^ m) t v + ((b⁻¹) ^ m) ^ N)} ≤ ENNReal.ofReal B) :
    σ {x | x ∈ Ico (0 : ℝ) 1 ∧ goodCount b w δ m N x ≤ E}
      ≤ ENNReal.ofReal (2 ^ N * (((⌊b⌋₊ : ℝ) + 1) ^ (m * E) * (m + 1) ^ N) * B) := by
  classical
  set P : Finset (Fin N) → Finset (Fin N → ℝ) := fun T =>
    Fintype.piFinset fun k => if k ∈ T then vals b m else drops b m with hP
  set A : (Fin N → ℝ) → Set ℝ := fun s => {x | ∃ v : Fin N → Fin M,
    x ∈ Icc (∑ k : Fin N, ((b⁻¹) ^ m) ^ (k : ℕ) * s k + psum ((b⁻¹) ^ m) t v)
      (∑ k : Fin N, ((b⁻¹) ^ m) ^ (k : ℕ) * s k + psum ((b⁻¹) ^ m) t v + ((b⁻¹) ^ m) ^ N)} with hA
  set Ts : Finset (Finset (Fin N)) := Finset.univ.filter fun T => T.card ≤ E with hTs
  have hPc : ∀ T ∈ Ts, (P T).card ≤ (⌊b⌋₊ + 1) ^ (m * E) * (m + 1) ^ N := by
    intro T hT
    rw [hP, Fintype.card_piFinset]
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin N)), (if k ∈ T then vals b m else drops b m).card
        ≤ (if k ∈ T then (⌊b⌋₊ + 1) ^ m else 1) * (m + 1) := by
      intro k _
      split_ifs
      · exact (card_vals b m).trans (Nat.le_mul_of_pos_right _ (by omega))
      · rw [one_mul]; exact card_drops b m
    refine (Finset.prod_le_prod h1).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    have h2 : T.card ≤ E := (Finset.mem_filter.1 hT).2
    gcongr
  have hsub : {x | x ∈ Ico (0 : ℝ) 1 ∧ goodCount b w δ m N x ≤ E} ⊆ ⋃ T ∈ Ts, ⋃ s ∈ P T, A s := by
    rintro x ⟨hx, hE⟩
    obtain ⟨T, hT, s, hs, v, hv⟩ := exists_record hb h0 hV hx hE
    exact mem_iUnion₂.2 ⟨T, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩,
      mem_iUnion₂.2 ⟨s, hs, v, hv⟩⟩
  have hTc : Ts.card ≤ 2 ^ N := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  set Q : ℕ := (⌊b⌋₊ + 1) ^ (m * E) * (m + 1) ^ N with hQ
  calc _ ≤ ∑ T ∈ Ts, ∑ s ∈ P T, σ (A s) := (measure_mono hsub).trans
        ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun T _ => measure_biUnion_finset_le _ _))
    _ ≤ ∑ T ∈ Ts, ∑ _s ∈ P T, ENNReal.ofReal B := by
        gcongr with T _ s _; exact hσ _
    _ ≤ ∑ T ∈ Ts, (Q : ℝ≥0∞) * ENNReal.ofReal B := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr; exact hPc T hT
    _ ≤ ((2 ^ N : ℕ) : ℝ≥0∞) * ((Q : ℝ≥0∞) * ENNReal.ofReal B) := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), hQ]
        congr 1; push_cast; ring

/-- Affine images of a separated system are separated. -/
lemma ExpSep.affine {m : ℕ} {r : ℝ} {u : Fin m → ℝ} (h : ExpSep r u) {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ExpSep r fun i => a * u i + t := by
  obtain ⟨c, hc0, hc1, hf⟩ := h
  refine ⟨c / 2, by positivity, by linarith, ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, ((1 : ℝ) / 2) ^ n < |a| :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (abs_pos.2 ha))
  refine (hf.and_eventually h1).mono fun n ⟨h2, h3⟩ v w hvw => ?_
  have h4 : ∀ v : Fin n → Fin m, psum r (fun i => a * u i + t) v
      = a * psum r u v + ∑ i : Fin n, r ^ (i : ℕ) * t := by
    intro v
    rw [psum, psum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4, h4, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, div_eq_mul_one_div, mul_pow, mul_comm]
  exact mul_le_mul h3.le (h2 v w hvw) (by positivity) (abs_nonneg _)

/-- Power bound for affine images. -/
lemma affine_power {μ : Measure ℝ} {C α : ℝ}
    (h : ∀ c h : ℝ, 0 ≤ h → μ (Icc c (c + h)) ≤ ENNReal.ofReal (C * h ^ α)) {a : ℝ} (ha : a ≠ 0)
    (t : ℝ) : ∃ C' : ℝ, 1 ≤ C' ∧ ∀ c h : ℝ, 0 < h →
      μ.map (fun y => a * y + t) (Icc c (c + h)) ≤ ENNReal.ofReal (C' * h ^ α) := by
  have ha' := abs_pos.2 ha
  refine ⟨max 1 (C * |a|⁻¹ ^ α), le_max_left _ _, fun c x hx => ?_⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc]
  have h1 : (fun y => a * y + t) ⁻¹' Icc c (c + x)
      ⊆ Icc (min ((c - t) / a) ((c + x - t) / a)) (min ((c - t) / a) ((c + x - t) / a) + x * |a|⁻¹) := by
    intro y hy
    simp only [mem_preimage, mem_Icc] at hy ⊢
    rcases lt_or_gt_of_ne ha with h2 | h2
    · have h3 : (c + x - t) / a ≤ (c - t) / a := by
        rw [div_le_div_right_of_neg h2]; linarith
      rw [min_eq_right h3, abs_of_neg h2]
      constructor
      · rw [div_le_iff_of_neg h2]; linarith
      · have : (c + x - t) / a + x * (-a)⁻¹ = (c - t) / a := by field_simp; ring
        rw [this, le_div_iff_of_neg h2]; linarith
    · have h3 : (c - t) / a ≤ (c + x - t) / a := by gcongr; linarith
      rw [min_eq_left h3, abs_of_pos h2]
      constructor
      · rw [div_le_iff₀ h2]; linarith
      · have : (c - t) / a + x * a⁻¹ = (c + x - t) / a := by field_simp; ring
        rw [this, le_div_iff₀ h2]; linarith
  refine (measure_mono h1).trans ((h _ _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [Real.mul_rpow hx.le (by positivity)]
  calc _ = C * |a|⁻¹ ^ α * x ^ α := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- For large `m` the reduced biased words, with two further words, form a suitable system. -/
lemma exists_system (hb : 1 < b) {w : List ℕ} (hw : w ≠ []) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ᶠ m : ℕ in atTop, ∃ (M : ℕ) (t : Fin M → ℝ), 2 ≤ M ∧
      Real.log M ≤ (1 - η) * (m * Real.log b) ∧ (∀ i, t i ∈ full b m) ∧ Function.Injective t ∧
      (∃ i, t i = 0) ∧ ∀ y ∈ Icc (0 : ℝ) 1, y ∈ biasedSet b w δ m →
        ∃ i, ∃ s ∈ drops b m, val b (digs b m y) = t i + s := by
  classical
  have hb0 : 0 < b := by linarith
  have hl := Real.log_pos hb
  obtain ⟨η, hη0, hη1, h⟩ := card_biased_le hb hw (half_pos hδ)
  refine ⟨η / 2, by positivity, by linarith, ?_⟩
  obtain ⟨m0, hm0⟩ := exists_nat_ge (2 * w.length / δ)
  have h1 : Tendsto (fun m : ℕ => b ^ (η / 2 * m)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one b hb).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have h2 : ∀ᶠ m : ℕ in atTop, 2 ≤ (full b m).card := by
    have h3 := tendsto_pow_const_div_const_pow_of_one_lt 1 hb
    have h4 := tendsto_pow_const_div_const_pow_of_one_lt 0 hb
    have h5 := h3.add h4
    rw [add_zero] at h5
    filter_upwards [h5.eventually (gt_mem_nhds one_pos)] with m hm
    have h6 := le_card_full hb m
    have h7 : (0 : ℝ) < m + 1 := by positivity
    have h8 : (0 : ℝ) < b ^ m := by positivity
    rw [pow_one, pow_zero, ← add_div, div_lt_one h8] at hm
    have h9 : 1 < b ^ m / (m + 1) := (one_lt_div h7).2 hm
    have h10 : (1 : ℝ) < (full b m).card := h9.trans_le h6
    exact_mod_cast h10
  filter_upwards [h, h1.eventually_ge_atTop 3, h2, eventually_ge_atTop m0] with m hm hm1 hm2 hm3
  have hm3 : (w.length : ℝ) ≤ δ / 2 * m := by
    have : 2 * w.length / δ ≤ m := hm0.trans (by exact_mod_cast hm3)
    rw [div_le_iff₀ hδ] at this; linarith
  obtain ⟨v₁, hv₁, hv₁0⟩ := Finset.exists_mem_ne (by omega : 1 < (full b m).card) 0
  set V : Finset ℝ := insert 0 (insert v₁ (biased b w (δ / 2) m)) with hV
  have hVf : V ⊆ full b m := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact zero_mem_full hb m
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv₁
      · exact (Finset.mem_filter.1 hx).1
  have hVc : 2 ≤ V.card := by
    have : ({0, v₁} : Finset ℝ) ⊆ V := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hV]
    rw [← Finset.card_pair hv₁0.symm]
    exact Finset.card_le_card this
  refine ⟨V.card, fun i => V.equivFin.symm i, hVc, ?_, fun i => hVf (V.equivFin.symm i).2,
    fun i j hij => V.equivFin.symm.injective (Subtype.ext hij),
    ⟨V.equivFin ⟨0, by simp [hV]⟩, by simp⟩, fun y hy hyb => ?_⟩
  · have h3 : (V.card : ℝ) ≤ b ^ ((1 - η / 2) * m) := by
      have h4 : (V.card : ℝ) ≤ (biased b w (δ / 2) m).card + 2 := by
        exact_mod_cast (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ (Finset.card_insert_le _ _))
      have h5 : b ^ ((1 - η / 2) * m) = b ^ ((1 - η) * m) * b ^ (η / 2 * m) := by
        rw [← Real.rpow_add hb0]; congr 1; ring
      have h6 : 1 ≤ b ^ ((1 - η) * m) := Real.one_le_rpow hb.le
        (mul_nonneg (by linarith) m.cast_nonneg)
      rw [h5]; nlinarith
    have h7 := Real.log_le_log (by exact_mod_cast (by omega : 0 < V.card)) h3
    rw [Real.log_rpow hb0] at h7
    linarith
  · obtain ⟨v, hv, s, hs, e⟩ := exists_biased hb hm3 hy hyb
    exact ⟨V.equivFin ⟨v, by simp [hV, hv]⟩, s, hs, by simpa using e⟩

/-- **The exceptional set is null for all affine images.** -/
theorem avoid (hSh : ShmerkinConvolution) {n : ℕ} {p u : Fin n → ℝ} {r : ℝ} (hp : Weights p)
    (hn : 2 ≤ n) (hu : Function.Injective u) (hr0 : 0 < r) (hr1 : r < 1) (hsep : ExpSep r u)
    (hb : 1 < b) (hirr : Irrational (Real.log b / Real.log r)) {w : List ℕ} (hw : w ≠ []) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ a t : ℝ, a ≠ 0 →
      (ssLaw p r u).map (fun y => a * y + t)
        {x | x ∈ Ico (0 : ℝ) 1 ∧ ∀ᶠ N : ℕ in atTop, (goodCount b w δ m N x : ℝ) ≤ ε * N} = 0 := by
  have hb0 : 0 < b := by linarith
  have hl := Real.log_pos hb
  obtain ⟨C, α, hC, hα0, -, hF⟩ := exists_frostman hp hr0 hr1 hn hu
  obtain ⟨η, hη0, hη1, hsys⟩ := exists_system hb hw hδ
  set ρ := min α η with hρ
  have hρ0 : 0 < ρ := lt_min hα0 hη0
  set K : ℝ := (⌊b⌋₊ : ℝ) + 1 with hK
  have hK1 : 1 < K := by
    have h1 : b < K := Nat.lt_floor_add_one b
    linarith
  have hlK := Real.log_pos hK1
  set ε := ρ / 8 * Real.log b / Real.log K with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * Real.log K = ρ / 8 * Real.log b := by rw [hε]; field_simp
  refine ⟨ε, hε0, ?_⟩
  have hR : Tendsto (fun m : ℕ => (b⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)
  set g := Real.exp (-(ρ / 4 * Real.log b)) with hg
  have hg1 : g < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  have hθ : ∀ᶠ m : ℕ in atTop, 2 * ((m : ℝ) + 1) * g ^ m < 1 := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (r := g) (by positivity) hg1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := g) (by positivity) hg1
    have h3 := (h1.add h2).const_mul 2
    rw [add_zero, mul_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds one_pos)] with m hm
    linarith
  filter_upwards [hsys, hR.eventually (gt_mem_nhds hr0), hθ, eventually_ge_atTop 1]
    with m ⟨M, t, hM, hMl, htf, htinj, ht0, hV⟩ hm1 hm2 hm3 a t' ha
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm3
  set R := (b⁻¹) ^ m with hRdef
  have hR0 : 0 < R := by positivity
  have hlogR : Real.log R = -(m * Real.log b) := by
    rw [hRdef, Real.log_pow, Real.log_inv]; ring
  have ht01 : ∀ i, 0 ≤ t i ∧ R + t i ≤ 1 := fun i => by
    have h1 := (mem_full_iff hb).1 (htf i)
    exact ⟨h1.nonneg, by linarith [h1.right_le]⟩
  have htsep : ∀ i j, i ≠ j → R ≤ |t i - t j| := by
    intro i j hij
    have h1 := (mem_full_iff hb).1 (htf i)
    have h2 := (mem_full_iff hb).1 (htf j)
    rcases lt_or_gt_of_ne fun h => hij (htinj h) with h3 | h3
    · rw [abs_sub_comm]
      exact le_trans (by linarith [full_separated hb h1 h2 h3]) (le_abs_self _)
    · exact le_trans (by linarith [full_separated hb h2 h1 h3]) (le_abs_self _)
  have hirr' : Irrational (Real.log R / Real.log r) := by
    rw [hlogR, neg_div, mul_div_assoc]
    exact (hirr.natCast_mul (by omega)).neg
  obtain ⟨C₁, hC₁, hF₁⟩ := affine_power hF ha t'
  rw [ssLaw_map_affine hr0 hr1] at hF₁ ⊢
  have hu' : Function.Injective fun i => a * u i + t' * (1 - r) := fun i j hij =>
    hu (mul_left_cancel₀ ha (add_right_cancel hij))
  obtain ⟨D, hD, hhit⟩ := hit_bound hSh hp hu' hr1 (hsep.affine ha _) hC₁ hF₁ hM hR0 hm1 hirr'
    ht01 htsep hρ0 (min_le_left _ _) (by
      rw [hlogR, neg_neg]
      have h1 : Real.log M / (m * Real.log b) ≤ 1 - η := by
        rw [div_le_iff₀ (by positivity)]; exact hMl
      linarith [min_le_right α η])
  set σ := ssLaw p r fun i => a * u i + t' * (1 - r)
  set θ := 2 * ((m : ℝ) + 1) * g ^ m with hθdef
  have hθ0 : 0 < θ := by positivity
  have hbound : ∀ N : ℕ, σ {x | x ∈ Ico (0 : ℝ) 1 ∧ (goodCount b w δ m N x : ℝ) ≤ ε * N}
      ≤ ENNReal.ofReal (D * θ ^ N) := by
    intro N
    have h1 := measure_record_le hb ht0 hV (σ := σ) (N := N) (E := ⌊ε * N⌋₊) (hhit N)
    refine le_trans (measure_mono fun x hx => ?_) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact ⟨hx.1, Nat.le_floor hx.2⟩
    have h2 : K ^ (m * ⌊ε * N⌋₊) ≤ (Real.exp (ρ / 8 * Real.log b * m)) ^ N := by
      rw [← Real.exp_nat_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.2 ?_
      have h3 : (⌊ε * N⌋₊ : ℝ) ≤ ε * N := Nat.floor_le (by positivity)
      push_cast
      calc _ = Real.log K * m * ⌊ε * N⌋₊ := by ring
        _ ≤ Real.log K * m * (ε * N) := by gcongr
        _ = (ε * Real.log K) * m * N := by ring
        _ = _ := by rw [hεK]; ring
    have h4 : R ^ (ρ / 2) = Real.exp (-(ρ / 2 * Real.log b) * m) := by
      rw [Real.rpow_def_of_pos hR0, hlogR]; congr 1; ring
    have h5 : Real.exp (ρ / 8 * Real.log b * m) * R ^ (ρ / 2) ≤ g ^ m := by
      rw [h4, ← Real.exp_add, hg, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ ρ * Real.log b * m := by positivity
      linarith
    have h6 : 0 ≤ R ^ (ρ / 2) := by positivity
    calc _ ≤ 2 ^ N * ((Real.exp (ρ / 8 * Real.log b * m)) ^ N * (m + 1) ^ N)
          * (D * (R ^ (ρ / 2)) ^ N) := by gcongr
      _ = D * (2 * ((m : ℝ) + 1) * (Real.exp (ρ / 8 * Real.log b * m) * R ^ (ρ / 2))) ^ N := by
          simp only [mul_pow]; ring
      _ ≤ _ := by rw [hθdef]; gcongr
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (D * θ ^ N)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hm2).const_mul D
    rw [mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  have hsub : {x | x ∈ Ico (0 : ℝ) 1 ∧ ∀ᶠ N : ℕ in atTop, (goodCount b w δ m N x : ℝ) ≤ ε * N}
      ⊆ ⋃ N₀ : ℕ, {x | x ∈ Ico (0 : ℝ) 1 ∧ ∀ N ≥ N₀, (goodCount b w δ m N x : ℝ) ≤ ε * N} := by
    rintro x ⟨hx, h⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
    exact mem_iUnion.2 ⟨N₀, hx, hN₀⟩
  refine measure_mono_null hsub (measure_iUnion_null fun N₀ => ?_)
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_ge_atTop N₀] with N hN
  refine le_trans (measure_mono fun x hx => ?_) (hbound N)
  exact ⟨hx.1, hx.2 N hN⟩

end BugeaudCantorSelfNormal
