import Conjectures.SimmonsWeissHausdorff.Dim

/-!
# `0 < μH[δ] F_N < ∞` and the branching of the Hausdorff measure
-/

open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace SimmonsWeissHausdorff

variable {N : ℕ}

lemma abs_pt_sub_le {ω σ : ℕ → Fin N} {n} (h : σ ∈ cyl ω n) :
    |pt σ - pt ω| ≤ 1 / Q ω n ^ 2 := by
  rw [pt_eq_frac σ n, pt_eq_frac ω n,
    frac_congr (a := dig σ) (b := dig ω) (fun i hi => by simp [dig, h i hi])]
  set s := pt fun i => σ (n + i)
  set t := pt fun i => ω (n + i)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := val_mem_Icc (dig_pos _)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := val_mem_Icc (dig_pos _)
  have hq : 0 < Q ω n := Q_pos ω n
  rw [abs_frac_sub (dig_pos ω) n hs.1 ht.1, sq]
  refine div_le_div₀ zero_le_one ?_ (mul_pos hq hq)
    (mul_le_mul (qq_le_den hs.1) (qq_le_den ht.1) hq.le (le_trans hq.le (qq_le_den hs.1)))
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

lemma continuous_pt : Continuous (pt (N := N)) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [(isOpen_cyl ω (k + 1)).mem_nhds (self_mem_cyl ω (k + 1))] with σ hσ
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_pt_sub_le hσ) (lt_of_le_of_lt ?_ hk)
  have h1 : ((k : ℝ) + 1) ≤ Q ω (k + 1) := by
    unfold Q
    exact_mod_cast le_qq (dig_pos ω) (k + 1)
  have h2 := one_le_Q ω (k + 1)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma pt_injective : Function.Injective (pt (N := N)) := by
  intro ω σ h
  have := val_injective (dig_pos ω) (dig_pos σ) h
  funext i
  have h1 := congrFun this i
  simp only [dig, Nat.add_right_cancel_iff] at h1
  exact Fin.ext h1

lemma range_pt : Set.range (pt (N := N)) = digitSet N := by
  ext x
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨dig ω, fun i => ⟨dig_pos ω i, dig_le ω i⟩, tendsto_conv (dig_pos ω)⟩
  · rintro ⟨a, ha, hx⟩
    have hp : Pos a := fun i => (ha i).1
    let ω : ℕ → Fin N := fun i => ⟨a i - 1, by have := ha i; omega⟩
    have : dig ω = a := by
      funext i
      have := (ha i).1
      simp only [dig, ω]
      omega
    refine ⟨ω, ?_⟩
    unfold pt
    rw [this]
    exact tendsto_nhds_unique (tendsto_conv hp) hx

/-- Two points whose first digits differ are uniformly separated. -/
lemma le_abs_pt_sub {σ τ : ℕ → Fin N} (h : σ 0 ≠ τ 0) :
    1 / ((N : ℝ) + 1) ^ 3 ≤ |pt σ - pt τ| := by
  have main : ∀ σ τ : ℕ → Fin N, dig σ 0 < dig τ 0 → 1 / ((N : ℝ) + 1) ^ 3 ≤ pt σ - pt τ := by
    intro σ τ h
    set M : ℝ := (N : ℝ) + 1 with hM
    have hM0 : 0 < M := by positivity
    have low : ∀ a : ℕ → ℕ, Pos a → (∀ i, a i ≤ N) → 1 / M ≤ val a := by
      intro a ha hb
      rw [val_eq_one_div ha]
      have h1 : (a 0 : ℝ) ≤ N := by exact_mod_cast hb 0
      have h2 := (val_mem_Icc (ha.shift 1)).2
      have h3 := (val_mem_Icc (ha.shift 1)).1
      have h4 : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
      exact one_div_le_one_div_of_le (by linarith) (by rw [hM]; linarith)
    have hσ := low _ (dig_pos σ) (dig_le σ)
    have hτ := low _ (dig_pos τ) (dig_le τ)
    have hσ' := low _ ((dig_pos σ).shift 1) fun i => dig_le σ (1 + i)
    have hτ' := low _ ((dig_pos τ).shift 1) fun i => dig_le τ (1 + i)
    have e1 := val_eq_one_div (dig_pos σ)
    have e2 := val_eq_one_div (dig_pos τ)
    set s' := val (shift 1 (dig σ))
    set t' := val (shift 1 (dig τ))
    have hs1 : s' ≤ 1 - 1 / (M + 1) := by
      have hs'' := low _ (((dig_pos σ).shift 1).shift 1) fun i => dig_le σ (1 + (1 + i))
      have hb : (1 : ℝ) ≤ shift 1 (dig σ) 0 := by exact_mod_cast (dig_pos σ).shift 1 0
      have e := val_eq_one_div ((dig_pos σ).shift 1)
      have : s' ≤ 1 / (1 + 1 / M) := by
        show val (shift 1 (dig σ)) ≤ _
        rw [e]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      refine le_trans this (le_of_eq ?_)
      field_simp
      ring
    have hab : (dig σ 0 : ℝ) + 1 ≤ dig τ 0 := by exact_mod_cast h
    have ha : (1 : ℝ) ≤ dig σ 0 := by exact_mod_cast dig_pos σ 0
    have hs0 : 0 ≤ s' := le_trans (by positivity) hσ'
    have ht0 : 0 ≤ t' := le_trans (by positivity) hτ'
    have hgap : 1 / M ≤ (dig τ 0 + t') - (dig σ 0 + s') := by
      have : 1 / (M + 1) ≥ 0 := by positivity
      linarith
    have hA : (0 : ℝ) < dig σ 0 + s' := by linarith
    have hB : (0 : ℝ) < dig τ 0 + t' := by linarith
    have hdiff : pt σ - pt τ = ((dig τ 0 + t') - (dig σ 0 + s')) * pt σ * pt τ := by
      unfold pt
      rw [e1, e2]
      field_simp
    rw [hdiff, show 1 / M ^ 3 = 1 / M * (1 / M) * (1 / M) by
      simp only [one_div, ← inv_pow]; ring]
    have h0 : (0 : ℝ) ≤ 1 / M := by positivity
    exact mul_le_mul (mul_le_mul hgap hσ h0 (le_trans h0 hgap)) hτ h0
      (mul_nonneg (le_trans h0 hgap) (le_trans h0 hσ))
  have : dig σ 0 ≠ dig τ 0 := fun e => h (Fin.ext (by simpa [dig] using e))
  rcases lt_or_gt_of_ne this with h' | h'
  · exact le_trans (main σ τ h') (le_abs_self _)
  · rw [abs_sub_comm]
    exact le_trans (main τ σ h') (le_abs_self _)

/-- Distance of two points which first differ at position `k`. -/
lemma le_abs_of_first_diff {σ τ : ℕ → Fin N} {k} (h : τ ∈ cyl σ k) (hk : τ k ≠ σ k) :
    1 / (4 * ((N : ℝ) + 1) ^ 3) / Q σ k ^ 2 ≤ |pt σ - pt τ| := by
  rw [pt_eq_frac σ k, pt_eq_frac τ k,
    frac_congr (a := dig τ) (b := dig σ) (fun i hi => by simp [dig, h i hi])]
  set s := pt fun i => σ (k + i)
  set t := pt fun i => τ (k + i)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := val_mem_Icc (dig_pos _)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := val_mem_Icc (dig_pos _)
  have hgap : 1 / ((N : ℝ) + 1) ^ 3 ≤ |s - t| := le_abs_pt_sub (by simpa using Ne.symm hk)
  have hq : 0 < Q σ k := Q_pos σ k
  have d1 := den_le (dig_pos σ) k hs.2
  have d2 := den_le (dig_pos σ) k ht.2
  have p1 := den_pos (dig_pos σ) k hs.1
  have p2 := den_pos (dig_pos σ) k ht.1
  rw [abs_frac_sub (dig_pos σ) k hs.1 ht.1]
  have e : 1 / (4 * ((N : ℝ) + 1) ^ 3) / Q σ k ^ 2
      = (1 / ((N : ℝ) + 1) ^ 3) / ((2 * Q σ k) * (2 * Q σ k)) := by
    generalize (N : ℝ) + 1 = M
    ring
  rw [e]
  exact div_le_div₀ (abs_nonneg _) hgap (mul_pos p1 p2)
    (mul_le_mul d1 d2 p2.le (by positivity))

section Dimension

variable [NeZero N] {δ : ℝ}

omit [NeZero N] in
lemma rpow_inv_sq (ω : ℕ → Fin N) (n) (δ : ℝ) : (1 / Q ω n ^ 2) ^ δ = weight δ ω n := by
  unfold weight
  rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (Q_pos _ _).le,
    Real.rpow_mul (Q_pos _ _).le, Real.rpow_two]

lemma hausdorff_range_lt_top (hδ : 0 < δ) (hZ : ∀ n, 1 ≤ Z N δ n ∧ Z N δ n ≤ 4 ^ δ) :
    μH[δ] (Set.range (pt (N := N))) < ⊤ := by
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat
  have h := hausdorffMeasure_le_liminf_sum (X := ℝ) δ (Set.range (pt (N := N))) (l := atTop)
    (fun n : ℕ => ENNReal.ofReal (1 / n)) hr
    (fun n (w : Fin n → Fin N) => pt '' cyl (pad w) n) ?_ ?_
  · refine lt_of_le_of_lt h (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 4 ^ δ)))
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine le_trans hn (le_trans ?_ (ENNReal.ofReal_le_ofReal (hZ n).2))
    unfold Z
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => (weight_pos _ _ _).le]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← rpow_inv_sq, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hδ.le]
    refine ENNReal.rpow_le_rpow (Metric.ediam_le fun x hx y hy => ?_) hδ.le
    obtain ⟨σ, hσ, rfl⟩ := hx
    obtain ⟨τ, hτ, rfl⟩ := hy
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hστ : σ ∈ cyl τ n := fun i hi => (hσ i hi).trans (hτ i hi).symm
    rw [← Q_congr (ω := τ) (σ := pad w) hτ]
    exact abs_pt_sub_le hστ
  · filter_upwards [eventually_ge_atTop 1] with n hn w
    refine Metric.ediam_le fun x hx y hy => ?_
    obtain ⟨σ, hσ, rfl⟩ := hx
    obtain ⟨τ, hτ, rfl⟩ := hy
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hστ : σ ∈ cyl τ n := fun i hi => (hσ i hi).trans (hτ i hi).symm
    refine le_trans (abs_pt_sub_le hστ) ?_
    have h1 : (n : ℝ) ≤ Q τ n := by
      unfold Q
      exact_mod_cast le_qq (dig_pos τ) n
    have h2 := one_le_Q τ n
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · filter_upwards with n x hx
    obtain ⟨σ, rfl⟩ := hx
    refine Set.mem_iUnion.2 ⟨fun i => σ i, σ, fun i hi => ?_, rfl⟩
    simp [pad, hi]

/-- A finite cover of the sequence space by cylinders has total weight at least `4^{-δ}`. -/
lemma one_le_sum_cover (hδ : 0 < δ) (hZ : ∀ n, 1 ≤ Z N δ n ∧ Z N δ n ≤ 4 ^ δ)
    (ω : ℕ → ℕ → Fin N) (k : ℕ → ℕ) (s : Finset ℕ)
    (hcov : ∀ σ : ℕ → Fin N, ∃ n ∈ s, σ ∈ cyl (ω n) (k n)) :
    1 ≤ 4 ^ δ * ∑ n ∈ s, weight δ (ω n) (k n) := by
  classical
  set K := s.sup k with hK
  have piece : ∀ n ∈ s, ∑ w ∈ Finset.univ.filter (fun w : Fin K → Fin N => pad w ∈ cyl (ω n) (k n)),
      weight δ (pad w) K ≤ weight δ (ω n) (k n) * 4 ^ δ := by
    intro n hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k n ≤ K from Finset.le_sup hn)
    clear_value K
    subst hm
    set u : Fin (k n) → Fin N := fun i => ω n i with hu
    have hsub : Finset.univ.filter (fun w : Fin (k n + m) → Fin N => pad w ∈ cyl (ω n) (k n))
        ⊆ Finset.univ.image fun v : Fin m → Fin N => Fin.append u v := by
      intro w hw
      rw [Finset.mem_filter] at hw
      refine Finset.mem_image.2 ⟨fun i => w (Fin.natAdd _ i), Finset.mem_univ _, ?_⟩
      have : u = fun i => w (Fin.castAdd m i) := by
        funext i
        have hi : (i : ℕ) < k n + m := by omega
        have := hw.2 i i.isLt
        simp only [pad, dite_eq_left hi] at this
        exact this.symm
      rw [this]
      exact Fin.append_castAdd_natAdd
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ => (weight_pos _ _ _).le) ?_
    refine le_trans (Finset.sum_image_le_of_nonneg fun _ _ => (weight_pos _ _ _).le) ?_
    have hw : weight δ (pad u) (k n) = weight δ (ω n) (k n) := by
      unfold weight
      rw [Q_congr (ω := pad u) (σ := ω n) fun i hi => by simp [pad, hi, hu]]
    refine le_trans (Finset.sum_le_sum fun v _ => (weight_append hδ.le u v).1) ?_
    rw [← Finset.mul_sum, hw]
    exact mul_le_mul_of_nonneg_left (hZ m).2 (weight_pos _ _ _).le
  have hcover : (Finset.univ : Finset (Fin K → Fin N)) ⊆
      s.biUnion fun n => Finset.univ.filter fun w => pad w ∈ cyl (ω n) (k n) := by
    intro w _
    obtain ⟨n, hn, h⟩ := hcov (pad w)
    exact Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have : Z N δ K ≤ ∑ n ∈ s, weight δ (ω n) (k n) * 4 ^ δ := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcover
      fun _ _ _ => (weight_pos _ _ _).le) ?_
    have hb : ∀ (t : Finset ℕ), ∑ w ∈ t.biUnion (fun n => Finset.univ.filter
          fun w : Fin K → Fin N => pad w ∈ cyl (ω n) (k n)), weight δ (pad w) K
        ≤ ∑ n ∈ t, ∑ w ∈ Finset.univ.filter (fun w : Fin K → Fin N => pad w ∈ cyl (ω n) (k n)),
          weight δ (pad w) K := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        refine le_trans ?_ (add_le_add le_rfl ih)
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (weight_pos _ _ _).le)
    exact le_trans (hb s) (Finset.sum_le_sum piece)
  rw [mul_comm, Finset.sum_mul]
  exact le_trans (hZ K).1 this

lemma hausdorff_range_pos (hδ : 0 < δ) (hZ : ∀ n, 1 ≤ Z N δ n ∧ Z N δ n ≤ 4 ^ δ) :
    0 < μH[δ] (Set.range (pt (N := N))) := by
  set A : ℝ := (4 * ((N : ℝ) + 1) ^ 3) ^ δ with hA
  have hA0 : 0 < A := by positivity
  have h4 : (0 : ℝ) < 4 ^ δ := by positivity
  set e : ℝ := (4 ^ δ)⁻¹ / 2 with he
  have he0 : 0 < e := by positivity
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 (div_pos he0 hA0)) ?_
  rw [hausdorffMeasure_apply]
  refine le_iSup₂_of_le 1 zero_lt_one (le_iInf fun U => le_iInf fun hU => le_iInf fun hd => ?_)
  have hb : ∀ n, Bornology.IsBounded (U n) := fun n =>
    Metric.isBounded_iff_ediam_ne_top.2 (ne_top_of_le_ne_top ENNReal.one_ne_top (hd n))
  set d : ℕ → ℝ := fun n => Metric.diam (U n) ^ δ
  set ε : ℕ → ℝ := fun n => e / 2 / 2 ^ n with hε
  have hcyl : ∀ n, ∃ (ω : ℕ → Fin N) (k : ℕ), pt ⁻¹' U n ⊆ cyl ω k ∧
      weight δ ω k ≤ A * d n + ε n := by
    intro n
    have hε0 : 0 < ε n := by positivity
    have hd0 : 0 ≤ d n := Real.rpow_nonneg Metric.diam_nonneg _
    by_cases h : (pt (N := N) ⁻¹' U n).Subsingleton
    · have : ∃ ω : ℕ → Fin N, pt ⁻¹' U n ⊆ {ω} := by
        rcases h.eq_empty_or_singleton with h | ⟨ω, h⟩
        · exact ⟨fun _ => 0, by simp [h]⟩
        · exact ⟨ω, h.subset⟩
      obtain ⟨ω, hω⟩ := this
      have : Tendsto (fun j : ℕ => ((1 : ℝ) / 4 ^ δ) ^ j) atTop (𝓝 0) := by
        refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
        rw [div_lt_one h4]
        exact Real.one_lt_rpow (by norm_num) hδ
      obtain ⟨j, hj⟩ := (this.eventually (gt_mem_nhds hε0)).exists
      refine ⟨ω, 2 * j, fun σ hσ => ?_, ?_⟩
      · rw [show σ = ω from hω hσ]
        exact self_mem_cyl _ _
      · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hA0.le hd0))
        refine le_trans ?_ hj.le
        have h1 : weight δ ω (2 * j) ≤ ((2 : ℝ) ^ j) ^ (-(2 * δ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_Q ω j _ le_rfl) (by linarith)
        refine le_trans h1 (le_of_eq ?_)
        have h2 : (1 : ℝ) / 4 ^ δ = 2 ^ (-(2 * δ)) := by
          rw [one_div, ← Real.rpow_neg (by norm_num),
            show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), mul_neg]
        rw [h2, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * δ))) j, ← Real.rpow_mul (by norm_num), mul_comm]
    · classical
      rw [Set.not_subsingleton_iff] at h
      obtain ⟨σ, hσ, τ, hτ, hne⟩ := h
      have hex : ∃ k, ∃ σ ∈ pt (N := N) ⁻¹' U n, ∃ τ ∈ pt (N := N) ⁻¹' U n, τ k ≠ σ k := by
        obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
        exact ⟨k, σ, hσ, τ, hτ, Ne.symm hk⟩
      set k := Nat.find hex with hk
      have hagree : ∀ α ∈ pt (N := N) ⁻¹' U n, ∀ β ∈ pt (N := N) ⁻¹' U n, β ∈ cyl α k := by
        intro α hα β hβ i hi
        by_contra hc
        exact Nat.find_min hex hi ⟨α, hα, β, hβ, hc⟩
      obtain ⟨α, hα, β, hβ, hαβ⟩ := Nat.find_spec hex
      rw [← hk] at hαβ
      refine ⟨α, k, hagree α hα, le_trans ?_ (le_add_of_nonneg_right hε0.le)⟩
      have h1 := le_abs_of_first_diff (hagree α hα β hβ) hαβ
      have h2 : |pt α - pt β| ≤ Metric.diam (U n) := by
        rw [← Real.dist_eq]
        exact Metric.dist_le_diam_of_mem (hb n) hα hβ
      have h3 : 1 / Q α k ^ 2 ≤ (4 * ((N : ℝ) + 1) ^ 3) * Metric.diam (U n) := by
        have := le_trans h1 h2
        rw [div_right_comm, div_le_iff₀ (by positivity)] at this
        rwa [mul_comm]
      have h5 := Real.rpow_le_rpow (by positivity) h3 hδ.le
      rwa [rpow_inv_sq, Real.mul_rpow (by positivity) Metric.diam_nonneg] at h5
  choose ω k hsub hw using hcyl
  have hopen : ∀ n, IsOpen (cyl (ω n) (k n)) := fun n => isOpen_cyl _ _
  have hcov : (Set.univ : Set (ℕ → Fin N)) ⊆ ⋃ n, cyl (ω n) (k n) := by
    intro σ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hU (Set.mem_range_self σ))
    exact Set.mem_iUnion.2 ⟨n, hsub n hn⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have h1 := one_le_sum_cover hδ hZ ω k s fun σ => by
    simpa using hs (Set.mem_univ σ)
  have h2 : ∑ n ∈ s, ε n ≤ e := by
    have hsum := summable_geometric_two' e
    refine le_trans (hsum.sum_le_tsum s fun _ _ => by positivity) ?_
    rw [tsum_geometric_two']
  have h3 : e / A ≤ ∑ n ∈ s, d n := by
    have h4' : (4 ^ δ)⁻¹ ≤ ∑ n ∈ s, weight δ (ω n) (k n) := by
      rw [inv_eq_one_div, div_le_iff₀' h4]
      exact h1
    have h5 : ∑ n ∈ s, weight δ (ω n) (k n) ≤ A * ∑ n ∈ s, d n + ∑ n ∈ s, ε n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ => hw n
    have h6 : e = (4 ^ δ)⁻¹ - e := by rw [he]; ring
    rw [div_le_iff₀' hA0]
    linarith
  have hne : ∀ n, 0 < d n → (U n).Nonempty := by
    intro n hn
    rcases (U n).eq_empty_or_nonempty with h | h
    · simp [d, h, Real.zero_rpow hδ.ne'] at hn
    · exact h
  refine le_trans (ENNReal.ofReal_le_ofReal h3) ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.rpow_nonneg Metric.diam_nonneg _]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (ENNReal.sum_le_tsum s)
  rcases (Real.rpow_nonneg (Metric.diam_nonneg (s := U n)) δ).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · refine le_iSup_of_le (hne n h0) (le_of_eq ?_)
    rw [← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hδ.le, Metric.diam,
      ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.1 (hb n))]

end Dimension

lemma lipschitzOnWith_frac (ω : ℕ → Fin N) (m : ℕ) :
    LipschitzOnWith (1 / Q ω m ^ 2).toNNReal (frac (dig ω) m) (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  have hq : 0 < Q ω m := Q_pos ω m
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
    abs_frac_sub (dig_pos ω) m hs.1 ht.1, one_div_mul_eq_div, sq]
  exact div_le_div₀ (abs_nonneg _) le_rfl (mul_pos hq hq)
    (mul_le_mul (qq_le_den hs.1) (qq_le_den ht.1) hq.le (le_trans hq.le (qq_le_den hs.1)))

lemma hausdorff_image_frac_le (ω : ℕ → Fin N) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {A : Set ℝ}
    (hA : A ⊆ Set.Icc 0 1) :
    μH[δ] (frac (dig ω) m '' A) ≤ ENNReal.ofReal ((1 / Q ω m ^ 2) ^ δ) * μH[δ] A := by
  have h := ((lipschitzOnWith_frac ω m).mono hA).hausdorffMeasure_image_le hδ
  rwa [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hδ]

lemma le_hausdorff_image_frac (ω : ℕ → Fin N) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {A : Set ℝ}
    (hA : A ⊆ Set.Icc 0 1) :
    μH[δ] A ≤ ENNReal.ofReal ((4 * Q ω m ^ 2) ^ δ) * μH[δ] (frac (dig ω) m '' A) := by
  have hq : 0 < Q ω m := Q_pos ω m
  have low : ∀ s ∈ A, ∀ t ∈ A, |s - t| ≤ 4 * Q ω m ^ 2 * |frac (dig ω) m s - frac (dig ω) m t| := by
    intro s hs t ht
    have hs' := hA hs
    have ht' := hA ht
    have p1 := den_pos (dig_pos ω) m hs'.1
    have p2 := den_pos (dig_pos ω) m ht'.1
    have h1 : den (dig ω) m s * den (dig ω) m t ≤ 4 * Q ω m ^ 2 := by
      have := mul_le_mul (den_le (dig_pos ω) m hs'.2) (den_le (dig_pos ω) m ht'.2) p2.le
        (by positivity)
      refine le_trans this (le_of_eq ?_)
      unfold Q
      ring
    rw [abs_frac_sub (dig_pos ω) m hs'.1 ht'.1, ← mul_div_assoc, le_div_iff₀ (mul_pos p1 p2),
      mul_comm (4 * Q ω m ^ 2)]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have inj : Set.InjOn (frac (dig ω) m) A := by
    intro s hs t ht h
    have := low s hs t ht
    rw [h, sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  set g := Function.invFunOn (frac (dig ω) m) A
  have hg : LipschitzOnWith (4 * Q ω m ^ 2).toNNReal g (frac (dig ω) m '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
      show g (frac (dig ω) m s) = s from inj.leftInvOn_invFunOn hs,
      show g (frac (dig ω) m t) = t from inj.leftInvOn_invFunOn ht]
    exact low s hs t ht
  have h := hg.hausdorffMeasure_image_le hδ
  rw [show g '' (frac (dig ω) m '' A) = A from inj.leftInvOn_invFunOn.image_image] at h
  rwa [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hδ]

lemma range_pt_subset : Set.range (pt (N := N)) ⊆ Set.Icc 0 1 := by
  rintro _ ⟨ω, rfl⟩
  exact val_mem_Icc (dig_pos ω)

/-- **Regularity of `F_N`.** In its Hausdorff dimension `δ` the set `F_N` has positive finite
measure, and every `k`-letter extension of a cylinder keeps a fixed proportion of its
measure. -/
theorem digitSet_regular (hN : 2 ≤ N) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ dimH (digitSet N) = ENNReal.ofReal δ ∧
      0 < μH[δ] (digitSet N) ∧ μH[δ] (digitSet N) < ⊤ ∧
      ∃ η : ℝ, 0 < η ∧ ∀ (ω : ℕ → Fin N) (m : ℕ),
        ENNReal.ofReal η * μH[δ] (pt '' cyl ω m) ≤ μH[δ] (pt '' cyl ω (m + k)) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨δ, hδ, hZ⟩ := exists_dimension (N := N) hN
  have hpos := hausdorff_range_pos hδ hZ
  have hfin := hausdorff_range_lt_top hδ hZ
  rw [← range_pt]
  refine ⟨δ, hδ, ?_, hpos, hfin, ?_⟩
  · have h1 : (μH[(δ.toNNReal : ℝ)] : Measure ℝ) = μH[δ] := by
      rw [Real.coe_toNNReal _ hδ.le]
    exact dimH_of_hausdorffMeasure_ne_zero_ne_top (d := δ.toNNReal)
      (by rw [h1]; exact hpos.ne') (by rw [h1]; exact hfin.ne)
  set B : ℝ := (4 * (((N : ℝ) + 1) ^ k) ^ 2) ^ δ with hB
  have hB0 : 0 < B := by positivity
  refine ⟨(B * 4 ^ δ)⁻¹, by positivity, fun ω m => ?_⟩
  set F := Set.range (pt (N := N))
  have hF : F ⊆ Set.Icc 0 1 := range_pt_subset
  set τ : ℕ → Fin N := fun i => ω (m + i)
  have hsplit : pt '' cyl ω (m + k) = frac (dig ω) m '' (frac (dig τ) k '' F) := by
    rw [image_pt_cyl, Set.image_image]
    refine Set.image_congr fun t ht => ?_
    exact (frac_add (dig_pos ω) m k (hF ht).1).1
  have hsub : frac (dig τ) k '' F ⊆ Set.Icc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact frac_mem (dig_pos τ) k (hF ht)
  have h1 : μH[δ] F ≤ ENNReal.ofReal B * μH[δ] (frac (dig τ) k '' F) := by
    refine le_trans (le_hausdorff_image_frac τ k hδ.le hF) (mul_le_mul_left ?_ _)
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hδ.le)
    have := Q_le_pow τ k
    have := Q_pos τ k
    gcongr
  have h2 : μH[δ] (frac (dig τ) k '' F) ≤ ENNReal.ofReal ((4 * Q ω m ^ 2) ^ δ)
      * μH[δ] (pt '' cyl ω (m + k)) := by
    rw [hsplit]
    exact le_hausdorff_image_frac ω m hδ.le hsub
  have h3 : μH[δ] (pt '' cyl ω m) ≤ ENNReal.ofReal ((1 / Q ω m ^ 2) ^ δ) * μH[δ] F := by
    rw [image_pt_cyl]
    exact hausdorff_image_frac_le ω m hδ.le hF
  have hq : 0 < Q ω m := Q_pos ω m
  have hconst : ENNReal.ofReal ((1 / Q ω m ^ 2) ^ δ) * (ENNReal.ofReal B
      * ENNReal.ofReal ((4 * Q ω m ^ 2) ^ δ)) = ENNReal.ofReal (B * 4 ^ δ) := by
    rw [← ENNReal.ofReal_mul hB0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    field_simp
  have key : μH[δ] (pt '' cyl ω m)
      ≤ ENNReal.ofReal (B * 4 ^ δ) * μH[δ] (pt '' cyl ω (m + k)) := by
    refine le_trans h3 ?_
    rw [← hconst, mul_assoc, mul_assoc]
    exact mul_le_mul_right (le_trans h1 (mul_le_mul_right h2 _)) _
  have h4 : (0 : ℝ) < 4 ^ δ := by positivity
  calc ENNReal.ofReal (B * 4 ^ δ)⁻¹ * μH[δ] (pt '' cyl ω m)
      ≤ ENNReal.ofReal (B * 4 ^ δ)⁻¹
          * (ENNReal.ofReal (B * 4 ^ δ) * μH[δ] (pt '' cyl ω (m + k))) :=
        mul_le_mul_right key _
    _ = μH[δ] (pt '' cyl ω (m + k)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (mul_pos hB0 h4).ne', ENNReal.ofReal_one, one_mul]

end SimmonsWeissHausdorff
