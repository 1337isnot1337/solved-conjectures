module

public import Conjectures.PereiraPloskerTrumping.Tauber
public import Conjectures.PereiraPloskerTrumping.Criterion

/-! # Positive multipliers for real generalized Dirichlet series -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace PereiraPloskerTrumping

/-- A real generalized Dirichlet series `∑ aₙ e^{-λₙ s}` with strictly increasing nonnegative
exponents tending to infinity, absolutely convergent at `s = 1` and hence on `Re s ≥ 1`.
Zero coefficients are allowed, so finite exponent lists are included. -/
structure GenDirichlet where
  /-- The coefficients. -/
  coeff : ℕ → ℝ
  /-- The exponents. -/
  expo : ℕ → ℝ
  strictMono : StrictMono expo
  tendsto : Tendsto expo atTop atTop
  nonneg : ∀ n, 0 ≤ expo n
  summable : Summable fun n => |coeff n| * Real.exp (-expo n)

namespace GenDirichlet

variable (Z B : GenDirichlet)

/-- The value at a real argument. -/
noncomputable def eval (s : ℝ) : ℝ := ∑' n, Z.coeff n * Real.exp (-(Z.expo n * s))

/-- The atom `aₙ e^{-λₙ}`. -/
noncomputable def atom (n : ℕ) : ℝ := Z.coeff n * Real.exp (-Z.expo n)

/-- The cumulative sum `U(t) = ∑_{λₙ ≤ t} aₙ e^{-λₙ}`. -/
noncomputable def cumulative (t : ℝ) : ℝ := ∑' n, if Z.expo n ≤ t then Z.atom n else 0

lemma atom_summable : Summable fun n => |Z.atom n| :=
  Z.summable.congr fun n => by rw [atom, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma eval_eq (u : ℝ) : Z.eval (1 + u) = ∑' n, Z.atom n * Real.exp (-(u * Z.expo n)) :=
  tsum_congr fun n => by rw [atom, mul_assoc, ← Real.exp_add]; congr 2; ring

lemma summable_eval {u : ℝ} (hu : 0 ≤ u) :
    Summable fun n => |Z.atom n * Real.exp (-(u * Z.expo n))| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) Z.atom_summable
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.2 (by have := mul_nonneg hu (Z.nonneg n); linarith))

lemma tendsto_eval_one : Tendsto (fun u => Z.eval (1 + u)) (𝓝[>] 0) (𝓝 (Z.eval 1)) := by
  have h : ContinuousOn (fun u : ℝ => ∑' n, Z.atom n * Real.exp (-(u * Z.expo n))) (Ici 0) := by
    refine continuousOn_tsum (u := fun n => |Z.atom n|) (fun n => by fun_prop)
      Z.atom_summable fun n u hu => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.2 (by have := mul_nonneg (mem_Ici.1 hu) (Z.nonneg n); linarith))
  have h1 := (h 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have e : ∀ u, ∑' n, Z.atom n * Real.exp (-(u * Z.expo n)) = Z.eval (1 + u) := fun u =>
    (Z.eval_eq u).symm
  simp only [e] at h1
  simpa using h1

/-- Positive-coefficient multiplier: nonzero, with nonnegative coefficients and positive exponents,
such that `Z B / (s (s - 1))` is completely monotone on `(1, ∞)`. -/
def HasPositiveMultiplier : Prop :=
  ∃ B : GenDirichlet, (∀ n, 0 < B.expo n) ∧ (∀ n, 0 ≤ B.coeff n) ∧ (∃ n, B.coeff n ≠ 0) ∧
    CompletelyMonotone fun s => Z.eval s * B.eval s / (s * (s - 1))

/-- The exponents can be changed at zero coefficients to put a smallest one first. -/
lemma normalize (hne : ∃ n, Z.coeff n ≠ 0) :
    ∃ (lam : ℕ → ℝ) (j₀ : ℕ) (η : ℝ), Z.atom j₀ ≠ 0 ∧ 0 < η ∧
      (∀ j, j ≠ j₀ → lam j₀ + η ≤ lam j) ∧ (∀ j, 0 ≤ lam j) ∧
      ∀ j, Z.atom j = 0 ∨ lam j = Z.expo j := by
  classical
  set j₀ := Nat.find hne
  have h0 : ∀ j < j₀, Z.coeff j = 0 := fun j hj => not_not.1 (Nat.find_min hne hj)
  have hlt : Z.expo j₀ < Z.expo (j₀ + 1) := Z.strictMono (Nat.lt_succ_self _)
  refine ⟨fun n => if n < j₀ then Z.expo j₀ + 1 else Z.expo n, j₀,
    min 1 (Z.expo (j₀ + 1) - Z.expo j₀), mul_ne_zero (Nat.find_spec hne) (Real.exp_pos _).ne',
    lt_min one_pos (sub_pos.2 hlt), fun j hj => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [lt_irrefl, ite_false]
    split_ifs with h
    · linarith [min_le_left 1 (Z.expo (j₀ + 1) - Z.expo j₀)]
    · have h2 : j₀ + 1 ≤ j := by omega
      linarith [min_le_right 1 (Z.expo (j₀ + 1) - Z.expo j₀), Z.strictMono.monotone h2]
  · dsimp only; split_ifs
    · linarith [Z.nonneg j₀]
    · exact Z.nonneg j
  · by_cases h : j < j₀
    · left; rw [atom, h0 j h, zero_mul]
    · right; dsimp only; rw [ite_eq_right h]

variable {Z} in
lemma sum_normalize {lam : ℕ → ℝ} (h : ∀ j, Z.atom j = 0 ∨ lam j = Z.expo j) (φ : ℝ → ℝ) :
    ∑' j, Z.atom j * φ (lam j) = ∑' j, Z.atom j * φ (Z.expo j) :=
  tsum_congr fun j => by rcases h j with h | h <;> simp [h]

lemma eval_ne_zero (hne : ∃ n, Z.coeff n ≠ 0) : ∃ u > 0, Z.eval (1 + u) ≠ 0 := by
  obtain ⟨lam, j₀, η, h1, h2, h3, -, h5⟩ := Z.normalize hne
  obtain ⟨u, hu, h⟩ := exists_ne_zero_of_dominant Z.atom_summable j₀ h1 h2 h3
  refine ⟨u, hu, ?_⟩
  rw [sum_normalize h5 fun l => Real.exp (-u * l)] at h
  rw [eval_eq]
  simpa only [neg_mul] using h

/-! ### Products -/

/-- The atoms of a product, indexed by pairs. -/
noncomputable def pa (p : ℕ × ℕ) : ℝ := B.atom p.1 * Z.atom p.2

/-- The exponents of a product, indexed by pairs. -/
noncomputable def pe (p : ℕ × ℕ) : ℝ := Z.expo p.2 + B.expo p.1

lemma pa_summable : Summable fun p => |pa Z B p| := by
  refine (B.atom_summable.mul_of_nonneg Z.atom_summable (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _)).congr fun p => ?_
  rw [pa, abs_mul]

lemma pe_nonneg (p : ℕ × ℕ) : 0 ≤ pe Z B p := add_nonneg (Z.nonneg _) (B.nonneg _)

lemma product_eval {u : ℝ} (hu : 0 ≤ u) :
    ∑' p, pa Z B p * Real.exp (-(u * pe Z B p)) = Z.eval (1 + u) * B.eval (1 + u) := by
  rw [eval_eq, eval_eq, mul_comm (tsum _)]
  have hs := summable_mul_of_summable_norm
    (f := fun n => B.atom n * Real.exp (-(u * B.expo n)))
    (g := fun n => Z.atom n * Real.exp (-(u * Z.expo n))) (B.summable_eval hu) (Z.summable_eval hu)
  rw [(B.summable_eval hu).of_abs.tsum_mul_tsum (Z.summable_eval hu).of_abs hs]
  refine tsum_congr fun p => ?_
  rw [pa, pe, show -(u * (Z.expo p.2 + B.expo p.1)) = -(u * B.expo p.1) + -(u * Z.expo p.2) by ring,
    Real.exp_add]
  ring

lemma product_hh (t : ℝ) :
    hh (pa Z B) (pe Z B) t = ∑' k, B.atom k * hh Z.atom Z.expo (t - B.expo k) := by
  unfold hh
  rw [(summable_hh (pa_summable Z B) _ t).tsum_prod]
  refine tsum_congr fun n => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  dsimp only [pa, pe]
  rw [mul_assoc, show Z.expo j + B.expo n - t = Z.expo j - (t - B.expo n) by ring]

lemma product_cum (t : ℝ) :
    cum (pa Z B) (pe Z B) t = ∑' k, B.atom k * cum Z.atom Z.expo (t - B.expo k) := by
  unfold cum
  rw [(summable_ite (pa_summable Z B) _).tsum_prod]
  refine tsum_congr fun n => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases h : Z.expo j ≤ t - B.expo n
  · rw [ite_eq_left h, ite_eq_left (by unfold pe; exact le_sub_iff_add_le.1 h), pa]
  · rw [ite_eq_right h, ite_eq_right (by unfold pe; exact fun h' => h (le_sub_iff_add_le.2 h')),
      mul_zero]

lemma product_transform {s : ℝ} (hs : s ∈ Ioi (1 : ℝ)) :
    Z.eval s * B.eval s / (s * (s - 1)) = lap (hh (pa Z B) (pe Z B)) 0 (s - 1) := by
  have hu : 0 < s - 1 := sub_pos.2 hs
  rw [lap_hh (pa_summable Z B) (pe_nonneg Z B) hu, product_eval Z B hu.le,
    show 1 + (s - 1) = s by ring, mul_comm s]

/-! ### Necessity -/

theorem necessity (hne : ∃ n, Z.coeff n ≠ 0) {d : ℝ}
    (hd : Tendsto (fun u => Z.eval (1 + u) / u) (𝓝[>] 0) (𝓝 d)) (h : Z.HasPositiveMultiplier) :
    (∀ s > 1, 0 < Z.eval s) ∧ 0 < d ∧ IntegrableOn Z.cumulative (Ioi 0) := by
  obtain ⟨B, -, hB0, ⟨k₀, hk₀⟩, hcm⟩ := h
  have hβ : ∀ k, 0 ≤ B.atom k := fun k => mul_nonneg (hB0 k) (Real.exp_nonneg _)
  have hβs : Summable B.atom := B.atom_summable.of_abs
  have hBpos : ∀ u : ℝ, 0 ≤ u → 0 < B.eval (1 + u) := fun u hu => by
    rw [eval_eq]
    refine (B.summable_eval hu).of_abs.tsum_pos (fun k => mul_nonneg (hβ k) (Real.exp_nonneg _)) k₀ ?_
    exact mul_pos (mul_pos (lt_of_le_of_ne (hB0 _) hk₀.symm) (Real.exp_pos _)) (Real.exp_pos _)
  set F := hh (pa Z B) (pe Z B) with hF
  have hFc : Continuous F := continuous_hh (pa_summable Z B) _
  have hFb := abs_hh_le (pa_summable Z B) (pe Z B)
  have htr : ∀ s ∈ Ioi (1 : ℝ), Z.eval s * B.eval s / (s * (s - 1)) = lap F 0 (s - 1) :=
    fun s hs => product_transform Z B hs
  have hF0 : ∀ t, 0 ≤ F t := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · exact (hh_eq_zero (pe_nonneg Z B) ht).ge
    · exact nonneg_of_completelyMonotone hFc hFb htr hcm ht
  have hlap : ∀ u > 0, lap F 0 u = Z.eval (1 + u) * B.eval (1 + u) / ((1 + u) * u) := by
    intro u hu
    have := htr (1 + u) (by simp only [mem_Ioi]; linarith)
    rw [add_sub_cancel_left] at this
    exact this.symm
  have hint : ∀ u > 0, IntegrableOn (fun t : ℝ => t ^ 0 * Real.exp (-(u * t)) * F t) (Ioi 0) :=
    fun u hu => lap_integrable hFc.measurable hFb 0 hu
  have hnn : ∀ u t : ℝ, 0 ≤ t ^ 0 * Real.exp (-(u * t)) * F t := fun u t => by
    have := hF0 t; rw [pow_zero]; positivity
  -- the transform is strictly positive
  have hlpos : ∀ u > 0, 0 < lap F 0 u := by
    intro u hu
    refine lt_of_le_of_ne (integral_nonneg fun t => hnn u t) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun t => hnn u t) (hint u hu)).1 h0.symm
    have h2 : F =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [h1] with t ht
      have ht : t ^ 0 * Real.exp (-(u * t)) * F t = 0 := ht
      rw [pow_zero, one_mul] at ht
      exact (mul_eq_zero.1 ht).resolve_left (Real.exp_pos _).ne'
    obtain ⟨v, hv, hvne⟩ := Z.eval_ne_zero hne
    have h3 : lap F 0 v = 0 := by
      unfold lap
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h2] with t ht
      rw [ht]; simp
    rw [hlap v hv, div_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · exact (mul_ne_zero hvne (hBpos v hv.le).ne') h3
    · exact absurd h3 (by positivity)
  have hZpos : ∀ s > 1, 0 < Z.eval s := by
    intro s hs
    have hu : 0 < s - 1 := by linarith
    have h1 := hlpos (s - 1) hu
    have h2 := hBpos (s - 1) hu.le
    rw [hlap _ hu, show 1 + (s - 1) = s by ring] at h1
    rw [show 1 + (s - 1) = s by ring] at h2
    have h3 := (div_pos_iff_of_pos_right (by positivity)).1 h1
    exact pos_of_mul_pos_left h3 h2.le
  -- behaviour at the boundary
  have hlim : Tendsto (fun u => lap F 0 u) (𝓝[>] 0) (𝓝 (d * B.eval 1)) := by
    have h1 : Tendsto (fun u : ℝ => (1 + u)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have : ContinuousAt (fun u : ℝ => (1 + u)⁻¹) 0 := by
        refine ContinuousAt.inv₀ (by fun_prop) (by norm_num)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have h2 := (hd.mul B.tendsto_eval_one).mul h1
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : 0 < u := hu
    rw [hlap u hu]
    field_simp
  have hmono : ∀ u ∈ Ioc (0 : ℝ) 1, lap F 0 1 ≤ lap F 0 u := by
    intro u hu
    refine setIntegral_mono_on (hint 1 one_pos) (hint u hu.1) measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by positivity)) (hF0 t)
    nlinarith [hu.2]
  have hdB : 0 < d * B.eval 1 := by
    refine (hlpos 1 one_pos).trans_le (ge_of_tendsto hlim ?_)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with u hu using hmono u hu
  have hB1 : 0 < B.eval 1 := by simpa using hBpos 0 le_rfl
  have hFi : IntegrableOn F (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) (b := fun T : ℝ => T)
      (d * B.eval 1) 0 (fun T => (hFc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [intervalIntegral.integral_of_le hT]
    simp only [Real.norm_of_nonneg (hF0 _)]
    have h1 : Tendsto (fun u : ℝ => Real.exp (u * T) * lap F 0 u) (𝓝[>] 0)
        (𝓝 (d * B.eval 1)) := by
      have : Continuous fun u : ℝ => Real.exp (u * T) := by fun_prop
      have h2 := ((this.tendsto 0).mono_left nhdsWithin_le_nhds).mul hlim
      simpa using h2
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : 0 < u := hu
    have hi := (hint u hu).const_mul (Real.exp (u * T))
    unfold lap
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_mono_set hi (Eventually.of_forall fun t =>
      mul_nonneg (Real.exp_nonneg _) (hnn u t)) (Eventually.of_forall fun t (ht : t ∈ Ioc 0 T) => ht.1))
    refine setIntegral_mono_on ((hFc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (IntegrableOn.mono_set hi fun t ht => ht.1) measurableSet_Ioc fun t ht => ?_
    rw [pow_zero, one_mul, ← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (hF0 t) (Real.one_le_exp ?_)
    nlinarith [ht.2]
  refine ⟨hZpos, pos_of_mul_pos_left hdB hB1.le, ?_⟩
  have hhi : IntegrableOn (hh Z.atom Z.expo) (Ioi 0) := by
    refine integrable_hh_of_combo Z.atom_summable Z.nonneg hβ hβs B.nonneg ?_ ?_
    · exact hβs.tsum_pos hβ k₀ (mul_pos (lt_of_le_of_ne (hB0 _) hk₀.symm) (Real.exp_pos _))
    · refine hFi.congr (Eventually.of_forall fun t => ?_)
      exact product_hh Z B t
  have := hhi.sub (hh_sub_cum_integrable Z.atom_summable Z.expo).integrableOn
  refine this.congr (Eventually.of_forall fun t => ?_)
  simp [cumulative, cum]

/-! ### Sufficiency -/

/-- A probability vector with prescribed multiplicities on a geometric grid. -/
lemma exists_vector {δ : ℝ} {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hs : Summable fun n => (m n : ℝ) * Real.exp (-(n * δ))) :
    ∃ c : ℕ → ℝ, IsProb c ∧ (∀ i, 0 < c i) ∧ ∀ s : ℝ, 1 ≤ s → powerSum c s =
      ∑' n, (m n : ℝ) *
        Real.exp (-((n * δ + Real.log (∑' n, (m n : ℝ) * Real.exp (-(n * δ)))) * s)) := by
  set M := ∑' n, (m n : ℝ) * Real.exp (-(n * δ)) with hM
  have hM0 : 0 < M := hs.tsum_pos (fun n => by positivity) 0
    (mul_pos (by exact_mod_cast hm 0) (Real.exp_pos _))
  set g : ℕ → ℝ := fun n => Real.exp (-(n * δ + Real.log M)) with hg
  have hg' : ∀ n, (m n : ℝ) * g n = (m n : ℝ) * Real.exp (-(n * δ)) / M := fun n => by
    rw [hg]; dsimp only
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log M), Real.exp_log hM0]; ring
  have hgs : Summable fun n => (m n : ℝ) * g n := by
    simp only [hg']; exact hs.div_const M
  have hgsum : ∑' n, (m n : ℝ) * g n = 1 := by
    simp only [hg']; rw [tsum_div_const, div_self hM0.ne']
  have hinf : Infinite (Σ n, Fin (m n)) :=
    Infinite.of_injective (fun n => (⟨n, ⟨0, hm n⟩⟩ : Σ n, Fin (m n))) fun a b h =>
      congrArg Sigma.fst h
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Σ n, Fin (m n))
  have h1 := sigma_const (m := m) (fun n => (Real.exp_pos _).le : ∀ n, 0 ≤ g n) hgs
  rw [hgsum] at h1
  have hP : IsProb fun i => g (e i).1 := ⟨fun i => (Real.exp_pos _).le, e.hasSum_iff.2 h1⟩
  refine ⟨fun i => g (e i).1, hP, fun i => Real.exp_pos _, fun s hs => ?_⟩
  have h2 : ∀ n, g n ^ s = Real.exp (-((n * δ + Real.log M) * s)) := fun n => by
    rw [hg]; dsimp only; rw [← Real.exp_mul]; congr 1; ring
  have h3 := hP.summable_rpow hs
  have h4 : Summable fun i : Σ n, Fin (m n) => g i.1 ^ s := e.summable_iff.1 h3
  unfold powerSum
  rw [e.tsum_eq (fun i : Σ n, Fin (m n) => g i.1 ^ s),
    h4.tsum_sigma' fun n => (hasSum_fintype _).summable]
  refine tsum_congr fun n => ?_
  simp [h2]

theorem sufficiency (hne : ∃ n, Z.coeff n ≠ 0) {d : ℝ}
    (hd : Tendsto (fun u => Z.eval (1 + u) / u) (𝓝[>] 0) (𝓝 d)) (hpos : ∀ s > 1, 0 < Z.eval s)
    (hd0 : 0 < d) (hint : IntegrableOn Z.cumulative (Ioi 0)) :
    ∃ (B : GenDirichlet) (c : ℕ → ℝ), (∀ n, 0 < B.expo n) ∧ (∀ n, 0 < B.coeff n) ∧
      IsProb c ∧ (∀ i, 0 < c i) ∧ (∀ s, 1 ≤ s → B.eval s = powerSum c s) ∧
      (CompletelyMonotone fun s => Z.eval s * B.eval s / (s - 1)) ∧
      CompletelyMonotone fun s => Z.eval s * B.eval s / (s * (s - 1)) := by
  have hcum : Z.cumulative = cum Z.atom Z.expo := rfl
  have hz : ∀ t < 0, cum Z.atom Z.expo t = 0 := fun t ht => cum_eq_zero (fun j _ => Z.nonneg j) ht
  rw [hcum] at hint
  have hintR : Integrable (cum Z.atom Z.expo) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Ici 0) fun t ht => ?_).1
      ((integrableOn_Ici_iff_integrableOn_Ioi).2 hint)
    by_contra h; exact ht (hz t (by simpa using h))
  have hI : ∫ t, cum Z.atom Z.expo t = d := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0)
      (fun t ht => hz t (by simpa using ht)), integral_Ici_eq_integral_Ioi]
    refine tendsto_nhds_unique (f := fun u : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-u * t) * cum Z.atom Z.expo t) (l := 𝓝[>] 0) ?_ ?_
    · refine tendsto_integral_filter_of_dominated_convergence (fun t => |cum Z.atom Z.expo t|)
        (Eventually.of_forall fun u => ((by fun_prop : Measurable fun t : ℝ => Real.exp (-u * t)).mul
          (measurable_cum Z.atom_summable _)).aestronglyMeasurable) ?_ hint.abs ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2
          (by nlinarith [mem_Ioi.1 hu, mem_Ioi.1 ht]))
      · refine Eventually.of_forall fun t => ?_
        have : Continuous fun u : ℝ => Real.exp (-u * t) * cum Z.atom Z.expo t := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [integral_exp_cum Z.atom_summable Z.nonneg hu, eval_eq]
      simp only [neg_mul]
  obtain ⟨lam, j₀, η, h1, h2, h3, -, h5⟩ := Z.normalize hne
  have hcl : cum Z.atom lam = cum Z.atom Z.expo := by
    funext t
    refine tsum_congr fun j => ?_
    rcases h5 j with h | h <;> simp [h]
  have hg : ∀ u > 0, 0 < ∑' j, Z.atom j * Real.exp (-u * lam j) := fun u hu => by
    rw [sum_normalize h5 fun l => Real.exp (-u * l)]
    have := hpos (1 + u) (by linarith)
    rw [eval_eq] at this
    simpa only [neg_mul] using this
  obtain ⟨δ, hδ, m, hm0, hm, hDs, hD⟩ := exists_multiplier Z.atom_summable j₀
    (dominant_pos Z.atom_summable j₀ h1 h2 h3 hg) h2 h3 hg (by rw [hcl]; exact hintR)
    (by rw [hcl, hI]; exact hd0)
  rw [hcl] at hD
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_vector hm hDs
  set M := ∑' n, (m n : ℝ) * Real.exp (-(n * δ)) with hM
  have hM1 : 1 < M := by
    have h := hDs.sum_le_tsum (Finset.range 2) fun n _ => by positivity
    rw [Finset.sum_range_succ, Finset.sum_range_one, hm0] at h
    have h' : 0 < (m 1 : ℝ) * Real.exp (-((1 : ℕ) * δ)) :=
      mul_pos (by exact_mod_cast hm 1) (Real.exp_pos _)
    simp only [Nat.cast_one, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at h h'
    linarith
  have hM0 : 0 < M := one_pos.trans hM1
  have hlogM : 0 < Real.log M := Real.log_pos hM1
  have hatom : ∀ n : ℕ, (m n : ℝ) * Real.exp (-(n * δ + Real.log M)) =
      (m n : ℝ) * Real.exp (-(n * δ)) / M := fun n => by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log M), Real.exp_log hM0]; ring
  let B : GenDirichlet :=
    { coeff := fun n => m n
      expo := fun n => n * δ + Real.log M
      strictMono := fun a b hab => by
        have : (a : ℝ) < b := by exact_mod_cast hab
        dsimp only; nlinarith
      tendsto := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
      nonneg := fun n => by positivity
      summable := by
        simp only [Nat.abs_cast, hatom]
        exact hDs.div_const M }
  have hBa : ∀ n, B.atom n = (m n : ℝ) * Real.exp (-(n * δ)) / M := hatom
  have hcpos : ∀ t, 0 ≤ cum (pa Z B) (pe Z B) t := by
    intro t
    rw [product_cum]
    have := div_nonneg (hD (t - Real.log M)) hM0.le
    rw [← tsum_div_const] at this
    refine this.trans_eq (tsum_congr fun n => ?_)
    rw [hBa, show t - Real.log M - n * δ = t - B.expo n by change _ = t - (n * δ + Real.log M); ring]
    ring
  refine ⟨B, c, fun n => ?_, fun n => ?_, hc1, hc2, fun s hs => (hc3 s hs).symm, ?_, ?_⟩
  · change 0 < (n : ℝ) * δ + Real.log M
    positivity
  · change 0 < ((m n : ℕ) : ℝ)
    exact_mod_cast hm n
  · refine completelyMonotone_lap (measurable_cum (pa_summable Z B) (pe Z B))
      (abs_cum_le (pa_summable Z B) (pe Z B)) hcpos fun s hs => ?_
    have hu : 0 < s - 1 := sub_pos.2 hs
    have h := integral_exp_cum (pa_summable Z B) (pe_nonneg Z B) hu
    simp only [neg_mul] at h
    rw [product_eval Z B hu.le, show 1 + (s - 1) = s by ring] at h
    rw [← h, lap]
    simp only [pow_zero, one_mul]
  · exact completelyMonotone_lap (continuous_hh (pa_summable Z B) (pe Z B)).measurable
      (abs_hh_le (pa_summable Z B) (pe Z B)) (hh_nonneg (pa_summable Z B) _ hcpos)
      fun s hs => product_transform Z B hs

/-- **The boundary criterion.**  Let `Z` be a nonzero real generalized Dirichlet series with
`Z(1) = 0` and finite right derivative `d` at `1`.  A positive multiplier exists if and only if
`Z(s) > 0` for `s > 1`, `d > 0`, and the cumulative sum is absolutely integrable. -/
theorem hasPositiveMultiplier_iff (hne : ∃ n, Z.coeff n ≠ 0) {d : ℝ}
    (hd : Tendsto (fun u => (Z.eval (1 + u) - Z.eval 1) / u) (𝓝[>] 0) (𝓝 d)) (h1 : Z.eval 1 = 0) :
    Z.HasPositiveMultiplier ↔
      (∀ s : ℝ, 1 < s → 0 < Z.eval s) ∧ 0 < d ∧ IntegrableOn Z.cumulative (Ioi 0) := by
  simp only [h1, sub_zero] at hd
  constructor
  · exact Z.necessity hne hd
  · rintro ⟨h2, h3, h4⟩
    obtain ⟨B, c, b1, b2, -, -, -, -, b3⟩ := Z.sufficiency hne hd h2 h3 h4
    exact ⟨B, b1, fun n => (b2 n).le, ⟨0, (b2 0).ne'⟩, b3⟩

end GenDirichlet

end PereiraPloskerTrumping
