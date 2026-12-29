import Conjectures.EffectiveSelfSimilarNormality.Transfer
import Conjectures.EffectiveSelfSimilarNormality.Spread
import Conjectures.EffectiveSelfSimilarNormality.Azuma

/-!
# The two walk estimates with explicit parameters

`perio μ b A T u` is the sum of `|F (T b ^ (-v))| ^ 2` over the first `A` nonnegative `v` congruent
to `u` modulo one. Its mean along the letter walk is small if finitely many characteristic values
of a letter are small, or if the letter lengths are close to rational numbers with a common
denominator but not equal to them.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

/-- The periodic majorant of the Fourier terms at the possible overshoots. -/
noncomputable def perio (μ : Measure ℝ) (b : ℝ) (A : ℕ) (T u : ℝ) : ℝ :=
  ∑ i ∈ range A, ‖ft μ (T * b ^ (-(Int.fract u + i)))‖ ^ 2

section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma perio_nonneg (b : ℝ) (A : ℕ) (T u : ℝ) : 0 ≤ perio μ b A T u :=
  sum_nonneg fun _ _ => by positivity

lemma perio_le (b : ℝ) (A : ℕ) (T u : ℝ) : perio μ b A T u ≤ A := by
  refine (sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (norm_ft_le μ _)).trans (by simp)

lemma measurable_perio {b : ℝ} (A : ℕ) (T : ℝ) : Measurable (perio μ b A T) := by
  unfold perio
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((continuous_ft μ).measurable.comp ((measurable_const.pow
    ((measurable_fract.add_const _).neg)).const_mul T)).norm.pow_const 2

/-- **The first walk estimate.** Small characteristic values below the frequency `H`. -/
theorem exists_walk_mixing {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {D : ℝ}
    (hD : ∀ᵐ u ∂μ, |u| ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} {p : Fin m → ℝ} (_ : Weights p) (w : ℝ) (_ : 0 ≤ w)
      (_ : ∀ k, w ≤ p k) (l : Fin m → ℝ) (b : ℝ) (_ : 1 < b) (A : ℕ) (T : ℝ) (_ : 0 < T)
      (L H : ℕ) (_ : 0 < H) (η : ℝ) (_ : 0 ≤ η) (_ : 3 * H * b ^ (A : ℝ) ≤ T * Real.log b)
      (_ : ∀ h : ℕ, 1 ≤ h → h < H → ∃ α β, η ≤ nrm (h * (l β - l α))) (u : ℝ),
      ∫ ω, perio μ b A T (u + len l ω L) ∂codeLaw p ≤
        A * (C * (4 / H * (1 + 2 * (H * Real.exp (-(4 * w * L * η ^ 2)))))
          * (T * Real.log b + 1) ^ (1 - σ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_transfer hσ0 hσ1 hμ hD
  refine ⟨C, hC0, ?_⟩
  intro m p hp w hw0 hw l b hb A T hT L H hH η hη0 hbH hη u
  have h1 := hp.isProbabilityMeasure_code
  have hb0 : 0 < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  set κ := 4 / H * (1 + 2 * (H * Real.exp (-(4 * w * L * η ^ 2)))) with hκ
  have hlm := measurable_len l L
  have hconc : ∀ x, (codeLaw p).real {ω | nrm (u + len l ω L - x) ≤ 1 / (6 * H)} ≤ κ := by
    intro x
    have h2 := measureReal_nrm_le (P := codeLaw p) (X := fun ω => u + len l ω L)
      (hlm.const_add u) hH (ρ := fun _ => Real.exp (-(4 * w * L * η ^ 2)))
      (fun _ => (Real.exp_pos _).le) (fun h h3 h4 => ?_) x
    · refine h2.trans (le_of_eq ?_)
      rw [hκ]; simp
    · obtain ⟨α, β, hαβ⟩ := hη h h3 h4
      have e1 : ∀ ω : Code m, ex (h * (u + len l ω L)) = ex (h * u) * ex (h * len l ω L) :=
        fun ω => by rw [← ex_add]; congr 1; ring
      simp only [e1, integral_const_mul, norm_mul, norm_ex, one_mul]
      refine (norm_integral_ex_len_le hp l h L α β hw0 hw).trans ?_
      rw [Real.exp_le_exp, neg_le_neg_iff]
      gcongr
  have hterm : ∀ i ∈ range A, ∫ ω, ‖ft μ (T * b ^ (-(Int.fract (u + len l ω L) + i)))‖ ^ 2
      ∂codeLaw p ≤ C * κ * (T * Real.log b + 1) ^ (1 - σ) := by
    intro i hi
    have hiA : (i : ℝ) + 1 ≤ A := by exact_mod_cast mem_range.1 hi
    have h2 := hC (codeLaw p) (fun ω => Int.fract (u + len l ω L) + i)
      ((measurable_fract.comp (hlm.const_add u)).add_const _) Set.univ MeasurableSet.univ
      b T i (i + 1) κ (T * Real.log b + 1) hb hT (Nat.cast_nonneg _) (by linarith)
      (fun ω _ => ⟨by linarith [Int.fract_nonneg (u + len l ω L)],
        by linarith [(Int.fract_lt_one (u + len l ω L)).le]⟩) (fun x => ?_)
      (by have : 0 < T * Real.log b := by positivity
          linarith) (by rw [add_sub_cancel_left, one_mul]; linarith)
    · simpa only [setIntegral_univ] using h2
    · set δ := b ^ ((i : ℝ) + 1) / (T * Real.log b)
      have hδ : δ ≤ 1 / (3 * H) := by
        simp only [δ]
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        refine le_trans ?_ hbH
        rw [mul_comm]
        gcongr
        exact hb.le
      refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
        (hconc (x + δ / 2 - i))
      obtain ⟨h3, h4⟩ := hω
      refine (nrm_le _ ⌊u + len l ω L⌋).trans ?_
      have h5 : u + len l ω L - ⌊u + len l ω L⌋ = Int.fract (u + len l ω L) := rfl
      have h6 : 1 / (6 * (H : ℝ)) = 1 / (3 * H) / 2 := by field_simp; norm_num
      rw [h6, abs_le]
      constructor <;> linarith
  unfold perio
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  · refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
    · exact (((continuous_ft μ).measurable.comp ((measurable_const.pow
        (((measurable_fract.comp (hlm.const_add u)).add_const _).neg)).const_mul T)).norm.pow_const
          2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (norm_nonneg _) (norm_ft_le μ _)

/-- **The second walk estimate.** The lengths are `D k + P k / q`. The error sum lies in an interval
of radius `ϱ` up to an event of mass `ε`, and gives mass at most `κ` to intervals of length
`b ^ A / (T log b)`. -/
theorem exists_walk_error {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {D₀ : ℝ}
    (hD₀ : ∀ᵐ u ∂μ, |u| ≤ D₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} {p : Fin m → ℝ} (_ : Weights p) (l D : Fin m → ℝ) (P : Fin m → ℤ)
      (q : ℕ) (_ : 0 < q) (_ : ∀ k, l k = D k + P k / q) (b : ℝ) (_ : 1 < b) (A : ℕ) (T : ℝ)
      (_ : 0 < T) (L : ℕ) (c ϱ ε κ R : ℝ) (_ : 0 ≤ ϱ) (_ : 2 * ϱ < 1)
      (_ : (codeLaw p).real {ω | ϱ < |len D ω L - c|} ≤ ε)
      (_ : ∀ x, (codeLaw p).real {ω | x ≤ len D ω L ∧
        len D ω L ≤ x + b ^ (A : ℝ) / (T * Real.log b)} ≤ κ)
      (_ : 1 ≤ R) (_ : T * (2 * ϱ * Real.log b) ≤ R) (u : ℝ),
      ∫ ω, perio μ b A T (u + len l ω L) ∂codeLaw p ≤
        A * ε + A * (q * (2 * (C * κ * R ^ (1 - σ)))) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_transfer hσ0 hσ1 hμ hD₀
  refine ⟨C, hC0, ?_⟩
  intro m p hp l D P q hq hl b hb A T hT L c ϱ ε κ R hϱ0 hϱ1 hε hκ hR hTR u
  have h1 := hp.isProbabilityMeasure_code
  have hb0 : 0 < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hκ0 : 0 ≤ κ := measureReal_nonneg.trans (hκ 0)
  set Y : Code m → ℝ := fun ω => len D ω L with hY
  have hYm : Measurable Y := measurable_len D L
  have hlm := measurable_len l L
  let φ : ℝ → ℝ := fun y => ‖ft μ (T * b ^ (-y))‖ ^ 2
  have hφm : Measurable φ := ((continuous_ft μ).measurable.comp
    ((measurable_const.pow measurable_neg).const_mul T)).norm.pow_const 2
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => by positivity
  have hφ1 : ∀ y, φ y ≤ 1 := fun y => pow_le_one₀ (norm_nonneg _) (norm_ft_le μ _)
  let G : Set (Code m) := {ω | |Y ω - c| ≤ ϱ}
  have hGm : MeasurableSet G :=
    measurableSet_le (continuous_abs.measurable.comp (hYm.sub_const c)) measurable_const
  -- the shift for the residue `h` and the carry `e`
  let s : ℕ → ℕ → ℝ := fun h e => u + h / q - (⌊u + h / q + c - ϱ⌋ + e : ℤ)
  let E : ℕ → ℕ → Set (Code m) := fun h e =>
    {ω | ω ∈ G ∧ 0 ≤ Y ω + s h e ∧ Y ω + s h e ≤ 1}
  have hEm : ∀ h e, MeasurableSet (E h e) := fun h e =>
    hGm.inter ((measurableSet_le measurable_const (hYm.add_const _)).inter
      (measurableSet_le (hYm.add_const _) measurable_const))
  -- a point of `G` has a residue and a carry
  have hres : ∀ ω ∈ G, ∃ h ∈ range q, ∃ e ∈ range 2, ω ∈ E h e ∧
      Int.fract (u + len l ω L) = Y ω + s h e := by
    intro ω hω
    set K : ℤ := ∑ i ∈ range L, P (ω i)
    have hS : len l ω L = Y ω + K / q := by
      simp only [Y, len, K]
      push_cast
      rw [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hl _
    have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg K hqz)
    have hhq : h < q := by
      have := Int.emod_lt_of_pos K (by exact_mod_cast hq : (0 : ℤ) < q)
      rw [hh] at this; exact_mod_cast this
    have hK : (K : ℝ) / q = h / q + (K / (q : ℤ) : ℤ) := by
      have h3 := Int.emod_add_mul_ediv K q
      rw [hh] at h3
      have h4 : (K : ℝ) = h + q * ((K / (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast h3.symm
      rw [h4]; field_simp
    have hfr : Int.fract (u + len l ω L) = Int.fract (u + h / q + Y ω) := by
      rw [hS, hK, show u + (Y ω + (h / q + ((K / (q : ℤ) : ℤ) : ℝ)))
        = u + h / q + Y ω + ((K / (q : ℤ) : ℤ) : ℝ) by ring, Int.fract_add_intCast]
    set z₀ : ℤ := ⌊u + h / q + c - ϱ⌋ with hz₀
    obtain ⟨h5, h6⟩ := abs_le.1 (show |Y ω - c| ≤ ϱ from hω)
    have h7 : z₀ ≤ ⌊u + h / q + Y ω⌋ := Int.floor_le_floor (by linarith)
    have h8 : ⌊u + h / q + Y ω⌋ ≤ z₀ + 1 := by
      rw [← Int.lt_add_one_iff, Int.floor_lt]
      have := Int.lt_floor_add_one (u + h / q + c - ϱ)
      push_cast; rw [← hz₀] at this; linarith
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h7)
    have he2 : e < 2 := by omega
    have hfl : (⌊u + h / q + Y ω⌋ : ℝ) = ((z₀ + e : ℤ) : ℝ) := by
      have : ⌊u + h / q + Y ω⌋ = z₀ + e := by linarith
      rw [this]
    have h9 : Int.fract (u + len l ω L) = Y ω + s h e := by
      rw [hfr, ← Int.self_sub_floor, hfl]; simp only [s]; ring
    refine ⟨h, mem_range.2 hhq, e, mem_range.2 he2, ⟨hω, ?_, ?_⟩, h9⟩
    · rw [← h9]; exact Int.fract_nonneg _
    · rw [← h9]; exact (Int.fract_lt_one _).le
  -- one residue and one carry
  have hone : ∀ i ∈ range A, ∀ h e, ∫ ω in E h e, φ (Y ω + s h e + i) ∂codeLaw p
      ≤ C * κ * R ^ (1 - σ) := by
    intro i hi h e
    have hiA : (i : ℝ) + 1 ≤ A := by exact_mod_cast mem_range.1 hi
    rcases (E h e).eq_empty_or_nonempty with hem | ⟨ω₀, hω₀⟩
    · rw [hem, setIntegral_empty]
      have : 0 ≤ R ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
      positivity
    have hrange : ∀ ω ∈ E h e, max (i : ℝ) (c - ϱ + s h e + i) ≤ Y ω + s h e + i ∧
        Y ω + s h e + i ≤ min ((i : ℝ) + 1) (c + ϱ + s h e + i) := by
      rintro ω ⟨hω, h2, h3⟩
      obtain ⟨h5, h6⟩ := abs_le.1 (show |Y ω - c| ≤ ϱ from hω)
      exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
    have hlh := (hrange ω₀ hω₀).1.trans (hrange ω₀ hω₀).2
    set lo := max (i : ℝ) (c - ϱ + s h e + i)
    set hi' := min ((i : ℝ) + 1) (c + ϱ + s h e + i)
    have hhi : hi' ≤ A := (min_le_left _ _).trans hiA
    refine hC (codeLaw p) (fun ω => Y ω + s h e + i) ((hYm.add_const _).add_const _) (E h e)
      (hEm h e) b T lo hi' κ R hb hT ((Nat.cast_nonneg i).trans (le_max_left _ _)) hlh hrange
      (fun x => ?_) hR ?_
    · refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (hκ (x - s h e - i))
      obtain ⟨h2, h3⟩ := hω
      refine ⟨by linarith, ?_⟩
      have h4 : b ^ hi' / (T * Real.log b) ≤ b ^ (A : ℝ) / (T * Real.log b) := by
        gcongr
        exact hb.le
      change Y ω ≤ _
      linarith
    · refine le_trans ?_ hTR
      gcongr
      linarith [min_le_right ((i : ℝ) + 1) (c + ϱ + s h e + i),
        le_max_right (i : ℝ) (c - ϱ + s h e + i)]
  -- one term of the sum
  have hterm : ∀ i ∈ range A, ∫ ω, φ (Int.fract (u + len l ω L) + i) ∂codeLaw p
      ≤ ε + q * (2 * (C * κ * R ^ (1 - σ))) := by
    intro i hi
    have hi1 : ∀ h e, Integrable ((E h e).indicator fun ω => φ (Y ω + s h e + i)) (codeLaw p) :=
      fun h e => (Integrable.of_bound (hφm.comp ((hYm.add_const _).add_const _)).aestronglyMeasurable
        1 (ae_of_all _ fun ω => by
          rw [Function.comp_apply, Real.norm_of_nonneg (hφ0 _)]; exact hφ1 _)).indicator (hEm h e)
    have hi2 : Integrable (Gᶜ.indicator fun _ => (1 : ℝ)) (codeLaw p) :=
      (integrable_const _).indicator hGm.compl
    have hpt : ∀ ω, φ (Int.fract (u + len l ω L) + i) ≤ Gᶜ.indicator (fun _ => (1 : ℝ)) ω
        + ∑ h ∈ range q, ∑ e ∈ range 2, (E h e).indicator (fun ω => φ (Y ω + s h e + i)) ω := by
      intro ω
      have h0 : ∀ h e, 0 ≤ (E h e).indicator (fun ω => φ (Y ω + s h e + i)) ω := fun h e =>
        Set.indicator_nonneg (fun _ _ => hφ0 _) ω
      by_cases hω : ω ∈ G
      · obtain ⟨h, hh, e, he, hE, hf⟩ := hres ω hω
        rw [Set.indicator_of_notMem (by simpa using hω), zero_add, hf]
        calc _ = (E h e).indicator (fun ω => φ (Y ω + s h e + i)) ω := by
              rw [Set.indicator_of_mem hE]
          _ ≤ ∑ e ∈ range 2, (E h e).indicator (fun ω => φ (Y ω + s h e + i)) ω :=
              single_le_sum (f := fun e => (E h e).indicator (fun ω => φ (Y ω + s h e + i)) ω)
                (fun e _ => h0 h e) he
          _ ≤ _ := single_le_sum
                (f := fun h => ∑ e ∈ range 2, (E h e).indicator (fun ω => φ (Y ω + s h e + i)) ω)
                (fun h _ => sum_nonneg fun e _ => h0 h e) hh
      · rw [Set.indicator_of_mem (by simpa using hω)]
        have : 0 ≤ ∑ h ∈ range q, ∑ e ∈ range 2,
            (E h e).indicator (fun ω => φ (Y ω + s h e + i)) ω :=
          sum_nonneg fun h _ => sum_nonneg fun e _ => h0 h e
        linarith [hφ1 (Int.fract (u + len l ω L) + i)]
    have hi3 := integrable_finsetSum (μ := codeLaw p) (range q) fun h _ =>
      integrable_finsetSum (range 2) fun e _ => hi1 h e
    calc _ ≤ ∫ ω, (Gᶜ.indicator (fun _ => (1 : ℝ)) ω
        + ∑ h ∈ range q, ∑ e ∈ range 2, (E h e).indicator (fun ω => φ (Y ω + s h e + i)) ω)
          ∂codeLaw p := integral_mono_of_nonneg (ae_of_all _ fun ω => hφ0 _) (hi2.add hi3)
            (ae_of_all _ hpt)
      _ = (codeLaw p).real Gᶜ
          + ∑ h ∈ range q, ∑ e ∈ range 2, ∫ ω in E h e, φ (Y ω + s h e + i) ∂codeLaw p := by
          rw [integral_add hi2 hi3, integral_indicator hGm.compl, setIntegral_const, smul_eq_mul,
            mul_one, integral_finsetSum _ fun h _ => integrable_finsetSum _ fun e _ => hi1 h e]
          congr 1
          refine sum_congr rfl fun h _ => ?_
          rw [integral_finsetSum _ fun e _ => hi1 h e]
          exact sum_congr rfl fun e _ => integral_indicator (hEm h e)
      _ ≤ ε + ∑ _h ∈ range q, ∑ _e ∈ range 2, C * κ * R ^ (1 - σ) := by
          refine add_le_add ((le_of_eq ?_).trans hε)
            (sum_le_sum fun h _ => sum_le_sum fun e _ => hone i hi h e)
          congr 1; ext ω; simp [G, Y]
      _ = _ := by simp
  unfold perio
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  · refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
    · exact (hφm.comp ((measurable_fract.comp (hlm.const_add u)).add_const _)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (norm_nonneg _) (norm_ft_le μ _)

end

variable {m : ℕ} {p : Fin m → ℝ}

/-- Hoeffding's bound for a sum of letter values. -/
lemma measureReal_len_sub_le (hp : Weights p) (D : Fin m → ℝ) {d : ℝ} (hd : 0 < d)
    (hD : ∀ k, |D k| ≤ d) (L : ℕ) {lam : ℝ} (hl : 0 ≤ lam) :
    (codeLaw p).real {ω | lam < |len D ω L - L * ∑ k, p k * D k|}
      ≤ 2 * Real.exp (-(lam ^ 2 / (8 * d ^ 2 * (L + 1)))) := by
  have h1 := hp.isProbabilityMeasure_code
  have h0 := hp.isProbabilityMeasure
  set M := ∑ k, p k * D k with hM
  have hM' : |M| ≤ d := by
    calc |M| ≤ ∑ k, p k * d := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_pos (hp.pos k)]
          exact mul_le_mul_of_nonneg_left (hD k) (hp.pos k).le)
      _ = d := by rw [← sum_mul, hp.sum, one_mul]
  have key : ∀ s : ℝ, |s| = 1 → (codeLaw p).real {ω | lam ≤ ∑ k ∈ range L, s * (D (ω k) - M)}
      ≤ Real.exp (-(lam ^ 2 / (8 * d ^ 2 * (L + 1)))) := by
    intro s hs
    have hXm : ∀ k : ℕ, Measurable fun ω : Code m => s * (D (ω k) - M) := fun k =>
      (((measurable_of_finite D).comp (measurable_pi_apply k)).sub_const M).const_mul s
    have hXb : ∀ (k : ℕ) (ω : Code m), |s * (D (ω k) - M)| ≤ 2 * d := fun k ω => by
      rw [abs_mul, hs, one_mul]; exact (abs_sub _ _).trans (by linarith [hD (ω k)])
    have := code_azuma hp (σ := fun k _ => k) (ρ := fun k _ => k + 1) (fun k => stopping_const _)
      (L := 1) one_pos (fun k j h ω => h) (X := fun k ω => s * (D (ω k) - M))
      (fun k ω ω' h => by simp only; rw [h k (Nat.lt_succ_self k)]) (c := 2 * d) (by positivity) hXb
      (fun k H C hH hHm hH0 hHC => ?_) L hl
    · refine this.trans (le_of_eq ?_)
      rw [Nat.cast_one, one_mul]; congr 2; ring
    · rw [integral_splice hp (stopping_const k) (F := fun ω => H ω * (s * (D (ω k) - M)))
        (hHm.mul (hXm k)).stronglyMeasurable (C := C * (2 * d)) fun ω => ?_]
      · have e1 : ∀ ω ω' : Code m, H (splice ω k ω') * (s * (D (splice ω k ω' k) - M))
            = H ω * (s * (D (ω' 0) - M)) := by
          intro ω ω'
          have h3 := splice_add ω ω' k 0
          rw [add_zero] at h3
          rw [h3, hH.splice ω ω']
        simp only [e1, integral_const_mul]
        have e2 : ∫ ω' : Code m, D (ω' 0) - M ∂codeLaw p = 0 := by
          have e4 := integral_map (μ := codeLaw p) (φ := fun ω' : Code m => ω' 0)
            (measurable_pi_apply 0).aemeasurable (f := fun j => D j - M)
            (measurable_of_finite _).aestronglyMeasurable
          rw [← e4, codeLaw, (measurePreserving_eval_infinitePi (fun _ => letterLaw p) 0).map_eq,
            integral_letterLaw hp]
          simp only [smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul, hp.sum, one_mul, hM, sub_self]
        simp [e2]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hH0 _)]
        exact mul_le_mul (hHC _) (hXb k ω) (abs_nonneg _) ((hH0 ω).trans (hHC ω))
  have hsum : ∀ ω : Code m, ∑ k ∈ range L, (D (ω k) - M) = len D ω L - L * M := by
    intro ω; simp [sum_sub_distrib, len]
  have h2 := key 1 (by simp)
  have h3 := key (-1) (by simp)
  simp only [← mul_sum, hsum] at h2 h3
  calc _ ≤ (codeLaw p).real ({ω | lam ≤ 1 * (len D ω L - L * M)}
        ∪ {ω | lam ≤ -1 * (len D ω L - L * M)}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        rcases lt_abs.1 (show lam < |len D ω L - L * M| from hω) with h | h
        · left; change lam ≤ _; linarith
        · right; change lam ≤ _; linarith
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

end EffectiveSelfSimilarNormality
