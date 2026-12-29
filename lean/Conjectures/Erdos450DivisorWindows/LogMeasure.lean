import Conjectures.Erdos450DivisorWindows.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The divisor-log length `L(a)`

* `divisorLogLength_le_card`: `L(a) ≤ τ(a) log 2`;
* `divisorLogLength_mul_le`: inequality (4), `L(uv) ≤ τ(u) L(v)`, without coprimality;
* `sum_le_of_local`: a covering estimate used for the sum over the cofactor `D` in the local
  bound (6). If every point `φ i` lies in an open interval of length `ℓ` inside `V`, then
  `∑ w_i ≤ (2/ℓ) G meas(V)`, where `G` bounds every sum of `w_i` over a window `|φ i - t| ≤ ℓ/2`.
-/

namespace Erdos450DivisorWindows

open MeasureTheory Set

theorem volume_logUnion_le (a : ℕ) :
    volume (logUnion a) ≤ (a.divisors.card : ENNReal) * ENNReal.ofReal (Real.log 2) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [Real.volume_Ico, sub_sub_cancel, Finset.sum_const, nsmul_eq_mul]
  exact le_rfl

theorem volume_logUnion_ne_top (a : ℕ) : volume (logUnion a) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (volume_logUnion_le a)

theorem divisorLogLength_nonneg (a : ℕ) : 0 ≤ divisorLogLength a := ENNReal.toReal_nonneg

theorem divisorLogLength_le_card (a : ℕ) :
    divisorLogLength a ≤ a.divisors.card * Real.log 2 := by
  unfold divisorLogLength
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) (volume_logUnion_le a)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)] at h

theorem logUnion_mul_subset (u v : ℕ) :
    logUnion (u * v) ⊆ ⋃ d ∈ u.divisors, (fun t => t + -Real.log d) ⁻¹' logUnion v := by
  intro t ht
  simp only [logUnion, Set.mem_iUnion] at ht
  obtain ⟨e, he, ht⟩ := ht
  have huv : u * v ≠ 0 := (Nat.mem_divisors.1 he).2
  obtain ⟨d, f, hd, hf, rfl⟩ := Nat.dvd_mul.1 (Nat.mem_divisors.1 he).1
  have hu : u ≠ 0 := left_ne_zero_of_mul huv
  have hv : v ≠ 0 := right_ne_zero_of_mul huv
  have hd0 : d ≠ 0 := fun h => hu (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  have hf0 : f ≠ 0 := fun h => hv (Nat.eq_zero_of_zero_dvd (h ▸ hf))
  simp only [Set.mem_iUnion, Set.mem_preimage, logUnion]
  refine ⟨d, Nat.mem_divisors.2 ⟨hd, hu⟩, f, Nat.mem_divisors.2 ⟨hf, hv⟩, ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hf' : (0 : ℝ) < f := by exact_mod_cast Nat.pos_of_ne_zero hf0
  rw [Nat.cast_mul, Real.log_mul hd'.ne' hf'.ne'] at ht
  simp only [Set.mem_Ico] at ht ⊢
  constructor <;> linarith [ht.1, ht.2]

/-- Inequality (4): `L(uv) ≤ τ(u) L(v)`, with no coprimality assumption. -/
theorem divisorLogLength_mul_le (u v : ℕ) :
    divisorLogLength (u * v) ≤ u.divisors.card * divisorLogLength v := by
  unfold divisorLogLength
  have h1 : volume (logUnion (u * v)) ≤ (u.divisors.card : ENNReal) * volume (logUnion v) := by
    refine (measure_mono (logUnion_mul_subset u v)).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [measure_preimage_add_right, Finset.sum_const, nsmul_eq_mul]
    exact le_rfl
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (volume_logUnion_ne_top v)) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2

/-- The union of the open intervals `(log s - log 2, log s)`, `s ∣ a`. -/
def openLogUnion (a : ℕ) : Set ℝ :=
  ⋃ d ∈ a.divisors, Set.Ioo (Real.log d - Real.log 2) (Real.log d)

theorem openLogUnion_subset (a : ℕ) : openLogUnion a ⊆ logUnion a :=
  Set.biUnion_mono subset_rfl (fun _ _ => Set.Ioo_subset_Ico_self)

theorem volume_openLogUnion_toReal_le (a : ℕ) :
    (volume (openLogUnion a)).toReal ≤ divisorLogLength a :=
  ENNReal.toReal_mono (volume_logUnion_ne_top a) (measure_mono (openLogUnion_subset a))

theorem volume_openLogUnion_ne_top (a : ℕ) : volume (openLogUnion a) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_logUnion_ne_top a) (measure_mono (openLogUnion_subset a))

/-- Half an interval of length `ℓ` around a point of an open interval of length `ℓ`. -/
theorem half_le_volume_inter {α ℓ x : ℝ} (hx : x ∈ Set.Ioo α (α + ℓ))
    {V : Set ℝ} (hV : Set.Ioo α (α + ℓ) ⊆ V) :
    ENNReal.ofReal (ℓ / 2) ≤ volume (V ∩ Set.Icc (x - ℓ / 2) (x + ℓ / 2)) := by
  obtain ⟨h1, h2⟩ := hx
  rcases le_or_gt x (α + ℓ / 2) with h | h
  · have hsub : Set.Ioo x (x + ℓ / 2) ⊆ V ∩ Set.Icc (x - ℓ / 2) (x + ℓ / 2) := by
      intro t ht
      obtain ⟨t1, t2⟩ := ht
      exact ⟨hV ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine le_trans ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]; ring_nf; exact le_rfl
  · have hsub : Set.Ioo (x - ℓ / 2) x ⊆ V ∩ Set.Icc (x - ℓ / 2) (x + ℓ / 2) := by
      intro t ht
      obtain ⟨t1, t2⟩ := ht
      exact ⟨hV ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine le_trans ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]; ring_nf; exact le_rfl

/-- The covering estimate: `∑_{i ∈ S} w_i ≤ (2/ℓ) G meas(V)`. -/
theorem sum_le_of_local {ι : Type*} (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (φ : ι → ℝ) (V : Set ℝ) (hVf : volume V ≠ ⊤) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hloc : ∀ i ∈ S, ∃ α, φ i ∈ Set.Ioo α (α + ℓ) ∧ Set.Ioo α (α + ℓ) ⊆ V)
    {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ t, ∑ i ∈ S.filter (fun i => |φ i - t| ≤ ℓ / 2), w i ≤ G) :
    ∑ i ∈ S, w i ≤ (2 / ℓ) * G * (volume V).toReal := by
  classical
  set J : ι → Set ℝ := fun i => Set.Icc (φ i - ℓ / 2) (φ i + ℓ / 2) with hJ
  have hJm : ∀ i, MeasurableSet (J i) := fun i => measurableSet_Icc
  -- step 1
  have step1 : ∑ i ∈ S, ENNReal.ofReal (w i) * ENNReal.ofReal (ℓ / 2) ≤
      ∑ i ∈ S, ENNReal.ofReal (w i) * volume (V ∩ J i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨α, hα, hαV⟩ := hloc i hi
    gcongr
    exact half_le_volume_inter hα hαV
  -- step 2
  have step2 : ∑ i ∈ S, ENNReal.ofReal (w i) * volume (V ∩ J i) =
      ∫⁻ t in V, ∑ i ∈ S, (J i).indicator (fun _ => ENNReal.ofReal (w i)) t := by
    rw [lintegral_finsetSum _ (fun i _ => (measurable_const.indicator (hJm i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_indicator_const (hJm i), Measure.restrict_apply (hJm i), Set.inter_comm]
  -- step 3
  have step3 : ∀ t, ∑ i ∈ S, (J i).indicator (fun _ => ENNReal.ofReal (w i)) t ≤
      ENNReal.ofReal G := by
    intro t
    have e : ∑ i ∈ S, (J i).indicator (fun _ => ENNReal.ofReal (w i)) t =
        ENNReal.ofReal (∑ i ∈ S.filter (fun i => |φ i - t| ≤ ℓ / 2), w i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hw i (Finset.mem_filter.1 hi).1),
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Set.indicator, hJ, Set.mem_Icc, abs_le]
      congr 1
      apply propext
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [e]
    exact ENNReal.ofReal_le_ofReal (hG t)
  have step4 : ∫⁻ t in V, ∑ i ∈ S, (J i).indicator (fun _ => ENNReal.ofReal (w i)) t ≤
      ENNReal.ofReal G * volume V := by
    calc _ ≤ ∫⁻ _ in V, ENNReal.ofReal G := lintegral_mono (fun t => step3 t)
      _ = _ := setLIntegral_const V _
  have hfin : ENNReal.ofReal G * volume V ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVf
  have key : ENNReal.ofReal ((∑ i ∈ S, w i) * (ℓ / 2)) ≤ ENNReal.ofReal G * volume V := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
      (fun i hi => mul_nonneg (hw i hi) (by positivity))]
    calc _ = ∑ i ∈ S, ENNReal.ofReal (w i) * ENNReal.ofReal (ℓ / 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [ENNReal.ofReal_mul (hw i hi)]
      _ ≤ _ := step1
      _ = _ := step2
      _ ≤ _ := step4
  rw [ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hG0] at key
  have : (2 / ℓ) * G * (volume V).toReal = (G * (volume V).toReal) / (ℓ / 2) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  exact key

end Erdos450DivisorWindows
