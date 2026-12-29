import Conjectures.EffectiveSelfSimilarNormality.Radical
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The rate function
-/

open Filter Topology Finset

namespace EffectiveSelfSimilarNormality

variable {m : ℕ}

/-- The numbers `q` for which all `q a i` are within `q B ^ (-N ^ (1/4))` of the integers. -/
def closeSet (B : ℕ) (a : Fin m → ℝ) (N : ℕ) : Set ℕ :=
  {q | 1 ≤ q ∧ ∀ i, nrm (q * a i) < q * (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ))}

/-- `qStar B a N` is the least denominator of a simultaneous approximation of the numbers `a i` with
error below `B ^ (-N ^ (1/4))`. -/
noncomputable def qStar (B : ℕ) (a : Fin m → ℝ) (N : ℕ) : ℕ := sInf (closeSet B a N)

/-- The rate function
`max ⌊c₀ log log N⌋ (min ⌊N ^ (σ / 1000)⌋ (qStar B a N - 1))`. -/
noncomputable def rate (c₀ σ : ℝ) (B : ℕ) (a : Fin m → ℝ) (N : ℕ) : ℕ :=
  max ⌊c₀ * Real.log (Real.log N)⌋₊ (min ⌊(N : ℝ) ^ (σ / 1000)⌋₊ (qStar B a N - 1))

lemma closeSet_nonempty {B : ℕ} (hB : 2 ≤ B) (a : Fin m → ℝ) (N : ℕ) : (closeSet B a N).Nonempty := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  set e := (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ))
  have he : 0 < e := Real.rpow_pos_of_pos hB0 _
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / e)
  have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / e).trans hn
  refine ⟨n, by exact_mod_cast hn0, fun i => (nrm_le_half _).trans_lt ?_⟩
  rw [div_lt_iff₀ he] at hn
  linarith

lemma qStar_mem {B : ℕ} (hB : 2 ≤ B) (a : Fin m → ℝ) (N : ℕ) : qStar B a N ∈ closeSet B a N :=
  Nat.sInf_mem (closeSet_nonempty hB a N)

lemma one_le_qStar {B : ℕ} (hB : 2 ≤ B) (a : Fin m → ℝ) (N : ℕ) : 1 ≤ qStar B a N :=
  (qStar_mem hB a N).1

/-- Below `qStar` some number is not close to the integers. -/
lemma exists_of_lt_qStar {B : ℕ} {a : Fin m → ℝ} {N q : ℕ} (hq1 : 1 ≤ q) (hq : q < qStar B a N) :
    ∃ i, q * (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ)) ≤ nrm (q * a i) := by
  have h := Nat.notMem_of_lt_sInf hq
  by_contra hc
  push Not at hc
  exact h ⟨hq1, hc⟩

lemma loglog_le_rate (c₀ σ : ℝ) (B : ℕ) (a : Fin m → ℝ) (N : ℕ) :
    ⌊c₀ * Real.log (Real.log N)⌋₊ ≤ rate c₀ σ B a N := le_max_left _ _

lemma rate_le_of_qStar_le {c₀ σ : ℝ} {B : ℕ} (hB : 2 ≤ B) {a : Fin m → ℝ} {N : ℕ}
    (h : qStar B a N ≤ rate c₀ σ B a N) : rate c₀ σ B a N = ⌊c₀ * Real.log (Real.log N)⌋₊ := by
  have h1 := one_le_qStar hB a N
  unfold rate at h ⊢
  refine max_eq_left ?_
  by_contra hc
  rw [max_eq_right (by omega)] at h
  have := min_le_right ⌊(N : ℝ) ^ (σ / 1000)⌋₊ (qStar B a N - 1)
  omega

lemma tendsto_rate {c₀ : ℝ} (hc₀ : 0 < c₀) (σ : ℝ) (B : ℕ) (a : Fin m → ℝ) :
    Tendsto (rate c₀ σ B a) atTop atTop := by
  refine tendsto_atTop_mono (loglog_le_rate c₀ σ B a) (tendsto_nat_floor_atTop.comp ?_)
  exact ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc₀

/-- For large `N` the rate function is at least a constant multiple of `log log N`. -/
lemma eventually_loglog_le_rate {c₀ : ℝ} (hc₀ : 0 < c₀) (σ : ℝ) (B : ℕ) (a : Fin m → ℝ) :
    ∀ᶠ N : ℕ in atTop, c₀ / 2 * Real.log (Real.log N) ≤ rate c₀ σ B a N := by
  filter_upwards [eventually_le_loglog (2 / c₀)] with N hN
  have h1 : (2 : ℝ) ≤ c₀ * Real.log (Real.log N) := by
    rw [div_le_iff₀ hc₀] at hN; linarith
  have h2 : ((⌊c₀ * Real.log (Real.log N)⌋₊ : ℕ) : ℝ) ≤ rate c₀ σ B a N := by
    exact_mod_cast loglog_le_rate c₀ σ B a N
  linarith [Nat.lt_floor_add_one (c₀ * Real.log (Real.log N))]

lemma eventually_loglog_le_rpow (c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, c * Real.log (Real.log N) ≤ (N : ℝ) ^ s := by
  have h1 := ((isLittleO_log_rpow_atTop hs).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show 0 < 1 / (|c| + 1) by positivity)
  filter_upwards [h1, eventually_ge_atTop 3] with N h1 hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_three.le.trans hN3
  simp only [Function.comp] at h1
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h1
  have h3 : Real.log (Real.log N) ≤ Real.log N := Real.log_le_self (by linarith)
  have h4 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg h2
  calc c * Real.log (Real.log N) ≤ (|c| + 1) * Real.log N := by
        have := le_abs_self c
        have := abs_nonneg c
        gcongr
        linarith
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * (N : ℝ) ^ s) := by gcongr
    _ = _ := by field_simp

/-- For large `N` the rate function is at most `N ^ (σ / 1000)`. -/
lemma eventually_rate_le (c₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (B : ℕ) (a : Fin m → ℝ) :
    ∀ᶠ N : ℕ in atTop, (rate c₀ σ B a N : ℝ) ≤ (N : ℝ) ^ (σ / 1000) := by
  filter_upwards [eventually_loglog_le_rpow c₀ (by positivity : 0 < σ / 1000)] with N hN
  have h0 : 0 ≤ (N : ℝ) ^ (σ / 1000) := by positivity
  unfold rate
  rw [Nat.cast_max, Nat.cast_min]
  refine max_le ?_ ((min_le_left _ _).trans (Nat.floor_le h0))
  rcases le_or_gt 0 (c₀ * Real.log (Real.log N)) with h | h
  · exact (Nat.floor_le h).trans hN
  · rw [Nat.floor_of_nonpos h.le, Nat.cast_zero]; exact h0

/-- Every base is a power of a number that is not a perfect power. -/
theorem exists_notPower {b : ℕ} (hb : 2 ≤ b) : ∃ B v, 2 ≤ B ∧ NotPower B ∧ 1 ≤ v ∧ b = B ^ v := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases h : NotPower b
    · exact ⟨b, 1, hb, h, le_rfl, (pow_one b).symm⟩
    · unfold NotPower at h
      push Not at h
      obtain ⟨c, k, hk, hbc⟩ := h
      have hc2 : 2 ≤ c := by
        by_contra hc
        have h1 : c ^ k ≤ 1 := by
          interval_cases c
          · rw [zero_pow (by omega)]; omega
          · simp
        omega
      have hcb : c < b := by
        rw [hbc]
        calc c = c ^ 1 := (pow_one c).symm
          _ < c ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨B, v, hB2, hB, hv, hcv⟩ := ih c hcb hc2
      exact ⟨B, v * k, hB2, hB, Nat.mul_pos hv (by omega), by rw [hbc, hcv, pow_mul]⟩

end EffectiveSelfSimilarNormality
