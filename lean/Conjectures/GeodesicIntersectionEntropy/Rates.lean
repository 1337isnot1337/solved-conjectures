import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Exponential rates under a quadratic bound

The rates `h⁺` and `h⁻` of a counting function `A(L, K)`, their scaling, and the deduction of the
two limit formulas of `ENTROPY.md` from an upper and a lower bound.
-/

open Filter Topology

namespace GeodesicIntersectionEntropy

/-- `log A(L, εL²) / L`. -/
noncomputable def logRate (A : ℝ → ℝ → ℕ) (ε L : ℝ) : ℝ := Real.log (A L (ε * L ^ 2)) / L

/-- The upper exponential rate `h⁺`. -/
noncomputable def rateSup (A : ℝ → ℝ → ℕ) (ε : ℝ) : ℝ := limsup (logRate A ε) atTop

/-- The lower exponential rate `h⁻`. -/
noncomputable def rateInf (A : ℝ → ℝ → ℕ) (ε : ℝ) : ℝ := liminf (logRate A ε) atTop

/-- The conjectured rate at budget `ε`. -/
noncomputable def sharpRate (q ε : ℝ) : ℝ := min 1 (Real.pi * √(2 * q * ε))

variable {A B : ℝ → ℝ → ℕ}

theorem logRate_nonneg (A : ℝ → ℝ → ℕ) (ε : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ logRate A ε L :=
  div_nonneg (Real.log_natCast_nonneg _) hL

theorem eventually_logRate_nonneg (A : ℝ → ℝ → ℕ) (ε : ℝ) : ∀ᶠ L in atTop, 0 ≤ logRate A ε L :=
  (eventually_ge_atTop 0).mono fun _ hL => logRate_nonneg A ε hL

theorem bddBelow_logRate (A : ℝ → ℝ → ℕ) (ε : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (logRate A ε) := ⟨0, eventually_logRate_nonneg A ε⟩

/-- At most exponential growth, for every crossing budget. -/
def ExpBounded (A : ℝ → ℝ → ℕ) : Prop :=
  ∀ ε, IsBoundedUnder (· ≤ ·) atTop (logRate A ε)

/-- A bound `A ≤ D e ^ (vL)` bounds the rate by any number larger than `v`. -/
theorem logRate_le_of_le {D v w ε : ℝ} (hD : 0 < D) (hv : v < w) (h0 : 0 ≤ w)
    (h : ∀ L K, (A L K : ℝ) ≤ D * Real.exp (v * L)) : ∀ᶠ L in atTop, logRate A ε L ≤ w := by
  have hlim : Tendsto (fun L : ℝ => (w - v) * L) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_ge_atTop (Real.log D)] with L hL h1
  rw [logRate, div_le_iff₀ hL]
  rcases Nat.eq_zero_or_pos (A L (ε * L ^ 2)) with h2 | h2
  · rw [h2]; simp; positivity
  · have h3 := Real.log_le_log (Nat.cast_pos.2 h2) (h L (ε * L ^ 2))
    rw [Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    linarith

theorem logRate_mono (h : ∀ L K, A L K ≤ B L K) (ε : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    logRate A ε L ≤ logRate B ε L := by
  unfold logRate
  rcases Nat.eq_zero_or_pos (A L (ε * L ^ 2)) with h2 | h2
  · rw [h2]; simpa [logRate] using logRate_nonneg B ε hL
  · gcongr
    exact h _ _

theorem ExpBounded.mono (h : ∀ L K, A L K ≤ B L K) (hB : ExpBounded B) : ExpBounded A := by
  intro ε
  obtain ⟨b, hb⟩ := hB ε
  refine ⟨b, eventually_map.2 ?_⟩
  filter_upwards [eventually_map.1 hb, eventually_ge_atTop (0 : ℝ)] with L h1 h2
  exact (logRate_mono h ε h2).trans h1

theorem rateInf_le_rateSup (hA : ExpBounded A) (ε : ℝ) : rateInf A ε ≤ rateSup A ε :=
  liminf_le_limsup (hA ε) (bddBelow_logRate A ε)

theorem rateSup_mono (h : ∀ L K, A L K ≤ B L K) (hB : ExpBounded B) (ε : ℝ) :
    rateSup A ε ≤ rateSup B ε :=
  limsup_le_limsup ((eventually_ge_atTop 0).mono fun _ hL => logRate_mono h ε hL)
    (bddBelow_logRate A ε).isCoboundedUnder_le (hB ε)

theorem rateInf_mono (h : ∀ L K, A L K ≤ B L K) (hB : ExpBounded B) (ε : ℝ) :
    rateInf A ε ≤ rateInf B ε :=
  liminf_le_liminf ((eventually_ge_atTop 0).mono fun _ hL => logRate_mono h ε hL)
    (bddBelow_logRate A ε) (hB ε).isCoboundedUnder_ge

/-! ## Scaling -/

section Scaling

variable {ε η : ℝ}

/-- `A(sL, η(sL)²) ≤ A(L, εL²)` for `s = √(ε / η)` and a cumulative length bound. -/
theorem scaling_count (hA : ∀ K, Monotone fun L => A L K) (hε : 0 < ε) (h : ε < η) {L : ℝ}
    (hL : 0 ≤ L) : A (√(ε / η) * L) (η * (√(ε / η) * L) ^ 2) ≤ A L (ε * L ^ 2) := by
  have hη : 0 < η := hε.trans h
  have h1 : η * (√(ε / η) * L) ^ 2 = ε * L ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [h1]
  refine hA _ (mul_le_of_le_one_left hL ?_)
  exact Real.sqrt_le_one.2 ((div_le_one hη).2 h.le)

theorem scaling_logRate (hA : ∀ K, Monotone fun L => A L K) (hε : 0 < ε) (h : ε < η) {L : ℝ}
    (hL : 0 < L) : √(ε / η) * logRate A η (√(ε / η) * L) ≤ logRate A ε L := by
  have hη : 0 < η := hε.trans h
  have hs : 0 < √(ε / η) := Real.sqrt_pos.2 (by positivity)
  have hc := scaling_count hA hε h hL.le
  have h1 : √(ε / η) * logRate A η (√(ε / η) * L) =
      Real.log (A (√(ε / η) * L) (η * (√(ε / η) * L) ^ 2)) / L := by
    unfold logRate; field_simp
  rw [h1, logRate]
  rcases Nat.eq_zero_or_pos (A (√(ε / η) * L) (η * (√(ε / η) * L) ^ 2)) with h2 | h2
  · rw [h2]; simpa [logRate] using logRate_nonneg A ε hL.le
  · gcongr

theorem map_scale_atTop {s : ℝ} (hs : 0 < s) : map (fun L : ℝ => s * L) atTop = atTop :=
  (OrderIso.mulLeft₀ s hs).map_atTop

theorem scaling_rate {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (hb : IsBoundedUnder (· ≤ ·) atTop f)
    (hb' : IsBoundedUnder (· ≥ ·) atTop f) :
    limsup (fun L => s * f (s * L)) atTop = s * limsup f atTop ∧
      liminf (fun L => s * f (s * L)) atTop = s * liminf f atTop := by
  have hm : Monotone fun x : ℝ => s * x := fun _ _ h => by simpa using (by gcongr)
  have hc : Continuous fun x : ℝ => s * x := by fun_prop
  constructor
  · have h1 := hm.map_limsup_of_continuousAt f hc.continuousAt hb hb'.isCoboundedUnder_le
    rw [h1]
    conv_rhs => rw [← map_scale_atTop hs]
    rfl
  · have h1 := hm.map_liminf_of_continuousAt f hc.continuousAt hb.isCoboundedUnder_ge hb'
    rw [h1]
    conv_rhs => rw [← map_scale_atTop hs]
    rfl

/-- The note on existence: both `h⁺(ε) / √ε` and `h⁻(ε) / √ε` are nonincreasing. -/
theorem rate_div_sqrt_antitone (hA : ∀ K, Monotone fun L => A L K) (hb : ExpBounded A) :
    AntitoneOn (fun ε => rateSup A ε / √ε) (Set.Ioi 0) ∧
      AntitoneOn (fun ε => rateInf A ε / √ε) (Set.Ioi 0) := by
  have key : ∀ ε η : ℝ, 0 < ε → ε < η →
      √(ε / η) * rateSup A η ≤ rateSup A ε ∧ √(ε / η) * rateInf A η ≤ rateInf A ε := by
    intro ε η hε h
    have hη := hε.trans h
    have hs : 0 < √(ε / η) := Real.sqrt_pos.2 (by positivity)
    obtain ⟨h1, h2⟩ := scaling_rate hs (logRate A η) (hb η) (bddBelow_logRate A η)
    have hev : ∀ᶠ L in atTop, √(ε / η) * logRate A η (√(ε / η) * L) ≤ logRate A ε L :=
      (eventually_gt_atTop 0).mono fun L hL => scaling_logRate hA hε h hL
    have hlow : IsBoundedUnder (· ≥ ·) atTop
        fun L => √(ε / η) * logRate A η (√(ε / η) * L) := by
      refine ⟨0, eventually_map.2 ?_⟩
      filter_upwards [eventually_ge_atTop 0] with L hL
      exact mul_nonneg hs.le (logRate_nonneg _ _ (by positivity))
    constructor
    · rw [rateSup, ← h1]
      exact limsup_le_limsup hev hlow.isCoboundedUnder_le (hb ε)
    · rw [rateInf, ← h2]
      exact liminf_le_liminf hev hlow (hb ε).isCoboundedUnder_ge
  have fin : ∀ ε η x y : ℝ, 0 < ε → ε < η → √(ε / η) * y ≤ x → y / √η ≤ x / √ε := by
    intro ε η x y hε h hxy
    have hη := hε.trans h
    have h1 : 0 < √ε := Real.sqrt_pos.2 hε
    have h2 : 0 < √η := Real.sqrt_pos.2 hη
    rw [Real.sqrt_div hε.le] at hxy
    rw [div_le_div_iff₀ h2 h1]
    rw [div_mul_eq_mul_div, div_le_iff₀ h2] at hxy
    linarith
  constructor <;> intro ε hε η _ h <;> rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact fin _ _ _ _ hε h (key ε η hε h).1
  · exact le_rfl
  · exact fin _ _ _ _ hε h (key ε η hε h).2

end Scaling

/-! ## The limit formulas -/

theorem sharpRate_div_sqrt {q : ℝ} (hq : 0 < q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), sharpRate q ε / √ε = Real.pi * √(2 * q) := by
  have hlim : Tendsto (fun ε : ℝ => Real.pi * √(2 * q * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => Real.pi * √(2 * q * ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually_le_const one_pos, self_mem_nhdsWithin] with ε h1 h2
  have h3 : 0 < √ε := Real.sqrt_pos.2 h2
  rw [sharpRate, min_eq_right h1, Real.sqrt_mul (by positivity)]
  field_simp

/-- A counting function between two functions with the sharp upper and small-budget lower rates
satisfies formula (1) of `ENTROPY.md`. -/
theorem small_budget_limit {P N : ℝ → ℝ → ℕ} {q : ℝ} (hq : 0 < q) (hN : ExpBounded N)
    (hPA : ∀ L K, P L K ≤ A L K) (hAN : ∀ L K, A L K ≤ N L K)
    (upper : ∀ ε > 0, rateSup N ε ≤ sharpRate q ε)
    (lower : ∀ c < Real.pi * √(2 * q), ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≤ rateInf P ε / √ε) :
    Tendsto (fun ε => rateInf A ε / √ε) (𝓝[>] 0) (𝓝 (Real.pi * √(2 * q))) ∧
      Tendsto (fun ε => rateSup A ε / √ε) (𝓝[>] 0) (𝓝 (Real.pi * √(2 * q))) := by
  have hA := hN.mono hAN
  have hup : ∀ᶠ ε in 𝓝[>] (0 : ℝ), rateSup A ε / √ε ≤ Real.pi * √(2 * q) := by
    filter_upwards [sharpRate_div_sqrt hq, self_mem_nhdsWithin] with ε h1 h2
    rw [← h1]
    gcongr
    exact (rateSup_mono hAN hN ε).trans (upper ε h2)
  have hmid : ∀ ε, rateInf A ε / √ε ≤ rateSup A ε / √ε := fun ε => by
    gcongr; exact rateInf_le_rateSup hA ε
  have hlow : ∀ c < Real.pi * √(2 * q), ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < rateInf A ε / √ε := by
    intro c hc
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    filter_upwards [lower d hd] with ε h
    refine hcd.trans_le (h.trans ?_)
    gcongr
    exact rateInf_mono hPA hA ε
  constructor
  · refine tendsto_order.2 ⟨hlow, fun c hc => ?_⟩
    filter_upwards [hup] with ε h
    exact ((hmid ε).trans h).trans_lt hc
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [hlow c hc] with ε h
      exact h.trans_le (hmid ε)
    · filter_upwards [hup] with ε h
      exact h.trans_lt hc

/-- Equality of the upper bound for `N` and the lower bound for `P` at a budget `ε` gives an
ordinary limit there, as in formula (2) of `ENTROPY.md`. -/
theorem fixed_budget_limit {P N : ℝ → ℝ → ℕ} {ε r : ℝ} (hN : ExpBounded N)
    (hPA : ∀ L K, P L K ≤ A L K) (hAN : ∀ L K, A L K ≤ N L K)
    (upper : rateSup N ε ≤ r) (lower : r ≤ rateInf P ε) :
    Tendsto (logRate A ε) atTop (𝓝 r) := by
  have hA := hN.mono hAN
  exact tendsto_of_le_liminf_of_limsup_le (lower.trans (rateInf_mono hPA hA ε))
    ((rateSup_mono hAN hN ε).trans upper) (hA ε) (bddBelow_logRate A ε)

end GeodesicIntersectionEntropy
