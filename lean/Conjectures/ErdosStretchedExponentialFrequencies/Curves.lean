import Conjectures.ErdosStretchedExponentialFrequencies.Cell
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The rescaled graphs and their limits

The logarithm and power quotients are extended smoothly through zero.  The two rescaled graphs are
jointly smooth in the abscissa and the parameters, and the limiting graphs satisfy no polynomial
relation to infinite order at the origin.
-/

open Finset Filter Topology
open scoped ContDiff

namespace ErdosStretchedExponentialFrequencies

lemma analyticAt_dslope {f : ℝ → ℝ} {a x : ℝ} (ha : AnalyticAt ℝ f a) (hx : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (dslope f a) x := by
  by_cases h : x = a
  · subst h
    obtain ⟨p, hp⟩ := ha
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have h1 : AnalyticAt ℝ (fun y => (y - a)⁻¹ * (f y - f a)) x :=
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 h)).mul (hx.sub analyticAt_const)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    rw [dslope_of_ne _ hy, slope_def_field, div_eq_inv_mul]

/-- The quotient `log (1 + x) / x`, extended by `1` at zero. -/
noncomputable def logq : ℝ → ℝ := dslope (fun x => Real.log (1 + x)) 0

/-- The quotient `((1 + x) ^ β - 1) / x`, extended by `β` at zero. -/
noncomputable def powq (β : ℝ) : ℝ → ℝ := dslope (fun x => (1 + x) ^ β) 0

lemma mul_logq (x : ℝ) : x * logq x = Real.log (1 + x) := by
  have := sub_smul_dslope (fun x => Real.log (1 + x)) 0 x
  simpa [logq] using this

lemma mul_powq (β x : ℝ) : x * powq β x = (1 + x) ^ β - 1 := by
  have := sub_smul_dslope (fun x : ℝ => (1 + x) ^ β) 0 x
  simpa [powq] using this

lemma logq_zero : logq 0 = 1 := by
  rw [logq, dslope_same]
  have : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + 0)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by simp)
  simpa using this.deriv

lemma powq_zero (β : ℝ) : powq β 0 = β := by
  rw [powq, dslope_same]
  have : HasDerivAt (fun x : ℝ => (1 + x) ^ β) (1 * β * (1 + 0) ^ (β - 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (by simp)
  simpa using this.deriv

lemma logq_analyticAt {x : ℝ} (hx : -1 < x) : AnalyticAt ℝ logq x := by
  have : ∀ y : ℝ, -1 < y → AnalyticAt ℝ (fun x => Real.log (1 + x)) y := fun y hy =>
    (analyticAt_const.add analyticAt_id).log (by simp; linarith)
  exact analyticAt_dslope (this 0 (by norm_num)) (this x hx)

lemma powq_analyticAt (β : ℝ) {x : ℝ} (hx : -1 < x) : AnalyticAt ℝ (powq β) x := by
  have : ∀ y : ℝ, -1 < y → AnalyticAt ℝ (fun x : ℝ => (1 + x) ^ β) y := fun y hy => by
    have h1 : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log (1 + x) * β)) y :=
      (((analyticAt_const.add analyticAt_id).log (by simp; linarith)).mul analyticAt_const).rexp
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds hy] with x hx
    rw [Real.rpow_def_of_pos (by linarith)]
  exact analyticAt_dslope (this 0 (by norm_num)) (this x hx)

lemma logq_pos {x : ℝ} (hx : -1 < x) : 0 < logq x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : Real.log (1 + x) < 0 := Real.log_neg (by linarith) (by linarith)
    rw [← mul_logq] at h1
    exact pos_of_mul_neg_right h1 h.le
  · rw [h, logq_zero]; exact one_pos
  · have h1 : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
    rw [← mul_logq] at h1
    exact pos_of_mul_pos_right h1 h.le

/-! ### The limiting graphs -/

/-- The limiting graphs, `log (1 + σ * s * exp (κ * t)) / s`, extended to `s = 0`. -/
noncomputable def limitGraph (σ κ s t : ℝ) : ℝ :=
  σ * Real.exp (κ * t) * logq (σ * s * Real.exp (κ * t))

lemma eventually_zero_of_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (h : ∀ q, iteratedDeriv q f x = 0) : ∀ᶠ y in 𝓝 x, f y = 0 := by
  have h1 := hf.hasFPowerSeriesAt
  have h2 : (FormalMultilinearSeries.ofScalars ℝ fun n => iteratedDeriv n f x / n.factorial) = 0 := by
    ext n
    simp [h, FormalMultilinearSeries.ofScalars]
  rw [h2] at h1
  exact h1.eventually_eq_zero

/-- A combination of powers of `τ` and a decaying function can vanish only trivially. -/
lemma eq_zero_of_decay (H : ℕ) (a : Mon H → ℝ) (g : ℝ → ℝ) (hg0 : ∀ τ, 0 ≤ τ → g τ ≠ 0)
    (hg : ∀ i k : ℕ, Tendsto (fun τ => τ ^ i * g τ ^ (k + 1)) atTop (𝓝 0))
    (h : ∀ τ, 0 ≤ τ → ∑ m, a m * (τ ^ (m.1 : ℕ) * g τ ^ (m.2 : ℕ)) = 0) : a = 0 := by
  classical
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < H + 1, ∃ i, a (i, ⟨k, hk⟩) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun m => hcon m.2 m.2.2 m.1)
  obtain ⟨hk, i₀, hi₀⟩ := Nat.find_spec hex
  set k₀ := Nat.find hex
  have hmin : ∀ k : Fin (H + 1), (k : ℕ) < k₀ → ∀ i, a (i, k) = 0 := by
    intro k hk i
    by_contra h0
    exact Nat.find_min hex hk ⟨k.2, i, h0⟩
  let P : Polynomial ℝ := ∑ i : Fin (H + 1), Polynomial.monomial (i : ℕ) (a (i, ⟨k₀, hk⟩))
  have hP : ∀ τ, P.eval τ = ∑ i : Fin (H + 1), a (i, ⟨k₀, hk⟩) * τ ^ (i : ℕ) := by
    intro τ
    simp [P, Polynomial.eval_finsetSum]
  have hcoef : P.coeff i₀ = a (i₀, ⟨k₀, hk⟩) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [sum_eq_single i₀]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      exact fun h => absurd (Fin.ext h) hb
    · simp
  let r : ℝ → ℝ := fun τ => ∑ m : Mon H, if k₀ < (m.2 : ℕ) then
      a m * (τ ^ (m.1 : ℕ) * g τ ^ ((m.2 : ℕ) - k₀ - 1 + 1)) else 0
  have hr : Tendsto r atTop (𝓝 0) := by
    have : Tendsto r atTop (𝓝 (∑ m : Mon H, 0)) := by
      refine tendsto_finsetSum _ fun m _ => ?_
      by_cases hm : k₀ < (m.2 : ℕ)
      · simp only [hm, ite_true]
        simpa using (hg m.1 ((m.2 : ℕ) - k₀ - 1)).const_mul (a m)
      · simp only [hm, ite_false]
        exact tendsto_const_nhds
    simpa using this
  have hPr : ∀ τ, 0 ≤ τ → P.eval τ = -r τ := by
    intro τ hτ
    have h1 : g τ ^ k₀ * (P.eval τ + r τ) = 0 := by
      rw [← h τ hτ, hP, mul_add, mul_sum, mul_sum]
      have h2 : ∑ i : Fin (H + 1), g τ ^ k₀ * (a (i, ⟨k₀, hk⟩) * τ ^ (i : ℕ)) =
          ∑ m : Mon H, if (m.2 : ℕ) = k₀ then a m * (τ ^ (m.1 : ℕ) * g τ ^ (m.2 : ℕ)) else 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single (⟨k₀, hk⟩ : Fin (H + 1))]
        · simp only [ite_true]; ring
        · intro b _ hb
          rw [ite_eq_right]
          exact fun h => absurd (Fin.ext h) hb
        · simp
      rw [h2, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      rcases lt_trichotomy (m.2 : ℕ) k₀ with hlt | heq | hgt
      · have h0 := hmin m.2 hlt m.1
        have h0' : a m = 0 := h0
        simp [h0']
      · simp [heq]
      · simp only [hgt, hgt.ne', ite_true, ite_false, zero_add]
        have : g τ ^ (m.2 : ℕ) = g τ ^ k₀ * g τ ^ ((m.2 : ℕ) - k₀ - 1 + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; ring
    have := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (hg0 τ hτ))
    linarith
  have hPt : Tendsto (fun τ => P.eval τ) atTop (𝓝 0) := by
    have := hr.neg
    rw [neg_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with τ hτ using (hPr τ hτ).symm
  have hP0 : P = 0 := Polynomial.leadingCoeff_eq_zero.1 ((Polynomial.tendsto_nhds_iff P).1 hPt).1
  rw [hP0, Polynomial.coeff_zero] at hcoef
  exact hi₀ hcoef.symm

/-- The limiting graphs satisfy no polynomial relation to infinite order at the origin. -/
theorem limitGraph_transcendental {σ κ s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hκ : κ = 1 ∨ κ = -1)
    (hs : 0 ≤ s) (hσs : -1 < σ * s) (H : ℕ) (a : Mon H → ℝ)
    (h : ∀ q : ℕ, iteratedDeriv q
      (fun t => ∑ m, a m * (t ^ (m.1 : ℕ) * limitGraph σ κ s t ^ (m.2 : ℕ))) 0 = 0) : a = 0 := by
  have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> simp [h]
  obtain ⟨ρ, hρ, hdom⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x < ρ, -1 < σ * s * Real.exp x := by
    rcases hσ with rfl | rfl
    · exact ⟨1, one_pos, fun x _ => by have := Real.exp_pos x; nlinarith [mul_nonneg hs this.le]⟩
    · have hc : Tendsto (fun x => -1 * s * Real.exp x) (𝓝 0) (𝓝 (-1 * s * Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).const_mul _
      rw [Real.exp_zero, mul_one] at hc
      obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_const_lt hσs)
      refine ⟨ρ / 2, by positivity, fun x hx => ?_⟩
      have h1 := hb (y := ρ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
      have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx.le) hs
      linarith
  set f : ℝ → ℝ := fun t => ∑ m, a m * (t ^ (m.1 : ℕ) * limitGraph σ κ s t ^ (m.2 : ℕ))
  set V : Set ℝ := {t | κ * t < ρ}
  have hV : Convex ℝ V := by
    have := convex_halfSpace_lt (𝕜 := ℝ) (f := fun t : ℝ => κ * t)
      ⟨fun x y => mul_add _ _ _, fun c x => by simp only [smul_eq_mul]; ring⟩ ρ
    exact this
  have hg : ∀ t ∈ V, AnalyticAt ℝ (limitGraph σ κ s) t := by
    intro t ht
    have he : AnalyticAt ℝ (fun t => Real.exp (κ * t)) t :=
      (analyticAt_const.mul analyticAt_id).rexp
    refine (analyticAt_const.mul he).mul ?_
    exact AnalyticAt.comp (g := logq) (f := fun t => σ * s * Real.exp (κ * t))
      (logq_analyticAt (hdom _ ht)) (analyticAt_const.mul he)
  have hf : AnalyticOnNhd ℝ f V := by
    intro t ht
    refine Finset.analyticAt_fun_sum _ fun m _ => ?_
    exact analyticAt_const.mul ((analyticAt_id.pow _).mul ((hg t ht).pow _))
  have h0V : (0 : ℝ) ∈ V := by simpa [V] using hρ
  have hzero := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV.isPreconnected h0V
    (eventually_zero_of_iteratedDeriv (hf 0 h0V) h)
  -- follow the end where the graph decays
  let b : Mon H → ℝ := fun m => a m * (-κ) ^ (m.1 : ℕ)
  have hb : b = 0 := by
    refine eq_zero_of_decay H b (fun τ => limitGraph σ κ s (-κ * τ)) ?_ ?_ ?_
    · intro τ hτ
      have e : κ * (-κ * τ) = -τ := by linear_combination (-τ) * hκ2
      simp only [limitGraph, e]
      have h1 : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
      exact mul_ne_zero (mul_ne_zero h1 (Real.exp_pos _).ne') (logq_pos (hdom _ (by linarith))).ne'
    · intro i k
      have e : ∀ τ, κ * (-κ * τ) = -τ := fun τ => by linear_combination (-τ) * hκ2
      simp only [limitGraph, e]
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i
      have h2 : Tendsto (fun τ : ℝ => Real.exp (-τ)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      have h3 : Tendsto (fun τ : ℝ => logq (σ * s * Real.exp (-τ))) atTop (𝓝 1) := by
        have h4 := h2.const_mul (σ * s)
        rw [mul_zero] at h4
        have := (logq_analyticAt (x := 0) (by norm_num)).continuousAt.tendsto.comp h4
        rwa [logq_zero] at this
      have := (h1.mul (h2.pow k)).mul ((h3.const_mul σ).pow (k + 1))
      rw [zero_mul, zero_mul] at this
      refine this.congr fun τ => ?_
      ring
    · intro τ hτ
      have hmem : -κ * τ ∈ V := by
        change κ * (-κ * τ) < ρ
        have e : κ * (-κ * τ) = -τ := by linear_combination (-τ) * hκ2
        linarith
      have := hzero hmem
      simp only [f, Pi.zero_apply] at this
      rw [← this]
      refine sum_congr rfl fun m _ => ?_
      simp only [b, mul_pow]
      ring
  funext m
  have := congrFun hb m
  simp only [b, Pi.zero_apply] at this
  have hκ0 : -κ ≠ 0 := by rcases hκ with h | h <;> simp [h]
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hκ0)

/-! ### The rescaled graphs -/

/-- The rescaled increment `((1 + z * t / α) ^ α - 1) / z`, extended to `z = 0`. -/
noncomputable def incr (α t z : ℝ) : ℝ := t / α * powq α (z * t / α)

/-- The rescaled inverse increment `(α / z) * ((1 + z * v) ^ (1 / α) - 1)`, extended to `z = 0`. -/
noncomputable def incrInv (α z v : ℝ) : ℝ := α * v * powq (1 / α) (z * v)

/-- The graph used when the first term of `D + σ * F ℓ` dominates; the parameters are the ratio
`w = F u / D` and the reciprocals `z`, `ζ` of `log (F u)` and `log D`. -/
noncomputable def graphA (α σ : ℝ) (x : ℝ × (ℝ × ℝ × ℝ)) : ℝ :=
  let e := Real.exp (incr α x.1 x.2.2.1)
  σ * e * logq (σ * x.2.1 * e) *
    (α * powq (1 / α) (x.2.2.2 * Real.log (1 + σ * x.2.1 * e)))

/-- The graph used for differences `D` that are smaller than `F u`, measured from the diagonal; the
parameters are the ratio `w = D / F u` and `z = 1 / log (F u)`. -/
noncomputable def graphB (α : ℝ) (x : ℝ × (ℝ × ℝ × ℝ)) : ℝ :=
  let i := incr α x.1 x.2.2.1
  let e := Real.exp (-i)
  (1 + x.2.2.1 * x.1 / α) ^ (1 - α) * (e * logq (x.2.1 * e)) *
    (α * powq (1 / α) (x.2.2.1 / (1 + x.2.2.1 * i) * Real.log (1 + x.2.1 * e)))

lemma incr_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) : incr α t 0 = t := by
  simp [incr, powq_zero, hα]

lemma graphA_limit {α : ℝ} (hα : α ≠ 0) (σ s t : ℝ) :
    graphA α σ (t, (s, 0, 0)) = limitGraph σ 1 s t := by
  simp [graphA, incr_zero hα, powq_zero, limitGraph, hα]

lemma graphB_limit {α : ℝ} (hα : α ≠ 0) (s t : ℝ) :
    graphB α (t, (s, 0, 0)) = limitGraph 1 (-1) s t := by
  simp [graphB, incr_zero hα, powq_zero, limitGraph, hα]

lemma incr_contDiffAt {α : ℝ} (s : ℝ) :
    ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => incr α x.1 x.2.2.1) (0, (s, 0, 0)) := by
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => x.2.2.1 * x.1 / α) (0, (s, 0, 0)) := by
    fun_prop
  have h2 : ContDiffAt ℝ ∞ (powq α) ((0 : ℝ) * 0 / α) :=
    (powq_analyticAt α (by simp)).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => x.1 / α) (0, (s, 0, 0)) := by fun_prop
  exact h3.mul (ContDiffAt.comp (0, (s, 0, 0)) (g := powq α)
    (f := fun x : ℝ × (ℝ × ℝ × ℝ) => x.2.2.1 * x.1 / α) h2 h1)

lemma graphA_contDiffAt {α σ s : ℝ} (hα : α ≠ 0) (hs : -1 < σ * s) :
    ContDiffAt ℝ ∞ (graphA α σ) (0, (s, 0, 0)) := by
  have he := (incr_contDiffAt (α := α) s).exp
  have hx : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) =>
      σ * x.2.1 * Real.exp (incr α x.1 x.2.2.1)) (0, (s, 0, 0)) := by
    have : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => σ * x.2.1) (0, (s, 0, 0)) := by fun_prop
    exact this.mul he
  have hval : σ * s * Real.exp (incr α 0 0) = σ * s := by simp [incr_zero hα]
  have hl : ContDiffAt ℝ ∞ logq (σ * s * Real.exp (incr α 0 0)) :=
    (logq_analyticAt (by rw [hval]; exact hs)).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) =>
      x.2.2.2 * Real.log (1 + σ * x.2.1 * Real.exp (incr α x.1 x.2.2.1))) (0, (s, 0, 0)) := by
    have : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => x.2.2.2) (0, (s, 0, 0)) := by fun_prop
    exact this.mul ((contDiffAt_const.add hx).log (by simp only [hval]; linarith))
  have hp : ContDiffAt ℝ ∞ (powq (1 / α))
      ((0 : ℝ) * Real.log (1 + σ * s * Real.exp (incr α 0 0))) :=
    (powq_analyticAt _ (by simp)).contDiffAt
  exact ((contDiffAt_const.mul he).mul (ContDiffAt.comp (0, (s, 0, 0)) (g := logq) hl hx)).mul
    (contDiffAt_const.mul (ContDiffAt.comp (0, (s, 0, 0)) (g := powq (1 / α)) hp hlog))

lemma graphB_contDiffAt {α s : ℝ} (hα : α ≠ 0) (hs : 0 ≤ s) :
    ContDiffAt ℝ ∞ (graphB α) (0, (s, 0, 0)) := by
  have hi := incr_contDiffAt (α := α) s
  have he := hi.neg.exp
  have hz : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => x.2.2.1) (0, (s, 0, 0)) := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => x.2.1) (0, (s, 0, 0)) := by fun_prop
  have hx := hw.mul he
  have hval : s * Real.exp (-incr α 0 0) = s := by simp [incr_zero hα]
  have hl : ContDiffAt ℝ ∞ logq (s * Real.exp (-incr α 0 0)) :=
    (logq_analyticAt (by rw [hval]; linarith)).contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) =>
      x.2.2.1 / (1 + x.2.2.1 * incr α x.1 x.2.2.1)) (0, (s, 0, 0)) :=
    hz.div (contDiffAt_const.add (hz.mul hi)) (by simp)
  have hlog := hden.mul ((contDiffAt_const (c := (1 : ℝ))).add hx |>.log
    (by simp only [hval]; linarith))
  have hp : ContDiffAt ℝ ∞ (powq (1 / α)) ((0 : ℝ) / (1 + 0 * incr α 0 0) *
      Real.log (1 + s * Real.exp (-incr α 0 0))) :=
    (powq_analyticAt _ (by simp)).contDiffAt
  have hbase : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) =>
      (1 + x.2.2.1 * x.1 / α) ^ (1 - α)) (0, (s, 0, 0)) := by
    refine ContDiffAt.rpow_const_of_ne ?_ (by simp)
    fun_prop
  exact (hbase.mul (he.mul (ContDiffAt.comp (0, (s, 0, 0)) (g := logq) hl hx))).mul
    (contDiffAt_const.mul (ContDiffAt.comp (0, (s, 0, 0)) (g := powq (1 / α)) hp hlog))

/-! ### Exact identities -/

/-- The rescaled increment computes differences of `a * x ^ α`. -/
lemma incr_eq {a α u l : ℝ} (ha : 0 < a) (hα : 0 < α) (hu : 0 < u) (hl : 0 < l) :
    incr α (a * α * u ^ (α - 1) * (l - u)) (1 / (a * u ^ α)) = a * l ^ α - a * u ^ α := by
  have hup : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  have h1 : u ^ (α - 1) = u ^ α / u := by rw [Real.rpow_sub_one hu.ne']
  have h2 : 1 / (a * u ^ α) * (a * α * u ^ (α - 1) * (l - u)) / α = l / u - 1 := by
    rw [h1]; field_simp
  have h3 := mul_powq α (l / u - 1)
  rw [add_sub_cancel, Real.div_rpow hl.le hu.le] at h3
  rw [incr, h2, h1]
  have h4 : a * α * (u ^ α / u) * (l - u) / α = a * u ^ α * (l / u - 1) := by field_simp
  rw [h4, mul_assoc, h3]
  field_simp

/-- The rescaled inverse increment computes differences of the inverse of `a * x ^ α`. -/
lemma incrInv_eq {a α u h : ℝ} (ha : 0 < a) (hα : 0 < α) (hu : 0 < u) (hh : 0 ≤ a * u ^ α + h) :
    incrInv α (1 / (a * u ^ α)) h =
      a * α * u ^ (α - 1) * (((a * u ^ α + h) / a) ^ (1 / α) - u) := by
  have hup : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  have h1 : u ^ (α - 1) = u ^ α / u := by rw [Real.rpow_sub_one hu.ne']
  have h2 : ((a * u ^ α + h) / a) = u ^ α * (1 + 1 / (a * u ^ α) * h) := by field_simp
  have h3 := mul_powq (1 / α) (1 / (a * u ^ α) * h)
  have h5 : 0 ≤ 1 + 1 / (a * u ^ α) * h := by
    have : 1 + 1 / (a * u ^ α) * h = (a * u ^ α + h) / (a * u ^ α) := by field_simp
    rw [this]; positivity
  rw [h2, Real.mul_rpow hup.le h5, ← Real.rpow_mul hu.le, mul_one_div_cancel hα.ne', Real.rpow_one,
    h1]
  have h4 : a * α * (u ^ α / u) * (u * (1 + 1 / (a * u ^ α) * h) ^ (1 / α) - u) =
      a * α * u ^ α * ((1 + 1 / (a * u ^ α) * h) ^ (1 / α) - 1) := by field_simp
  rw [h4, ← h3, incrInv]
  field_simp

end ErdosStretchedExponentialFrequencies
