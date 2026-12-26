import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# Singular radii of power series with exponential gaps

Formalization of `results/erdos-renyi-singular-radii/PROOF.md`: a negative answer to the question
of Erdős and Rényi (1958) whether every radius is singular for an unbounded series
`∑ c_k z^(n_k)` whose exponents satisfy `liminf (n_k - n_j)^(1/(k-j)) = η > 1`.

In Lean the exponents are `n 1, n 2, ...` with `n 0 = 0`, and the series index `k : ℕ` is zero
based: the term of index `k` is `c k * z ^ n (k + 1)`.

Main statements:

* `theorem_one`: Theorem 1, including both descriptions of the possible singular sets.
* `singularSet_of_nonneg`, `exists_singular`, `isClosed_singular`: the necessary conditions.
* `bounded_factor_all_singular`: Theorem 2, first part. It follows from
  `hadamard_gap_all_singular`, proved here with Riesz products (`lacunary_interval`).
* `theorem_two_envelope`: Theorem 2, second part.
-/

open Filter Set Metric
open scoped Topology ComplexConjugate

namespace ErdosRenyiSingularRadii

/-! ## Definitions -/

/-- Unboundedness in every open sector around the direction `ξ` inside the unit disc. -/
def IsSingularRadius (G : ℂ → ℂ) (ξ : ℂ) : Prop :=
  ‖ξ‖ = 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u - ξ‖ < ε ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ B < ‖G ((r : ℂ) * u)‖

/-- The term `c k * z ^ n (k + 1)` of a series on the exponents `n 1, n 2, ...`. -/
def term (n : ℕ → ℕ) (c : ℕ → ℂ) (k : ℕ) (z : ℂ) : ℂ := c k * z ^ n (k + 1)

/-- The sum of the series, used inside the unit disc. -/
noncomputable def series (n : ℕ → ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k, term n c k z

/-- The part of the closed unit disc at distance at least `δ` from `1`. -/
def Kset (δ : ℝ) : Set ℂ := {z | ‖z‖ ≤ 1 ∧ δ ≤ ‖1 - z‖}

/-! ## Singular radii of arbitrary functions -/

lemma isClosed_singular (G : ℂ → ℂ) : IsClosed {ξ | IsSingularRadius G ξ} := by
  refine isClosed_of_closure_subset fun ξ hξ => ⟨?_, fun ε hε B => ?_⟩
  · have h : closure {ξ | IsSingularRadius G ξ} ⊆ sphere (0 : ℂ) 1 :=
      closure_minimal (fun x hx => by simpa using hx.1) isClosed_sphere
    simpa using h hξ
  · obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hξ (ε / 2) (by linarith)
    obtain ⟨u, hu, hud, hr⟩ := hy.2 (ε / 2) (by linarith) B
    refine ⟨u, hu, ?_, hr⟩
    rw [dist_eq_norm, norm_sub_rev] at hd
    calc ‖u - ξ‖ ≤ ‖u - y‖ + ‖y - ξ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith

/-- A function that is unbounded in the disc has a singular radius. -/
lemma exists_singular (G : ℂ → ℂ)
    (hu : ∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖G z‖) : ∃ ξ, IsSingularRadius G ξ := by
  by_contra hcon
  push Not at hcon
  have hloc : ∀ ξ ∈ sphere (0 : ℂ) 1, ∃ ε > 0, ∃ B : ℝ, ∀ u : ℂ, ‖u‖ = 1 → ‖u - ξ‖ < ε →
      ∀ r : ℝ, 0 < r → r < 1 → ‖G ((r : ℂ) * u)‖ ≤ B := by
    intro ξ hξ
    have h := hcon ξ
    unfold IsSingularRadius at h
    push Not at h
    exact h (by simpa using hξ)
  choose! ε hε B hB using hloc
  obtain ⟨t, ht, hcov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover
    (fun ξ => ball ξ (ε ξ)) (fun ξ hξ => ball_mem_nhds _ (hε ξ hξ))
  obtain ⟨C, hC⟩ := (t.image B).bddAbove
  obtain ⟨z, hz, hzB⟩ := hu (max C ‖G 0‖)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact absurd hzB (not_lt.2 (le_max_right _ _))
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set u : ℂ := z / (‖z‖ : ℂ) with hudef
  have hu1 : ‖u‖ = 1 := by simp [hudef, hr.ne']
  have hzu : (‖z‖ : ℂ) * u = z := by
    rw [hudef, mul_div_cancel₀]
    exact_mod_cast hr.ne'
  have := hcov (show u ∈ sphere (0 : ℂ) 1 by simpa using hu1)
  simp only [mem_iUnion, exists_prop] at this
  obtain ⟨ξ, hξt, huξ⟩ := this
  have h1 := hB ξ (ht ξ hξt) u hu1 (by simpa [dist_eq_norm] using huξ) ‖z‖ hr hz
  rw [hzu] at h1
  have h2 : B ξ ≤ C := hC (by
    simp only [Finset.coe_image, mem_image, Finset.mem_coe]
    exact ⟨ξ, hξt, rfl⟩)
  exact absurd hzB (not_lt.2 ((h1.trans h2).trans (le_max_left _ _)))

/-! ## Series with bounded coefficients -/

lemma norm_term_le {n : ℕ → ℕ} {c : ℕ → ℂ} {A : ℝ} (hn : ∀ k, k ≤ n (k + 1))
    (hc : ∀ k, ‖c k‖ ≤ A) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r ≤ 1) (k : ℕ) :
    ‖term n c k z‖ ≤ A * r ^ k := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  rw [term, norm_mul, norm_pow]
  refine mul_le_mul (hc k) ?_ (by positivity) ((norm_nonneg _).trans (hc k))
  exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_of_le_one hr0 hr (hn k))

lemma summable_norm_term {n : ℕ → ℕ} {c : ℕ → ℂ} {A : ℝ} (hn : ∀ k, k ≤ n (k + 1))
    (hc : ∀ k, ‖c k‖ ≤ A) {z : ℂ} (hz : ‖z‖ < 1) : Summable fun k => ‖term n c k z‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le hn hc le_rfl hz.le)
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left A)

lemma hasSum_series {n : ℕ → ℕ} {c : ℕ → ℂ} {A : ℝ} (hn : ∀ k, k ≤ n (k + 1))
    (hc : ∀ k, ‖c k‖ ≤ A) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => term n c k z) (series n c z) :=
  (summable_norm_term hn hc hz).of_norm.hasSum

lemma analytic_series {n : ℕ → ℕ} {c : ℕ → ℂ} {A : ℝ} (hn : ∀ k, k ≤ n (k + 1))
    (hc : ∀ k, ‖c k‖ ≤ A) : AnalyticOnNhd ℂ (series n c) {z : ℂ | ‖z‖ < 1} := by
  have hset : {z : ℂ | ‖z‖ < 1} = ball (0 : ℂ) 1 := by ext z; simp
  rw [hset]
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
  have hlu : TendstoLocallyUniformlyOn (fun N z => ∑ k ∈ Finset.range N, term n c k z)
      (series n c) atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hKc
    obtain ⟨r, hr1, hr⟩ : ∃ r < (1 : ℝ), ∀ z ∈ K, ‖z‖ ≤ r := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, by simp⟩
      obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x‖, by simpa using hK hx, fun z hz => hmax hz⟩
    rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact tendstoUniformlyOn_empty
    have hr0 : 0 ≤ r := (norm_nonneg x).trans (hr x hx)
    exact tendstoUniformlyOn_tsum_nat ((summable_geometric_of_lt_one hr0 hr1).mul_left A)
      fun k z hz => norm_term_le hn hc (hr z hz) hr1.le k
  refine hlu.differentiableOn (Eventually.of_forall fun N => ?_) isOpen_ball
  unfold term
  fun_prop

/-! ## Positive coefficients: necessary conditions -/

/-- For nonnegative coefficients and an unbounded sum, the singular set is a closed set of
directions on the circle that contains `1` and is invariant under conjugation. -/
theorem singularSet_of_nonneg (n : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → Summable fun k => term n (fun k => (c k : ℂ)) k z)
    (hu : ∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖series n (fun k => (c k : ℂ)) z‖) :
    let S := {ξ | IsSingularRadius (series n fun k => (c k : ℂ)) ξ}
    IsClosed S ∧ S ⊆ sphere 0 1 ∧ (1 : ℂ) ∈ S ∧ ∀ ξ ∈ S, conj ξ ∈ S := by
  intro S
  set F := series n fun k => (c k : ℂ) with hF
  have hconj : ∀ z, F (conj z) = conj (F z) := by
    intro z
    rw [hF]
    unfold series
    rw [Complex.conj_tsum]
    refine tsum_congr fun k => ?_
    simp [term]
  refine ⟨isClosed_singular _, fun x hx => by simpa using hx.1, ?_, ?_⟩
  · refine ⟨norm_one, fun ε hε B => ?_⟩
    obtain ⟨z, hz, hzB⟩ := hu (max B ‖F 0‖)
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact absurd hzB (not_lt.2 (le_max_right _ _))
    refine ⟨1, norm_one, by simpa using hε, ‖z‖, norm_pos_iff.2 hz0, hz, ?_⟩
    rw [mul_one]
    have hr : ‖(‖z‖ : ℂ)‖ < 1 := by simpa using hz
    have hreal : Summable fun k => c k * ‖z‖ ^ n (k + 1) := by
      have := hs _ hr
      unfold term at this
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul] at this
      exact Complex.summable_ofReal.1 this
    have h1 : F (‖z‖ : ℂ) = ((∑' k, c k * ‖z‖ ^ n (k + 1) : ℝ) : ℂ) := by
      rw [hF, Complex.ofReal_tsum]
      exact tsum_congr fun k => by simp [term]
    have hnorm : ∀ k, ‖term n (fun k => (c k : ℂ)) k z‖ = c k * ‖z‖ ^ n (k + 1) := by
      intro k
      simp [term, abs_of_nonneg (hc k)]
    have h2 : ‖F z‖ ≤ ∑' k, c k * ‖z‖ ^ n (k + 1) := by
      refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr hnorm)
      exact hreal.congr fun k => (hnorm k).symm
    change _ < ‖F _‖
    rw [h1, Complex.norm_real, Real.norm_of_nonneg
      (tsum_nonneg fun k => mul_nonneg (hc k) (by positivity))]
    exact ((le_max_left _ _).trans_lt hzB).trans_le h2
  · rintro ξ ⟨hξ, h⟩
    refine ⟨by simpa using hξ, fun ε hε B => ?_⟩
    obtain ⟨u, hu1, hud, r, hr0, hr1, hr⟩ := h ε hε B
    refine ⟨conj u, by simpa using hu1, ?_, r, hr0, hr1, ?_⟩
    · rw [← map_sub]; simpa only [RCLike.norm_conj] using hud
    · have : (r : ℂ) * conj u = conj ((r : ℂ) * u) := by simp
      change _ < ‖F _‖
      change _ < ‖F _‖ at hr
      rw [this, hconj]
      simpa only [RCLike.norm_conj] using hr

/-! ## Lacunary sums on an interval -/

/-- The exponential `t ↦ exp (i m t)`. -/
noncomputable def ex (m : ℤ) (t : ℝ) : ℂ := Complex.exp ((m : ℂ) * t * Complex.I)

lemma norm_ex (m : ℤ) (t : ℝ) : ‖ex m t‖ = 1 := by
  have : (m : ℂ) * t * Complex.I = ((m * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ex, this, Complex.norm_exp_ofReal_mul_I]

lemma ex_add (a b : ℤ) (t : ℝ) : ex (a + b) t = ex a t * ex b t := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring

@[fun_prop]
lemma continuous_ex (m : ℤ) : Continuous (ex m) := by
  unfold ex; fun_prop

lemma integral_ex (m : ℤ) :
    ∫ t in -Real.pi..Real.pi, ex m t = if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [ex, two_mul]
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have he : ∀ t : ℝ, ex m t = Complex.exp ((m : ℂ) * Complex.I * t) := by
      intro t; rw [ex]; congr 1; ring
    simp only [he]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩

/-- The Riesz product `∏ (1 + cos (m j t + θ j))`. -/
noncomputable def riesz {ι : Type*} [Fintype ι] (m : ι → ℕ) (θ : ι → ℝ) (t : ℝ) : ℝ :=
  ∏ j, (1 + Real.cos (m j * t + θ j))

lemma riesz_nonneg {ι : Type*} [Fintype ι] (m : ι → ℕ) (θ : ι → ℝ) (t : ℝ) : 0 ≤ riesz m θ t :=
  Finset.prod_nonneg fun j _ => by linarith [Real.neg_one_le_cos (m j * t + θ j)]

lemma riesz_le {ι : Type*} [Fintype ι] (m : ι → ℕ) (θ : ι → ℝ) (t : ℝ) :
    riesz m θ t ≤ 2 ^ Fintype.card ι := by
  refine (Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ)) (fun j _ => ?_) fun j _ => ?_).trans_eq
    (by simp)
  · linarith [Real.neg_one_le_cos (m j * t + θ j)]
  · linarith [Real.cos_le_one (m j * t + θ j)]

@[fun_prop]
lemma continuous_riesz {ι : Type*} [Fintype ι] (m : ι → ℕ) (θ : ι → ℝ) :
    Continuous (riesz m θ) := by
  unfold riesz; fun_prop

/-- The sign `-1, 0, 1` of a choice in the expansion of a Riesz product. -/
def sg (e : Fin 3) : ℤ := (e : ℤ) - 1

/-- The coefficient of the frequency `sg e` in `1 + cos (x + θ)`. -/
noncomputable def cf (θ : ℝ) (e : Fin 3) : ℂ :=
  (![1 / 2, 1, 1 / 2] e : ℂ) * Complex.exp ((sg e : ℂ) * θ * Complex.I)

/-- The coefficient of one choice of signs in the expansion of a Riesz product. -/
noncomputable def coef {ι : Type*} [Fintype ι] (θ : ι → ℝ) (x : ι → Fin 3) : ℂ :=
  ∏ j, cf (θ j) (x j)

/-- The frequency of one choice of signs. -/
def freq {ι : Type*} [Fintype ι] (m : ι → ℕ) (x : ι → Fin 3) : ℤ := ∑ j, sg (x j) * m j

lemma one_add_cos (m : ℕ) (θ t : ℝ) :
    ((1 + Real.cos (m * t + θ) : ℝ) : ℂ) = ∑ e, cf θ e * ex (sg e * m) t := by
  have h0 : sg 0 = -1 := rfl
  have h1 : sg 1 = 0 := rfl
  have h2 : sg 2 = 1 := rfl
  have e : ∀ e : Fin 3, cf θ e * ex (sg e * m) t
      = (![1 / 2, 1, 1 / 2] e : ℂ) * Complex.exp (((sg e : ℤ) : ℂ) * ((m : ℂ) * t + θ) * Complex.I) := by
    intro e
    rw [cf, ex, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [Fin.sum_univ_three, e, e, e]
  simp only [h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  rw [Complex.cos]
  rw [neg_one_mul, zero_mul, zero_mul, Complex.exp_zero, one_mul]
  ring_nf

lemma riesz_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (θ : ι → ℝ) (t : ℝ) :
    (riesz m θ t : ℂ) = ∑ x : ι → Fin 3, coef θ x * ex (freq m x) t := by
  have hex : ∀ x : ι → Fin 3, ex (freq m x) t = ∏ j, ex (sg (x j) * m j) t := by
    intro x
    unfold ex freq
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  unfold riesz
  rw [Complex.ofReal_prod]
  simp only [one_add_cos]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hex, coef, ← Finset.prod_mul_distrib]

/-- The bump `((1 + cos t) / 2) ^ M`. -/
noncomputable def bump (M : ℕ) (t : ℝ) : ℝ := ((1 + Real.cos t) / 2) ^ M

lemma bump_nonneg (M : ℕ) (t : ℝ) : 0 ≤ bump M t :=
  pow_nonneg (by linarith [Real.neg_one_le_cos t]) _

@[fun_prop]
lemma continuous_bump (M : ℕ) : Continuous (bump M) := by unfold bump; fun_prop

lemma integral_ex_bump {M : ℕ} {a : ℤ} (ha : (M : ℤ) < |a|) :
    ∫ t in -Real.pi..Real.pi, ex a t * (bump M t : ℂ) = 0 := by
  have h : ∀ t : ℝ, ex a t * (bump M t : ℂ) = ∑ y : Fin M → Fin 3,
      (coef (fun _ => 0) y / 2 ^ M) * ex (a + freq (fun _ => 1) y) t := by
    intro t
    have hb : (bump M t : ℂ) = (riesz (ι := Fin M) (fun _ => 1) (fun _ => 0) t : ℂ) / 2 ^ M := by
      simp [bump, riesz, div_pow]
    rw [hb, riesz_expand, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ex_add]; ring
  simp only [h]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun y _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_ex, ite_eq_right, mul_zero]
    have hy : |freq (ι := Fin M) (fun _ => 1) y| ≤ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun j _ => ?_).trans_eq (by simp)
      simp only [sg, Nat.cast_one, mul_one, abs_le]
      omega
    intro h0
    rw [eq_neg_of_add_eq_zero_left h0, abs_neg] at ha
    omega
  · intro y _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma le_integral_bump {M : ℕ} (hM : 1 ≤ M) :
    1 / (M : ℝ) ≤ ∫ t in -Real.pi..Real.pi, bump M t := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set s := Real.sqrt M with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hM'
  have hs2 : s ^ 2 = M := Real.sq_sqrt (by positivity)
  have hsM : s ≤ M := by nlinarith
  have hπ : (1 : ℝ) / s ≤ Real.pi := by
    have : 1 / s ≤ 1 := (div_le_one (by linarith)).2 hs1
    linarith [Real.two_le_pi]
  have h1 : ∫ _ in -(1 / s)..(1 / s), (3 / 4 : ℝ) ≤ ∫ t in -(1 / s)..(1 / s), bump M t := by
    refine intervalIntegral.integral_mono_on ?_ intervalIntegrable_const
      ((continuous_bump M).intervalIntegrable _ _) fun t ht => ?_
    · have : 0 ≤ 1 / s := by positivity
      linarith
    have ht2 : t ^ 2 ≤ (1 / s) ^ 2 := sq_le_sq' ht.1 ht.2
    rw [div_pow, one_pow, hs2] at ht2
    have hMt : (M : ℝ) * t ^ 2 ≤ 1 := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 ht2
    have ht1 : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hc := Real.one_sub_sq_div_two_le_cos (x := t)
    have hb := one_add_mul_le_pow (a := -(t ^ 2 / 4)) (by nlinarith) M
    have hle : 1 + -(t ^ 2 / 4) ≤ (1 + Real.cos t) / 2 := by linarith
    have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + -(t ^ 2 / 4) by linarith) hle M
    unfold bump
    nlinarith
  have h2 : ∫ t in -(1 / s)..(1 / s), bump M t ≤ ∫ t in -Real.pi..Real.pi, bump M t := by
    have : 0 ≤ 1 / s := by positivity
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hπ
      (Eventually.of_forall (bump_nonneg M)) ((continuous_bump M).intervalIntegrable _ _)
  refine le_trans ?_ (h1.trans h2)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have : 1 / (M : ℝ) ≤ 1 / s := one_div_le_one_div_of_le (by linarith) hsM
  have : 0 ≤ 1 / s := by positivity
  linarith

/-- In a rapidly increasing finite set of indices, each term dominates the earlier ones. -/
lemma sum_earlier_le (ν : ℕ → ℕ) (Q : ℝ) (S : Finset ℕ)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i < j → Q * ν i ≤ ν j) :
    ∀ J ∈ S, (Q - 1) * ∑ j ∈ S.filter (· < J), (ν j : ℝ) ≤ ν J := by
  intro J
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    intro hJ
    rcases (S.filter (· < J)).eq_empty_or_nonempty with h | h
    · simp [h]
    set I := (S.filter (· < J)).max' h with hI
    have hImem := (S.filter (· < J)).max'_mem h
    rw [← hI, Finset.mem_filter] at hImem
    have heq : S.filter (· < J) = insert I (S.filter (· < I)) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hj, hjJ⟩
        have : j ≤ I := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hj, hjJ⟩)
        rcases this.lt_or_eq with h' | h'
        · exact Or.inr ⟨hj, h'⟩
        · exact Or.inl h'
      · rintro (rfl | ⟨hj, hjI⟩)
        · exact hImem
        · exact ⟨hj, hjI.trans hImem.2⟩
    rw [heq, Finset.sum_insert (by simp)]
    have h1 := ih I hImem.2 hImem.1
    have h2 := hS I hImem.1 J hJ hImem.2
    nlinarith

/-- Lacunary sums with `ℓ¹` coefficients and a large first frequency are controlled by their
values on an interval around `0`. The constants depend only on the ratio `q` and on `δ`. -/
lemma lacunary_interval (q : ℝ) (hq : 1 < q) (δ : ℝ) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    ∃ N0 : ℕ, ∃ C : ℝ, ∀ ν : ℕ → ℕ, N0 ≤ ν 0 → (∀ k, q * ν k ≤ ν (k + 1)) →
      ∀ b : ℕ → ℂ, Summable (fun k => ‖b k‖) → ∀ S : ℝ,
      (∀ t : ℝ, |t| ≤ δ → ‖∑' k, b k * ex (ν k) t‖ ≤ S) → ∑' k, ‖b k‖ ≤ C * S := by
  set β : ℝ := 1 - q⁻¹ with hβdef
  have hqi : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hqi0 : 0 < q⁻¹ := by positivity
  have hβ : 0 < β := by simp only [hβdef]; linarith
  have hβ1 : β ≤ 1 := by simp only [hβdef]; linarith
  set Q : ℝ := 1 + 4 / β with hQdef
  have hQ : 1 < Q := by
    have : 0 < 4 / β := by positivity
    linarith
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt Q hq
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp at hp; linarith
    · exact h
  set γ : ℝ := (1 + Real.cos δ) / 2 with hγ
  have hγ0 : 0 ≤ γ := by rw [hγ]; linarith [Real.neg_one_le_cos δ]
  have hγ1 : γ < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ.le, hδπ⟩ hδ
    rw [Real.cos_zero] at h
    rw [hγ]; linarith
  obtain ⟨M, hM1, hMsmall⟩ : ∃ M : ℕ, 1 ≤ M ∧ 4 * Real.pi * p * (M * γ ^ M) ≤ 1 / 2 := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hγ0 hγ1).const_mul (4 * Real.pi * p)
    rw [mul_zero] at h
    obtain ⟨M, h1, h2⟩ := ((eventually_ge_atTop 1).and
      (h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨M, h1, h2⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * (M : ℝ) / β)
  refine ⟨N0, 4 * p, fun ν hν0 hgap b hb S hS => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hν1 : ∀ k, (ν k : ℝ) ≤ ν (k + 1) := fun k =>
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hq.le) (hgap k)
  have hmono : Monotone fun k => (ν k : ℝ) := monotone_nat_of_le_succ hν1
  have hbig : ∀ k, 4 * (M : ℝ) < β * ν k := by
    intro k
    have h1 : 4 * (M : ℝ) / β < ν k := by
      refine hN0.trans_le (le_trans ?_ (hmono (Nat.zero_le k)))
      exact Nat.cast_le.2 hν0
    rw [div_lt_iff₀ hβ] at h1
    linarith
  have hbigM : ∀ k, 4 * (M : ℝ) < ν k := fun k =>
    (hbig k).trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hβ1)
  have hpow : ∀ i d, q ^ d * ν i ≤ ν (i + d) := by
    intro i d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', mul_assoc, ← add_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left ih (by linarith)) (hgap _)
  have hratio : ∀ i j, i < j → β * ν j ≤ (ν j : ℝ) - ν i := by
    intro i j hij
    have h1 : q * ν i ≤ ν j := (hgap i).trans (hmono hij)
    have h2 : (ν i : ℝ) ≤ q⁻¹ * ν j := by
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    simp only [hβdef]; linarith
  -- the estimate for one residue class
  have key : ∀ T : Finset ℕ, (∀ i ∈ T, ∀ j ∈ T, i < j → i + p ≤ j) →
      ∑ j ∈ T, ‖b j‖ ≤ 2 * S + 4 * Real.pi * (M * γ ^ M) * ∑' k, ‖b k‖ := by
    intro T hT
    have hTQ : ∀ i ∈ T, ∀ j ∈ T, i < j → Q * ν i ≤ ν j := by
      intro i hi j hj hij
      have h1 := hpow i p
      have h2 := hmono (hT i hi j hj hij)
      exact le_trans (mul_le_mul_of_nonneg_right hp.le (Nat.cast_nonneg _)) (h1.trans h2)
    set m : T → ℕ := fun j => ν j.1 with hm
    set θ : T → ℝ := fun j => (b j.1).arg with hθ
    -- separation of the frequencies of the Riesz product
    have htop : ∀ x : T → Fin 3, (∃ j, sg (x j) ≠ 0) → ∃ J : T, sg (x J) ≠ 0 ∧
        (∀ j : T, J.1 < j.1 → sg (x j) = 0) ∧
        |(freq m x : ℝ) - sg (x J) * ν J.1| ≤ β / 4 * ν J.1 := by
      intro x hx
      obtain ⟨J, hJ, hmax⟩ := (Finset.univ.filter fun j => sg (x j) ≠ 0).exists_max_image
        (fun j : T => j.1) (by
          obtain ⟨j, hj⟩ := hx
          exact ⟨j, by simpa using hj⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ hmax
      have hz : ∀ j : T, J.1 < j.1 → sg (x j) = 0 := by
        intro j hj
        by_contra h
        exact absurd (hmax j h) (not_le.2 hj)
      refine ⟨J, hJ, hz, ?_⟩
      have hsum : (freq m x : ℝ) - sg (x J) * ν J.1
          = ∑ j ∈ Finset.univ.filter (fun j : T => j.1 < J.1), (sg (x j) : ℝ) * ν j.1 := by
        unfold freq
        push_cast
        rw [← Finset.sum_erase_eq_sub (Finset.mem_univ J)]
        refine (Finset.sum_subset (fun j hj => ?_) fun j hj hj' => ?_).symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
          rw [h] at hj
          exact lt_irrefl _ hj
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj'
          have hne : J.1 ≠ j.1 := fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext h.symm)
          rw [hz j (lt_of_le_of_ne hj' hne)]
          simp [hm]
      rw [hsum]
      have h1 : |∑ j ∈ Finset.univ.filter (fun j : T => j.1 < J.1), (sg (x j) : ℝ) * ν j.1|
          ≤ ∑ j ∈ T.filter (· < J.1), (ν j : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h2 : ∑ j ∈ T.filter (· < J.1), (ν j : ℝ)
            = ∑ j ∈ Finset.univ.filter (fun j : T => j.1 < J.1), (ν j.1 : ℝ) := by
          rw [Finset.sum_filter, Finset.sum_filter,
            ← Finset.sum_coe_sort T (fun j => if j < J.1 then (ν j : ℝ) else 0)]
        rw [h2]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, Nat.abs_cast]
        refine mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
        have : |sg (x j)| ≤ 1 := by
          unfold sg; rw [abs_le]; omega
        exact_mod_cast this
      have h3 := sum_earlier_le ν Q T hTQ J.1 J.2
      have h4 : Q - 1 = 4 / β := by simp only [hQdef]; ring
      rw [h4, div_mul_eq_mul_div, div_le_iff₀ hβ] at h3
      linarith
    have habs : ∀ J : T, ∀ x : T → Fin 3, sg (x J) ≠ 0 → sg (x J) = 1 ∨ sg (x J) = -1 := by
      intro J x h
      unfold sg at h ⊢; omega
    have hfreq0 : ∀ x : T → Fin 3, (∃ j, sg (x j) ≠ 0) → (M : ℝ) < |(freq m x : ℝ)| := by
      intro x hx
      obtain ⟨J, hJ, -, h⟩ := htop x hx
      have h1 : β / 4 * ν J.1 ≤ 1 / 4 * ν J.1 :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have h2 := hbigM J.1
      rw [abs_le] at h
      rcases habs J x hJ with hs | hs <;> rw [hs] at h <;> push_cast at h
      · exact lt_abs.2 (Or.inl (by linarith))
      · exact lt_abs.2 (Or.inr (by linarith))
    have hfreqk : ∀ k, ∀ x : T → Fin 3, |(ν k : ℝ) + freq m x| ≤ M →
        ∀ j : T, sg (x j) = if j.1 = k then -1 else 0 := by
      intro k x hk
      have hk0 := hbigM k
      have hx : ∃ j, sg (x j) ≠ 0 := by
        by_contra h
        push Not at h
        have : freq m x = 0 := Finset.sum_eq_zero fun j _ => by rw [h j, zero_mul]
        rw [this, Int.cast_zero, add_zero, Nat.abs_cast] at hk
        linarith
      obtain ⟨J, hJ, hz, h⟩ := htop x hx
      have h1 : β / 4 * ν J.1 ≤ 1 / 4 * ν J.1 :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have h2 := hbigM J.1
      have h2' := hbig J.1
      rw [abs_le] at h hk
      have hνk : (0 : ℝ) ≤ ν k := Nat.cast_nonneg _
      rcases habs J x hJ with hs | hs <;> rw [hs] at h <;> push_cast at h
      · linarith
      have hJk : J.1 = k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h3 := hratio _ _ hlt
          have h4 : β * ν J.1 ≤ β * ν k := mul_le_mul_of_nonneg_left (hmono hlt.le) hβ.le
          linarith
        · have h3 := hratio _ _ hlt
          linarith
      have hrest : ∀ j : T, j ≠ J → sg (x j) = 0 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨j1, hj1, hj1s⟩ := hcon
        set y : T → Fin 3 := Function.update x J 1 with hy
        have hyJ : sg (y J) = 0 := by rw [hy, Function.update_self]; rfl
        have hyj : ∀ j, j ≠ J → y j = x j := fun j hj => Function.update_of_ne hj _ _
        have hfy : freq m y = freq m x + ν J.1 := by
          have e1 : freq m y - freq m x = ∑ j, (sg (y j) - sg (x j)) * (m j : ℤ) := by
            unfold freq
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [Finset.sum_eq_single J (fun j _ hj => by rw [hyj j hj]; ring)
            (fun h => absurd (Finset.mem_univ _) h), hyJ, hs] at e1
          simp only [hm] at e1 ⊢
          omega
        have h3 := hfreq0 y ⟨j1, by rwa [hyj j1 hj1]⟩
        rw [hfy] at h3
        push_cast at h3
        rw [hJk, add_comm] at h3
        exact absurd (h3.trans_le (abs_le.2 hk)) (lt_irrefl _)
      intro j
      by_cases hj : j = J
      · subst hj; rw [ite_eq_left hJk, hs]
      · rw [ite_eq_right, hrest j hj]
        intro h
        exact hj (Subtype.ext (h.trans hJk.symm))
    -- integrals against the Riesz product
    have hJ : ∀ (M' : ℕ) (a : ℤ), ∫ t in -Real.pi..Real.pi,
          ex a t * (bump M' t : ℂ) * (riesz m θ t : ℂ)
        = ∑ x : T → Fin 3, coef θ x *
            ∫ t in -Real.pi..Real.pi, ex (a + freq m x) t * (bump M' t : ℂ) := by
      intro M' a
      simp only [riesz_expand, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [ex_add]; ring
      · intro x _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hsmall : ∀ (M' : ℕ), M' ≤ M → ∀ (a : ℤ) (x : T → Fin 3),
        ∫ t in -Real.pi..Real.pi, ex (a + freq m x) t * (bump M' t : ℂ) ≠ 0 →
        |(a : ℝ) + freq m x| ≤ M := by
      intro M' hM' a x h
      by_contra hc
      refine h (integral_ex_bump ?_)
      have : (M : ℤ) < |a + freq m x| := by exact_mod_cast (not_le.1 hc)
      omega
    set x0 : T → Fin 3 := fun _ => 1 with hx0
    have hcoef0 : coef θ x0 = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have h1 : sg 1 = 0 := rfl
      simp [cf, hx0, h1]
    have hfx0 : freq m x0 = 0 := Finset.sum_eq_zero fun j _ => by
      have h1 : sg 1 = 0 := rfl
      simp [hx0, h1]
    have hJ0 : ∀ M' : ℕ, M' ≤ M →
        ∫ t in -Real.pi..Real.pi, bump M' t * riesz m θ t
          = ∫ t in -Real.pi..Real.pi, bump M' t := by
      intro M' hM'
      have h := hJ M' 0
      rw [Finset.sum_eq_single x0] at h
      · have hex0 : ∀ t, ex 0 t = 1 := fun t => by simp [ex]
        simp only [hfx0, add_zero, hcoef0, one_mul, hex0] at h
        simp only [← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at h
        exact_mod_cast h
      · intro x _ hx
        by_contra hne
        have h1 := hsmall M' hM' 0 x (right_ne_zero_of_mul hne)
        rw [Int.cast_zero, zero_add] at h1
        refine absurd h1 (not_le.2 (hfreq0 x ?_))
        by_contra h2
        push Not at h2
        refine hx (funext fun j => ?_)
        have := h2 j
        unfold sg at this
        rw [hx0]
        exact Fin.ext (by simp; omega)
      · exact fun h => absurd (Finset.mem_univ _) h
    have hJk : ∀ k, ∫ t in -Real.pi..Real.pi,
          ex (ν k) t * (bump M t : ℂ) * (riesz m θ t : ℂ)
        = if k ∈ T then Complex.exp (-((b k).arg : ℂ) * Complex.I) / 2 *
            (∫ t in -Real.pi..Real.pi, bump M t : ℝ) else 0 := by
      intro k
      rw [hJ M]
      have hzero : ∀ x : T → Fin 3, coef θ x *
          (∫ t in -Real.pi..Real.pi, ex ((ν k : ℤ) + freq m x) t * (bump M t : ℂ)) ≠ 0 →
          ∀ j : T, sg (x j) = if j.1 = k then -1 else 0 := by
        intro x hx
        refine hfreqk k x ?_
        have := hsmall M le_rfl (ν k) x (right_ne_zero_of_mul hx)
        simpa using this
      split_ifs with hk
      · set x1 : T → Fin 3 := Function.update x0 ⟨k, hk⟩ 0 with hx1
        have hsg1 : ∀ j : T, sg (x1 j) = if j.1 = k then -1 else 0 := by
          intro j
          by_cases hj : j = ⟨k, hk⟩
          · subst hj; rw [hx1, Function.update_self]; simp [sg]
          · rw [hx1, Function.update_of_ne hj, ite_eq_right (fun h => hj (Subtype.ext h))]
            rfl
        have hf1 : (ν k : ℤ) + freq m x1 = 0 := by
          unfold freq
          rw [Finset.sum_eq_single (⟨k, hk⟩ : T)]
          · rw [hsg1]; simp [hm]
          · intro j _ hj
            rw [hsg1, ite_eq_right (fun h => hj (Subtype.ext h)), zero_mul]
          · exact fun h => absurd (Finset.mem_univ _) h
        have hc1 : coef θ x1 = Complex.exp (-((b k).arg : ℂ) * Complex.I) / 2 := by
          unfold coef
          rw [Finset.prod_eq_single (⟨k, hk⟩ : T)]
          · have h0 : sg 0 = -1 := rfl
            rw [hx1, Function.update_self]
            simp [cf, h0, hθ]
            ring
          · intro j _ hj
            have h1 : sg 1 = 0 := rfl
            rw [hx1, Function.update_of_ne hj]
            simp [cf, hx0, h1]
          · exact fun h => absurd (Finset.mem_univ _) h
        rw [Finset.sum_eq_single x1, hf1, hc1]
        · have hex0 : ∀ t, ex 0 t = 1 := fun t => by simp [ex]
          simp only [hex0, one_mul, intervalIntegral.integral_ofReal]
        · intro x _ hx
          by_contra hne
          refine hx (funext fun j => ?_)
          have h1 := (hzero x hne j).trans (hsg1 j).symm
          unfold sg at h1
          exact Fin.ext (by omega)
        · exact fun h => absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun x _ => ?_
        by_contra hne
        have h1 := hzero x hne
        have h2 : freq m x = 0 := Finset.sum_eq_zero fun j _ => by
          rw [h1 j, ite_eq_right (fun h : j.1 = k => hk (h ▸ j.2)), zero_mul]
        have h3 := hsmall M le_rfl (ν k) x (right_ne_zero_of_mul hne)
        rw [h2] at h3
        simp only [Int.cast_natCast, Int.cast_zero, add_zero, Nat.abs_cast] at h3
        linarith [hbigM k]
    set I := ∫ t in -Real.pi..Real.pi, bump M t with hI
    have hI1 : 1 / (M : ℝ) ≤ I := le_integral_bump hM1
    have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hI1
    set Φ : ℝ → ℂ := fun t => ∑' k, b k * ex (ν k) t with hΦ
    have hΦc : Continuous Φ :=
      continuous_tsum (fun k => by fun_prop) hb fun k t => by rw [norm_mul, norm_ex, mul_one]
    have hpair : ∫ t in -Real.pi..Real.pi, Φ t * (bump M t : ℂ) * (riesz m θ t : ℂ)
        = ((∑ j ∈ T, ‖b j‖) / 2 * I : ℝ) := by
      have hsum : HasSum (fun k => ∫ t in -Real.pi..Real.pi,
            b k * (ex (ν k) t * (bump M t : ℂ) * (riesz m θ t : ℂ)))
          (∫ t in -Real.pi..Real.pi, Φ t * (bump M t : ℂ) * (riesz m θ t : ℂ)) := by
        refine intervalIntegral.hasSum_integral_of_dominated_convergence
          (fun k _ => ‖b k‖ * 2 ^ Fintype.card T)
          (fun k => Continuous.aestronglyMeasurable (by fun_prop)) (fun k => ?_)
          (Eventually.of_forall fun _ _ => hb.mul_right _) intervalIntegrable_const
          (Eventually.of_forall fun t _ => ?_)
        · refine Eventually.of_forall fun t _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_ex, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg (bump_nonneg _ _),
            Real.norm_of_nonneg (riesz_nonneg _ _ _)]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hb1 : bump M t ≤ 1 :=
            pow_le_one₀ (by linarith [Real.neg_one_le_cos t]) (by linarith [Real.cos_le_one t])
          exact (mul_le_of_le_one_left (riesz_nonneg _ _ _) hb1).trans (riesz_le _ _ _)
        · have h1 : Summable fun k => b k * ex (ν k) t :=
            Summable.of_norm (hb.congr fun k => by rw [norm_mul, norm_ex, mul_one])
          have h2 := (h1.hasSum.mul_right (bump M t : ℂ)).mul_right (riesz m θ t : ℂ)
          simpa only [mul_assoc] using h2
      rw [← hsum.tsum_eq]
      simp only [intervalIntegral.integral_const_mul, hJk]
      rw [tsum_eq_sum (s := T) (fun k hk => by rw [ite_eq_right hk, mul_zero])]
      push_cast
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left hk]
      have h1 : b k * Complex.exp (-((b k).arg : ℂ) * Complex.I) = (‖b k‖ : ℂ) := by
        nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I (b k)]
        rw [mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [← h1]; ring
    set W := ∑' k, ‖b k‖ with hW
    have hW0 : 0 ≤ W := tsum_nonneg fun _ => norm_nonneg _
    have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simpa using hδ.le))
    have hbound : (∑ j ∈ T, ‖b j‖) / 2 * I ≤ S * I + W * γ ^ M * (2 * Real.pi) := by
      have h1 : ‖∫ t in -Real.pi..Real.pi, Φ t * (bump M t : ℂ) * (riesz m θ t : ℂ)‖
          ≤ ∫ t in -Real.pi..Real.pi,
            (S * (bump M t * riesz m θ t) + W * γ ^ M * (bump 0 t * riesz m θ t)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
          (Eventually.of_forall fun t ht => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (bump_nonneg _ _), Real.norm_of_nonneg (riesz_nonneg _ _ _)]
        have h0 : bump 0 t = 1 := by simp [bump]
        rw [h0, one_mul, show S * (bump M t * riesz m θ t) + W * γ ^ M * riesz m θ t
          = (S * bump M t + W * γ ^ M) * riesz m θ t by ring]
        refine mul_le_mul_of_nonneg_right ?_ (riesz_nonneg _ _ _)
        have hΦW : ‖Φ t‖ ≤ W := by
          have h2 : Summable fun k => ‖b k * ex (ν k) t‖ :=
            hb.congr fun k => by rw [norm_mul, norm_ex, mul_one]
          exact (norm_tsum_le_tsum_norm h2).trans_eq
            (tsum_congr fun k => by rw [norm_mul, norm_ex, mul_one])
        by_cases htδ : |t| ≤ δ
        · exact (mul_le_mul_of_nonneg_right (hS t htδ) (bump_nonneg _ _)).trans
            (le_add_of_nonneg_right (by positivity))
        · have htπ : |t| ≤ Real.pi := abs_le.2 ⟨ht.1.le, ht.2⟩
          have hcos : Real.cos t ≤ Real.cos δ := by
            rw [← Real.cos_abs t]
            exact Real.strictAntiOn_cos.antitoneOn ⟨hδ.le, hδπ⟩ ⟨abs_nonneg _, htπ⟩
              (not_le.1 htδ).le
          have hbm : bump M t ≤ γ ^ M :=
            pow_le_pow_left₀ (by linarith [Real.neg_one_le_cos t]) (by rw [hγ]; linarith) _
          exact (mul_le_mul hΦW hbm (bump_nonneg _ _) hW0).trans
            (le_add_of_nonneg_left (mul_nonneg hS0 (bump_nonneg _ _)))
      rw [hpair, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hJ0 M le_rfl, hJ0 0 (Nat.zero_le _)] at h1
      have h2 : ∫ t in -Real.pi..Real.pi, bump 0 t = 2 * Real.pi := by
        simp [bump, two_mul]
      rwa [h2] at h1
    have hMI : 1 ≤ M * I := by
      rw [div_le_iff₀ hM0] at hI1; linarith
    have h3 : W * γ ^ M * (2 * Real.pi) ≤ W * γ ^ M * (2 * Real.pi) * (M * I) :=
      le_mul_of_one_le_right (by positivity) hMI
    have h4 : (∑ j ∈ T, ‖b j‖) * I ≤ (2 * S + 4 * Real.pi * (M * γ ^ M) * W) * I := by
      linear_combination 2 * hbound + 2 * h3
    exact le_of_mul_le_mul_right h4 hI0
  -- sum over the residue classes
  set W := ∑' k, ‖b k‖ with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun _ => norm_nonneg _
  have hpart : ∀ K, ∑ j ∈ Finset.range K, ‖b j‖
      ≤ p * (2 * S + 4 * Real.pi * (M * γ ^ M) * W) := by
    intro K
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => j % p) (t := Finset.range p)
      (fun j _ => Finset.mem_range.2 (Nat.mod_lt _ hp0))]
    refine (Finset.sum_le_card_nsmul _ _ (2 * S + 4 * Real.pi * (M * γ ^ M) * W)
      fun a _ => key _ fun i hi j hj hij => ?_).trans_eq (by simp; ring)
    simp only [Finset.mem_filter] at hi hj
    have h1 : p ∣ j - i := (Nat.modEq_iff_dvd' hij.le).1 (hi.2.trans hj.2.symm)
    have := Nat.le_of_dvd (by omega) h1
    omega
  have h1 : W ≤ p * (2 * S + 4 * Real.pi * (M * γ ^ M) * W) :=
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart
  have h2 : 4 * Real.pi * p * (M * γ ^ M) * W ≤ 1 / 2 * W :=
    mul_le_mul_of_nonneg_right hMsmall hW0
  linear_combination 2 * h1 + 2 * h2

/-! ## Theorem 2, first part: a bounded factor forces every radius to be singular -/

/-- **Hadamard gaps.** A series with strictly increasing exponents that eventually grow by a
factor at least `q > 1`, and that is unbounded in the disc, is unbounded in every sector. -/
theorem hadamard_gap_all_singular (n : ℕ → ℕ) (c : ℕ → ℂ) (q : ℝ) (hq : 1 < q)
    (hn : StrictMono n) (hgap : ∀ᶠ k in atTop, q * n k ≤ n (k + 1))
    (hs : ∀ z : ℂ, ‖z‖ < 1 → Summable fun k => term n c k z)
    (hu : ∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖series n c z‖)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) : IsSingularRadius (series n c) ξ := by
  refine ⟨hξ, fun ε hε B => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hδπ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧
      ∀ t : ℝ, |t| ≤ δ → ‖ξ * ex 1 t - ξ‖ < ε := by
    have hc : Continuous fun t : ℝ => ‖ξ * ex 1 t - ξ‖ := by fun_prop
    have h0 : ‖ξ * ex 1 0 - ξ‖ < ε := by simpa [ex] using hε
    obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_lt_const h0)
    refine ⟨min (d / 2) Real.pi, lt_min (by linarith) Real.pi_pos, min_le_right _ _,
      fun t ht => h ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (by linarith)
  obtain ⟨N0, C, hL⟩ := lacunary_interval q hq δ hδ hδπ
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 hgap
  set N := max K0 N0 with hN
  set head := ∑ k ∈ Finset.range N, ‖c k‖ with hhead
  set ν : ℕ → ℕ := fun k => n (k + N + 1) with hν
  have hν0 : N0 ≤ ν 0 := by
    have := hn.id_le (0 + N + 1)
    simp only [hν, id] at this ⊢
    omega
  have hνgap : ∀ k, q * ν k ≤ ν (k + 1) := by
    intro k
    have h := hK0 (k + N + 1) (by omega)
    simp only [hν]
    rwa [show k + 1 + N + 1 = k + N + 1 + 1 by ring]
  have hmain : ∀ r : ℝ, 0 < r → r < 1 →
      Summable (fun k => ‖c (k + N)‖ * r ^ ν k) ∧
      ∑' k, ‖c (k + N)‖ * r ^ ν k ≤ C * (B + head) := by
    intro r hr0 hr1
    set z0 : ℂ := (r : ℂ) * ξ with hz0
    have hz0n : ‖z0‖ = r := by simp [hz0, hξ, abs_of_pos hr0]
    set b : ℕ → ℂ := fun k => c (k + N) * z0 ^ ν k with hb
    have hbn : ∀ k, ‖b k‖ = ‖c (k + N)‖ * r ^ ν k := fun k => by
      simp only [hb, norm_mul, norm_pow, hz0n]
    have hbs : Summable fun k => ‖b k‖ := by
      have := ((summable_nat_add_iff N).2 (hs z0 (hz0n.trans_lt hr1))).norm
      exact this
    refine ⟨hbs.congr hbn, ?_⟩
    rw [← tsum_congr hbn]
    refine hL ν hν0 hνgap b hbs _ fun t ht => ?_
    set z : ℂ := (r : ℂ) * (ξ * ex 1 t) with hz
    have hzz : z = z0 * ex 1 t := by rw [hz, hz0, mul_assoc]
    have hzn : ‖z‖ = r := by rw [hzz, norm_mul, norm_ex, mul_one, hz0n]
    have hterm : ∀ k, b k * ex (ν k) t = term n c (k + N) z := by
      intro k
      have h1 : ex (ν k) t = ex 1 t ^ ν k := by
        rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [term, hzz, mul_pow, h1]
      simp only [hb, hν]
      ring
    have hsz := hs z (hzn.trans_lt hr1)
    have h2 : (∑ k ∈ Finset.range N, term n c k z) + ∑' k, term n c (k + N) z = series n c z :=
      hsz.sum_add_tsum_nat_add N
    rw [tsum_congr hterm, eq_sub_of_add_eq' h2]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact hcon (ξ * ex 1 t) (by rw [norm_mul, norm_ex, hξ, one_mul]) (hδε t ht) r hr0 hr1
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [term, norm_mul, norm_pow, hzn]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0.le hr1.le)
  have hsumc : ∀ K, ∑ k ∈ Finset.range K, ‖c (k + N)‖ ≤ C * (B + head) := by
    intro K
    have hcont : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range K, ‖c (k + N)‖ * r ^ ν k)
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range K, ‖c (k + N)‖)) := by
      have h : Continuous fun r : ℝ => ∑ k ∈ Finset.range K, ‖c (k + N)‖ * r ^ ν k := by
        fun_prop
      have := h.tendsto 1
      simp only [one_pow, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    obtain ⟨h1, h2⟩ := hmain r hr.1 hr.2
    exact (h1.sum_le_tsum _ fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _)).trans h2
  have hsc : Summable fun k => ‖c k‖ :=
    (summable_nat_add_iff N).1 (summable_of_sum_range_le (fun _ => norm_nonneg _) hsumc)
  obtain ⟨z, hz, hzB⟩ := hu (∑' k, ‖c k‖)
  have hle : ∀ k, ‖term n c k z‖ ≤ ‖c k‖ := fun k => by
    rw [term, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)
  have hst : Summable fun k => ‖term n c k z‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsc
  exact absurd hzB (not_lt.2 ((norm_tsum_le_tsum_norm hst).trans (hst.tsum_le_tsum hle hsc)))

/-- **Theorem 2, first part.** With `Δn_k > η^k` and `n_k ≤ C η^k` eventually, every unbounded
series on these exponents has all radii singular. -/
theorem bounded_factor_all_singular (η : ℝ) (hη : 1 < η) (n : ℕ → ℕ)
    (hgap : ∀ k : ℕ, η ^ (k + 1) < (n (k + 1) : ℝ) - (n k : ℝ))
    (C : ℝ) (hC : 0 < C) (hbd : ∀ᶠ k in atTop, (n k : ℝ) ≤ C * η ^ k)
    (c : ℕ → ℂ)
    (hs : ∀ z : ℂ, ‖z‖ < 1 → Summable fun k => term n c k z)
    (hu : ∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖series n c z‖)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) : IsSingularRadius (series n c) ξ := by
  have hη0 : 0 < η := by linarith
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k => by
    have h1 := hgap k
    have h2 : (0 : ℝ) < η ^ (k + 1) := by positivity
    have : (n k : ℝ) < n (k + 1) := by linarith
    exact_mod_cast this
  refine hadamard_gap_all_singular n c (1 + η / C) ?_ hmono ?_ hs hu ξ hξ
  · have : 0 < η / C := by positivity
    linarith
  filter_upwards [hbd] with k hk
  have h1 := hgap k
  have h2 : η / C * n k ≤ η ^ (k + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC, pow_succ']
    exact (mul_le_mul_of_nonneg_left hk hη0.le).trans_eq (by ring)
  linarith

/-! ## Base three digits and the block polynomial -/

/-- The number of digits equal to `2` in the base three expansion. -/
def dig (j : ℕ) : ℕ := (Nat.digits 3 j).count 2

lemma dig_rec (j : ℕ) : dig j = dig (j / 3) + if j % 3 = 2 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp [dig]
  · unfold dig
    rw [Nat.digits_def' (by norm_num) h, List.count_cons]
    simp

lemma dig_high (m : ℕ) : ∀ i < 3 ^ m, ∀ e < 3,
    dig (e * 3 ^ m + i) = dig i + if e = 2 then 1 else 0 := by
  induction m with
  | zero =>
    intro i hi e he
    obtain rfl : i = 0 := by simpa using hi
    rw [pow_zero, mul_one, add_zero, dig_rec e, Nat.div_eq_of_lt he, Nat.mod_eq_of_lt he]
  | succ m ih =>
    intro i hi e he
    have h1 : (e * 3 ^ (m + 1) + i) / 3 = e * 3 ^ m + i / 3 := by
      rw [pow_succ, ← mul_assoc]; omega
    have h2 : (e * 3 ^ (m + 1) + i) % 3 = i % 3 := by
      rw [pow_succ, ← mul_assoc]; omega
    have h3 : i / 3 < 3 ^ m := by rw [pow_succ] at hi; omega
    rw [dig_rec, h1, h2, ih _ h3 e he, dig_rec i]
    omega

lemma dig_le (m : ℕ) : ∀ j < 3 ^ m, dig j ≤ m := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by simpa using hj
    simp [dig]
  | succ m ih =>
    intro j hj
    have h1 : j / 3 < 3 ^ m := by rw [pow_succ] at hj; omega
    have := ih _ h1
    rw [dig_rec]; split_ifs <;> omega

lemma block_poly (M m : ℕ) (z : ℂ) :
    ∑ j ∈ Finset.range (3 ^ m), z ^ ((j + 1) * M + dig j)
      = z ^ M * ∏ i ∈ Finset.range m, (1 + z ^ (M * 3 ^ i) + z ^ (1 + 2 * (M * 3 ^ i))) := by
  induction m with
  | zero => simp [dig]
  | succ m ih =>
    have h3 : 3 ^ (m + 1) = 3 ^ m + 3 ^ m + 3 ^ m := by rw [pow_succ]; ring
    have h1 : ∀ i ∈ Finset.range (3 ^ m),
        z ^ ((3 ^ m + i + 1) * M + dig (3 ^ m + i))
          = z ^ ((i + 1) * M + dig i) * z ^ (M * 3 ^ m) := by
      intro i hi
      have := dig_high m i (Finset.mem_range.1 hi) 1 (by norm_num)
      rw [one_mul] at this
      rw [this, ← pow_add]; congr 1
      simp only [show (1 : ℕ) ≠ 2 by norm_num, ite_false]; ring
    have h2 : ∀ i ∈ Finset.range (3 ^ m),
        z ^ ((3 ^ m + 3 ^ m + i + 1) * M + dig (3 ^ m + 3 ^ m + i))
          = z ^ ((i + 1) * M + dig i) * z ^ (1 + 2 * (M * 3 ^ m)) := by
      intro i hi
      have := dig_high m i (Finset.mem_range.1 hi) 2 (by norm_num)
      rw [two_mul] at this
      rw [this, ← pow_add]; congr 1
      simp only [ite_true]; ring
    rw [h3, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_congr rfl h1,
      Finset.sum_congr rfl h2, ← Finset.sum_mul, ← Finset.sum_mul, ih, Finset.prod_range_succ]
    ring

/-- The uniform bound `ρ < 1` for the normalized trinomial away from `z = 1`. -/
lemma exists_rho (δ : ℝ) (hδ : 0 < δ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ z ∈ Kset δ, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖1 + w + z * w ^ 2‖ ≤ 3 * ρ := by
  have hK : IsCompact (Kset δ ×ˢ closedBall (0 : ℂ) 1) := by
    refine IsCompact.prod ?_ (isCompact_closedBall _ _)
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz => by simpa using hz.1
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_const.sub continuous_id)))
  rcases (Kset δ ×ˢ closedBall (0 : ℂ) 1).eq_empty_or_nonempty with h | h
  · refine ⟨0, le_rfl, one_pos, fun z hz w hw => ?_⟩
    have : (z, w) ∈ (∅ : Set (ℂ × ℂ)) := h ▸ ⟨hz, by simpa using hw⟩
    exact absurd this (notMem_empty _)
  obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, hmax⟩ := hK.exists_isMaxOn h
    (f := fun x : ℂ × ℂ => ‖1 + x.2 + x.1 * x.2 ^ 2‖) (Continuous.continuousOn (by fun_prop))
  have hw1 : ‖w‖ ≤ 1 := by simpa using hw
  have hzw : ‖z * w ^ 2‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul hz.1 (pow_le_one₀ (norm_nonneg _) hw1) (by positivity) zero_le_one).trans_eq
      (one_mul 1)
  have hlt : ‖1 + w + z * w ^ 2‖ < 3 := by
    have h12 : ‖1 + w‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]; linarith
    refine lt_of_le_of_ne ((norm_add_le _ _).trans (by linarith)) fun heq => ?_
    have h2 : ‖1 + w‖ = 2 := by
      have := norm_add_le (1 + w) (z * w ^ 2)
      linarith
    have hwone : w = 1 := by
      have a : Complex.normSq (1 + w) = 4 := by rw [Complex.normSq_eq_norm_sq, h2]; norm_num
      have b : Complex.normSq w ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) hw1
      rw [Complex.normSq_apply] at a b
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at a
      have hre : w.re = 1 := by
        have : w.re ≤ 1 := (Complex.re_le_norm w).trans hw1
        nlinarith
      have him : w.im = 0 := by
        have : w.im * w.im = 0 := by nlinarith [mul_self_nonneg w.im]
        exact mul_self_eq_zero.1 this
      exact Complex.ext hre him
    rw [hwone] at heq
    have hzone : z = 1 := by
      have a : Complex.normSq (2 + z) = 9 := by
        have : (1 : ℂ) + 1 + z * 1 ^ 2 = 2 + z := by ring
        rw [this] at heq
        rw [Complex.normSq_eq_norm_sq, heq]; norm_num
      have b : Complex.normSq z ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) hz.1
      rw [Complex.normSq_apply] at a b
      simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, zero_add] at a
      have hre : z.re = 1 := by
        have : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.1
        nlinarith
      have him : z.im = 0 := by
        have : z.im * z.im = 0 := by nlinarith [mul_self_nonneg z.im]
        exact mul_self_eq_zero.1 this
      exact Complex.ext hre him
    have := hz.2
    rw [hzone, sub_self, norm_zero] at this
    linarith
  refine ⟨‖1 + w + z * w ^ 2‖ / 3, by positivity, by linarith, fun z' hz' w' hw' => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  exact hmax (show (z', w') ∈ _ from ⟨hz', by simpa using hw'⟩)

/-! ## Consecutive blocks -/

/-- Total length of the first `b` blocks of lengths `f`. -/
def cum (f : ℕ → ℕ) (b : ℕ) : ℕ := ∑ t ∈ Finset.range b, f t

lemma cum_succ (f : ℕ → ℕ) (b : ℕ) : cum f (b + 1) = cum f b + f b := Finset.sum_range_succ _ _

lemma cum_mono (f : ℕ → ℕ) : Monotone (cum f) :=
  monotone_nat_of_le_succ fun b => by rw [cum_succ]; omega

lemma le_cum {f : ℕ → ℕ} (hf : ∀ b, 1 ≤ f b) (b : ℕ) : b ≤ cum f b := by
  induction b with
  | zero => simp
  | succ b ih => rw [cum_succ]; have := hf b; omega

lemma exists_lt_cum {f : ℕ → ℕ} (hf : ∀ b, 1 ≤ f b) (k : ℕ) : ∃ b, k < cum f (b + 1) :=
  ⟨k, le_cum hf (k + 1)⟩

/-- The block containing the position `k`. -/
def loc {f : ℕ → ℕ} (hf : ∀ b, 1 ≤ f b) (k : ℕ) : ℕ := Nat.find (exists_lt_cum hf k)

lemma lt_cum_loc {f : ℕ → ℕ} (hf : ∀ b, 1 ≤ f b) (k : ℕ) : k < cum f (loc hf k + 1) :=
  Nat.find_spec (exists_lt_cum hf k)

lemma cum_loc_le {f : ℕ → ℕ} (hf : ∀ b, 1 ≤ f b) (k : ℕ) : cum f (loc hf k) ≤ k := by
  by_contra h
  rcases Nat.eq_zero_or_pos (loc hf k) with h0 | h0
  · rw [h0] at h; simp [cum] at h
  have h1 := Nat.find_min (exists_lt_cum hf k) (show loc hf k - 1 < loc hf k by omega)
  rw [show loc hf k - 1 + 1 = loc hf k by omega] at h1
  omega

lemma loc_eq {f : ℕ → ℕ} (hf : ∀ b, 1 ≤ f b) {k b : ℕ} (h1 : cum f b ≤ k)
    (h2 : k < cum f (b + 1)) : loc hf k = b := by
  have a := lt_cum_loc hf k
  have c := cum_loc_le hf k
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have := cum_mono f (show loc hf k + 1 ≤ b by omega)
    omega
  · have := cum_mono f (show b + 1 ≤ loc hf k by omega)
    omega

lemma loc_mono {f : ℕ → ℕ} (hf : ∀ b, 1 ≤ f b) : Monotone (loc hf) := fun _ j hij =>
  Nat.find_min' _ (lt_of_le_of_lt hij (lt_cum_loc hf j))

lemma tendsto_loc {f : ℕ → ℕ} (hf : ∀ b, 1 ≤ f b) : Tendsto (loc hf) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨cum f b, fun k hk => ?_⟩
  by_contra h
  have h1 := lt_cum_loc hf k
  have h2 := cum_mono f (show loc hf k + 1 ≤ b by omega)
  omega

lemma sum_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ) (g : ℕ → α) (B : ℕ) :
    ∑ k ∈ Finset.range (cum f B), g k
      = ∑ b ∈ Finset.range B, ∑ j ∈ Finset.range (f b), g (cum f b + j) := by
  induction B with
  | zero => simp [cum]
  | succ B ih => rw [cum_succ, Finset.sum_range_add, ih, Finset.sum_range_succ _ B]

/-- A nonnegative series whose consecutive groups are bounded by a geometric series. -/
lemma summable_grouped {g : ℕ → ℝ} (hg : ∀ b, 0 ≤ g b) (e : ℕ → ℕ) (he : ∀ s, s ≤ e s)
    (he0 : e 0 = 0) (hm : Monotone e) (C ρ : ℝ) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ s, ∑ b ∈ Finset.Ico (e s) (e (s + 1)), g b ≤ C * ρ ^ s) : Summable g := by
  have hsum : ∀ s, ∑ b ∈ Finset.range (e s), g b ≤ ∑ t ∈ Finset.range s, C * ρ ^ t := by
    intro s
    induction s with
    | zero => simp [he0]
    | succ s ih =>
      rw [← Finset.sum_range_add_sum_Ico g (hm (Nat.le_succ s)), Finset.sum_range_succ _ s]
      exact add_le_add ih (h s)
  have hgeo := (summable_geometric_of_lt_one hρ0 hρ).mul_left C
  refine summable_of_sum_range_le hg (c := ∑' t, C * ρ ^ t) fun K => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (he K)) fun b _ _ => hg b).trans
    ((hsum K).trans (hgeo.sum_le_tsum _ fun t _ => mul_nonneg hC (pow_nonneg hρ0 _)))

/-! ## The exponents -/

section Construction

variable (m : ℕ → ℕ) (A M : ℕ → ℕ → ℕ)

lemma one_le_len (b : ℕ) : 1 ≤ 3 ^ m b := Nat.one_le_pow _ _ (by norm_num)

/-- Number of indices before block `b`. -/
def Ncum (b : ℕ) : ℕ := cum (fun t => 3 ^ m t) b

/-- The block of the (zero based) index `k`. -/
def blk (k : ℕ) : ℕ := loc (one_le_len m) k

/-- The last exponent before block `b`. -/
def last : ℕ → ℕ
  | 0 => 0
  | b + 1 => A b (last b) + 3 ^ m b * M b (last b) + dig (3 ^ m b - 1)

/-- The exponents: block `b` consists of `A + (j + 1) M + dig j`, `j < 3 ^ m b`. -/
def expo : ℕ → ℕ
  | 0 => 0
  | k + 1 => A (blk m k) (last m A M (blk m k))
      + (k - Ncum m (blk m k) + 1) * M (blk m k) (last m A M (blk m k))
      + dig (k - Ncum m (blk m k))

lemma Ncum_succ (b : ℕ) : Ncum m (b + 1) = Ncum m b + 3 ^ m b := cum_succ _ _

lemma index_split (k : ℕ) : ∃ b j, j < 3 ^ m b ∧ k = Ncum m b + j ∧ blk m k = b := by
  have h1 : Ncum m (blk m k) ≤ k := cum_loc_le (one_le_len m) k
  have h2 : k < Ncum m (blk m k + 1) := lt_cum_loc (one_le_len m) k
  rw [Ncum_succ] at h2
  exact ⟨blk m k, k - Ncum m (blk m k), by omega, by omega, rfl⟩

lemma blk_add {b j : ℕ} (hj : j < 3 ^ m b) : blk m (Ncum m b + j) = b :=
  loc_eq (one_le_len m) (Nat.le_add_right _ _)
    (by change Ncum m b + j < Ncum m (b + 1); rw [Ncum_succ]; omega)

lemma expo_block {b j : ℕ} (hj : j < 3 ^ m b) :
    expo m A M (Ncum m b + j + 1)
      = A b (last m A M b) + (j + 1) * M b (last m A M b) + dig j := by
  rw [expo, blk_add m hj, Nat.add_sub_cancel_left]

lemma expo_Ncum (b : ℕ) : expo m A M (Ncum m b) = last m A M b := by
  cases b with
  | zero => simp [Ncum, cum, expo, last]
  | succ b =>
    have h := one_le_len m b
    have h1 : Ncum m (b + 1) = Ncum m b + (3 ^ m b - 1) + 1 := by rw [Ncum_succ]; omega
    rw [h1, expo_block m A M (by omega), last, Nat.sub_add_cancel h]

/-- The gap `n (k + 1) - n k` exceeds `η ^ (k + 1)`. -/
lemma expo_gap (η : ℝ) (hη : 1 < η)
    (h1 : ∀ b y, y + ⌈η ^ Ncum m (b + 1)⌉₊ + m b + 1 ≤ A b y + M b y)
    (h2 : ∀ b y, ⌈η ^ Ncum m (b + 1)⌉₊ + m b + 1 ≤ M b y) (k : ℕ) :
    η ^ (k + 1) < (expo m A M (k + 1) : ℝ) - expo m A M k := by
  obtain ⟨b, j, hj, rfl, -⟩ := index_split m k
  have key : expo m A M (Ncum m b + j) + ⌈η ^ Ncum m (b + 1)⌉₊ + 1
      ≤ expo m A M (Ncum m b + j + 1) := by
    rw [expo_block m A M hj]
    have hd := dig_le (m b) j hj
    cases j with
    | zero =>
      rw [add_zero, expo_Ncum]
      have := h1 b (last m A M b)
      omega
    | succ i =>
      rw [← add_assoc (Ncum m b) i 1, expo_block m A M (by omega)]
      have hd' := dig_le (m b) i (by omega)
      have := h2 b (last m A M b)
      have e : (i + 1 + 1) * M b (last m A M b)
          = (i + 1) * M b (last m A M b) + M b (last m A M b) := by ring
      omega
  have hle : η ^ (Ncum m b + j + 1) ≤ η ^ Ncum m (b + 1) :=
    pow_le_pow_right₀ hη.le (by rw [Ncum_succ]; omega)
  have hc := Nat.le_ceil (η ^ Ncum m (b + 1))
  have : (expo m A M (Ncum m b + j) : ℝ) + ⌈η ^ Ncum m (b + 1)⌉₊ + 1
      ≤ expo m A M (Ncum m b + j + 1) := by exact_mod_cast key
  linarith

end Construction

/-! ## Uniform convergence -/

/-- The partial sums of the series with real coefficients `a` converge uniformly on every `K_δ`. -/
def UConv (n : ℕ → ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ g : ℂ → ℂ, TendstoUniformlyOn
    (fun N z => ∑ k ∈ Finset.range N, term n (fun k => (a k : ℂ)) k z) g atTop (Kset δ)

/-- Uniform convergence for block-constant weights `v` plus an absolutely summable error. -/
lemma uconv_blocks (m : ℕ → ℕ) (A M : ℕ → ℕ → ℕ) (v : ℕ → ℝ) (hv : ∀ b, 0 ≤ v b)
    (hsum : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable fun b => v b * (3 * ρ) ^ m b)
    (hlim : Tendsto (fun b => v b * 3 ^ m b) atTop (𝓝 0))
    (a : ℕ → ℝ) (herr : Summable fun k => |a k - v (blk m k)|) :
    UConv (expo m A M) a := by
  intro δ hδ
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho δ hδ
  set n := expo m A M with hn
  set V : ℕ → ℂ → ℂ := fun b z => ∑ j ∈ Finset.range (3 ^ m b),
    (v b : ℂ) * z ^ n (Ncum m b + j + 1) with hV
  have hVb : ∀ b, ∀ z ∈ Kset δ, ‖V b z‖ ≤ v b * (3 * ρ) ^ m b := by
    intro b z hz
    set α := A b (last m A M b)
    set μ := M b (last m A M b)
    have h1 : V b z = (v b : ℂ) * z ^ α *
        ∑ j ∈ Finset.range (3 ^ m b), z ^ ((j + 1) * μ + dig j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hn, expo_block m A M (Finset.mem_range.1 hj), mul_assoc, ← pow_add, add_assoc]
    rw [h1, block_poly, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hv b), norm_pow, norm_pow, norm_prod, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hv b)
    have h2 : ∏ i ∈ Finset.range (m b), ‖1 + z ^ (μ * 3 ^ i) + z ^ (1 + 2 * (μ * 3 ^ i))‖
        ≤ (3 * ρ) ^ m b := by
      refine (Finset.prod_le_prod₀ (g := fun _ => 3 * ρ) (fun _ _ => norm_nonneg _)
        fun i _ => ?_).trans_eq (by simp)
      have e : z ^ (1 + 2 * (μ * 3 ^ i)) = z * (z ^ (μ * 3 ^ i)) ^ 2 := by
        rw [pow_add, pow_one, ← pow_mul, mul_comm 2]
      rw [e]
      refine hρ z hz _ ?_
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz.1
    have h3 : ∀ e : ℕ, ‖z‖ ^ e ≤ 1 := fun e => pow_le_one₀ (norm_nonneg _) hz.1
    refine (mul_le_of_le_one_left (by positivity) (h3 _)).trans ?_
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (h3 _)).trans h2
  have hmain : TendstoUniformlyOn (fun B z => ∑ b ∈ Finset.range B, V b z)
      (fun z => ∑' b, V b z) atTop (Kset δ) :=
    tendstoUniformlyOn_tsum_nat (hsum ρ hρ0 hρ1) hVb
  set R : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, (v (blk m k) : ℂ) * z ^ n (k + 1)
    with hR
  have hRsplit : ∀ N z, R N z = (∑ b ∈ Finset.range (blk m N), V b z)
      + ∑ j ∈ Finset.range (N - Ncum m (blk m N)),
        (v (blk m (Ncum m (blk m N) + j)) : ℂ) * z ^ n (Ncum m (blk m N) + j + 1) := by
    intro N z
    have h1 : Ncum m (blk m N) ≤ N := cum_loc_le (one_le_len m) N
    have h2 : ∑ k ∈ Finset.range (Ncum m (blk m N)), (v (blk m k) : ℂ) * z ^ n (k + 1)
        = ∑ b ∈ Finset.range (blk m N), V b z := by
      unfold Ncum
      rw [sum_blocks]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j hj => ?_
      change (v (blk m (Ncum m b + j)) : ℂ) * _ = _
      rw [blk_add m (Finset.mem_range.1 hj)]
      rfl
    rw [← h2, ← Finset.sum_range_add]
    simp only [hR, Nat.add_sub_cancel' h1]
  have hRlim : TendstoUniformlyOn R (fun z => ∑' b, V b z) atTop (Kset δ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hb : Tendsto (blk m) atTop atTop := tendsto_loc (one_le_len m)
    have h1 := Metric.tendstoUniformlyOn_iff.1 hmain (ε / 2) (by linarith)
    have h2 : ∀ᶠ b in atTop, v b * 3 ^ m b < ε / 2 := hlim.eventually_lt_const (by linarith)
    filter_upwards [hb.eventually h1, hb.eventually h2] with N hN1 hN2 z hz
    rw [hRsplit]
    have h3 : ‖∑ j ∈ Finset.range (N - Ncum m (blk m N)),
        (v (blk m (Ncum m (blk m N) + j)) : ℂ) * z ^ n (Ncum m (blk m N) + j + 1)‖
        ≤ v (blk m N) * 3 ^ m (blk m N) := by
      have hlt : N < Ncum m (blk m N + 1) := lt_cum_loc (one_le_len m) N
      rw [Ncum_succ] at hlt
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (v (blk m N)) fun j hj => ?_).trans ?_
      · rw [Finset.mem_range] at hj
        rw [blk_add m (show j < 3 ^ m (blk m N) by omega), norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (hv _)]
        exact mul_le_of_le_one_right (hv _) (pow_le_one₀ (norm_nonneg _) hz.1)
      · rw [Finset.card_range, nsmul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (hv _)
        have := one_le_len m (blk m N)
        exact_mod_cast (show N - Ncum m (blk m N) ≤ 3 ^ m (blk m N) by omega)
    have h4 := hN1 z hz
    rw [dist_eq_norm] at h4 ⊢
    rw [← sub_sub]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  set E : ℕ → ℂ → ℂ := fun k z => ((a k - v (blk m k) : ℝ) : ℂ) * z ^ n (k + 1) with hE
  have hElim : TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, E k z)
      (fun z => ∑' k, E k z) atTop (Kset δ) := by
    refine tendstoUniformlyOn_tsum_nat herr fun k z hz => ?_
    simp only [hE, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.1)
  refine ⟨_, (hRlim.add hElim).congr (Eventually.of_forall fun N z _ => ?_)⟩
  simp only [Pi.add_apply, hR, hE, term]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

/-- Uniform convergence is preserved by nonincreasing weights in `[0, 1]`. -/
lemma uconv_mul {n : ℕ → ℕ} {a h : ℕ → ℝ} (hU : UConv n a) (hh : Antitone h)
    (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k ≤ 1) : UConv n (fun k => a k * h k) := by
  intro δ hδ
  obtain ⟨g, hg⟩ := hU δ hδ
  set f : ℂ → ℕ → ℂ := fun z k => term n (fun k => (a k : ℂ)) k z with hf
  have hfh : ∀ k z, term n (fun k => ((a k * h k : ℝ) : ℂ)) k z = (h k : ℂ) * f z k := by
    intro k z
    simp only [hf, term]; push_cast; ring
  have hC : UniformCauchySeqOn (fun N z => ∑ k ∈ Finset.range N, (h k : ℂ) * f z k)
      atTop (Kset δ) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N0, hN0⟩ := Metric.uniformCauchySeqOn_iff.1 hg.uniformCauchySeqOn (ε / 2)
      (by linarith)
    have key : ∀ p q, N0 ≤ p → p ≤ q → ∀ z ∈ Kset δ,
        dist (∑ k ∈ Finset.range p, (h k : ℂ) * f z k)
          (∑ k ∈ Finset.range q, (h k : ℂ) * f z k) < ε := by
      intro p q hp hpq z hz
      rw [dist_comm, dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hpq]
      have hF : ∀ t, p ≤ t → ‖∑ k ∈ Finset.Ico p t, f z k‖ ≤ ε / 2 := by
        intro t ht
        rw [Finset.sum_Ico_eq_sub _ ht, ← dist_eq_norm]
        exact (hN0 t (by omega) p hp z hz).le
      have abel : ∀ d, ‖(∑ k ∈ Finset.Ico p (p + d), (h k : ℂ) * f z k)
          - (h (p + d) : ℂ) * ∑ k ∈ Finset.Ico p (p + d), f z k‖
            ≤ ε / 2 * (h p - h (p + d)) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right _ _),
            Finset.sum_Ico_succ_top (Nat.le_add_right _ _)]
          have e : (∑ k ∈ Finset.Ico p (p + d), (h k : ℂ) * f z k)
                + (h (p + d) : ℂ) * f z (p + d)
                - (h (p + d + 1) : ℂ) * (∑ k ∈ Finset.Ico p (p + d), f z k + f z (p + d))
              = ((∑ k ∈ Finset.Ico p (p + d), (h k : ℂ) * f z k)
                  - (h (p + d) : ℂ) * ∑ k ∈ Finset.Ico p (p + d), f z k)
                + ((h (p + d) - h (p + d + 1) : ℝ) : ℂ)
                  * ∑ k ∈ Finset.Ico p (p + d + 1), f z k := by
            rw [Finset.sum_Ico_succ_top (Nat.le_add_right _ _)]; push_cast; ring
          rw [e]
          have hd : 0 ≤ h (p + d) - h (p + d + 1) := sub_nonneg.2 (hh (Nat.le_succ _))
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
          have := mul_le_mul_of_nonneg_left (hF (p + d + 1) (by omega)) hd
          linear_combination ih + this
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
      have h2 : ‖(h (p + d) : ℂ) * ∑ k ∈ Finset.Ico p (p + d), f z k‖ ≤ h (p + d) * (ε / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 _)]
        exact mul_le_mul_of_nonneg_left (hF _ (by omega)) (h0 _)
      have h3 : h p * (ε / 2) ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right (h1 p) (by linarith)
      have := norm_le_norm_sub_add (∑ k ∈ Finset.Ico p (p + d), (h k : ℂ) * f z k)
        ((h (p + d) : ℂ) * ∑ k ∈ Finset.Ico p (p + d), f z k)
      have := abel d
      linarith
    refine ⟨N0, fun p hp q hq z hz => ?_⟩
    rcases le_total p q with hpq | hpq
    · exact key p q hp hpq z hz
    · rw [dist_comm]; exact key q p hq hpq z hz
  have hex : ∀ z ∈ Kset δ, ∃ l, Tendsto (fun N => ∑ k ∈ Finset.range N, (h k : ℂ) * f z k)
      atTop (𝓝 l) := fun z hz => cauchySeq_tendsto_of_complete (hC.cauchySeq hz)
  choose! l hl using hex
  refine ⟨l, (hC.tendstoUniformlyOn_of_tendsto hl).congr
    (Eventually.of_forall fun N z _ => ?_)⟩
  exact Finset.sum_congr rfl fun k _ => (hfh k z).symm

/-- The limit of the partial sums; inside the disc it is the sum of the series. -/
noncomputable def limitFn (n : ℕ → ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  limUnder atTop fun N => ∑ k ∈ Finset.range N, term n (fun k => (a k : ℂ)) k z

lemma uconv_limitFn {n : ℕ → ℕ} {a : ℕ → ℝ} (hU : UConv n a) {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, term n (fun k => (a k : ℂ)) k z)
      (limitFn n a) atTop (Kset δ) := by
  obtain ⟨g, hg⟩ := hU δ hδ
  exact hg.congr_right fun z hz => ((hg.tendsto_at hz).limUnder_eq).symm

lemma limitFn_bounded {n : ℕ → ℕ} {a : ℕ → ℝ} (hU : UConv n a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ z ∈ Kset δ, ‖limitFn n a z‖ ≤ C := by
  have hK : IsCompact (Kset δ) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz => by simpa using hz.1
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_const.sub continuous_id)))
  have hc : ContinuousOn (limitFn n a) (Kset δ) := by
    refine (uconv_limitFn hU hδ).continuousOn (Eventually.of_forall fun N => ?_).frequently
    unfold term
    fun_prop
  exact hK.exists_bound_of_continuousOn hc

lemma limitFn_eq {n : ℕ → ℕ} {a : ℕ → ℝ} {B : ℝ} (hn : ∀ k, k ≤ n (k + 1))
    (hB : ∀ k, ‖(a k : ℂ)‖ ≤ B) {z : ℂ} (hz : ‖z‖ < 1) :
    limitFn n a z = series n (fun k => (a k : ℂ)) z :=
  ((hasSum_series hn hB hz).tendsto_sum_nat).limUnder_eq

/-! ## Theorem 1, Section 4: prescribing the singular directions -/

/-- The data shared by both constructions. -/
structure Good (n : ℕ → ℕ) (a h : ℕ → ℝ) : Prop where
  le_n : ∀ k, k ≤ n (k + 1)
  a_pos : ∀ k, 0 < a k
  a_bdd : ∃ B, ∀ k, a k ≤ B
  h_pos : ∀ k, 0 < h k
  h_le : ∀ k, h k ≤ 1
  h_anti : Antitone h
  uconv : UConv n a
  div : Tendsto (fun N => ∑ k ∈ Finset.range N, a k * h k) atTop atTop

/-- The radial values of a positive series with divergent coefficient sum tend to infinity. -/
lemma radial_tendsto {n : ℕ → ℕ} {a : ℕ → ℝ} {B : ℝ} (hn : ∀ k, k ≤ n (k + 1))
    (ha : ∀ k, 0 ≤ a k) (hB : ∀ k, a k ≤ B)
    (hdiv : Tendsto (fun N => ∑ k ∈ Finset.range N, a k) atTop atTop) :
    Tendsto (fun r : ℝ => ∑' k, a k * r ^ n (k + 1)) (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop C).exists
  have h : Continuous fun r : ℝ => ∑ k ∈ Finset.range N, a k * r ^ n (k + 1) := by fun_prop
  have h1 := h.tendsto 1
  simp only [one_pow, mul_one] at h1
  have h2 := (h1.mono_left (nhdsWithin_le_nhds (s := Iio 1))).eventually_const_lt hN
  filter_upwards [h2, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr hr01
  have hsum : Summable fun k => a k * r ^ n (k + 1) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (pow_nonneg hr01.1.le _))
      (fun k => ?_) ((summable_geometric_of_lt_one hr01.1.le hr01.2).mul_left B)
    exact mul_le_mul (hB k) (pow_le_pow_of_le_one hr01.1.le hr01.2.le (hn k))
      (pow_nonneg hr01.1.le _) ((ha k).trans (hB k))
  exact hr.le.trans (hsum.sum_le_tsum _ fun k _ => mul_nonneg (ha k) (pow_nonneg hr01.1.le _))

/-- The coefficients with atoms of weight `w j` at the directions `ζ j`. -/
noncomputable def atomCoef (n : ℕ → ℕ) (a h : ℕ → ℝ) (ξ0 : ℂ) (w : ℕ → ℝ) (ζ : ℕ → ℂ)
    (k : ℕ) : ℂ :=
  (a k : ℂ) * (conj ξ0 ^ n (k + 1) + (h k : ℂ) * ∑' j, (w j : ℂ) * conj (ζ j) ^ n (k + 1))

section Atoms

variable {n : ℕ → ℕ} {a h : ℕ → ℝ} {ξ0 : ℂ} {w : ℕ → ℝ} {ζ : ℕ → ℂ}

lemma norm_atom_sum (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w) (hw2 : ∑' j, w j ≤ 1 / 2)
    (hζ : ∀ j, ‖ζ j‖ = 1) (e : ℕ) :
    Summable (fun j => (w j : ℂ) * conj (ζ j) ^ e) ∧
      ‖∑' j, (w j : ℂ) * conj (ζ j) ^ e‖ ≤ 1 / 2 := by
  have hn : ∀ j, ‖(w j : ℂ) * conj (ζ j) ^ e‖ = w j := fun j => by
    rw [norm_mul, norm_pow, RCLike.norm_conj, hζ, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hw0 j)]
  have hs : Summable fun j => ‖(w j : ℂ) * conj (ζ j) ^ e‖ := hw.congr fun j => (hn j).symm
  exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans ((tsum_congr hn).trans_le hw2)⟩

lemma norm_atomCoef_sub (G : Good n a h) (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w)
    (hw2 : ∑' j, w j ≤ 1 / 2) (hζ : ∀ j, ‖ζ j‖ = 1) (k : ℕ) :
    ‖atomCoef n a h ξ0 w ζ k - (a k : ℂ) * conj ξ0 ^ n (k + 1)‖ ≤ a k * h k / 2 := by
  have e : atomCoef n a h ξ0 w ζ k - (a k : ℂ) * conj ξ0 ^ n (k + 1)
      = ((a k * h k : ℝ) : ℂ) * ∑' j, (w j : ℂ) * conj (ζ j) ^ n (k + 1) := by
    unfold atomCoef; push_cast; ring
  have h0 : 0 ≤ a k * h k := mul_nonneg (G.a_pos k).le (G.h_pos k).le
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_left (norm_atom_sum hw0 hw hw2 hζ _).2 h0).trans_eq (by ring)

lemma atomCoef_bounds (G : Good n a h) (hξ : ‖ξ0‖ = 1) (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w)
    (hw2 : ∑' j, w j ≤ 1 / 2) (hζ : ∀ j, ‖ζ j‖ = 1) (k : ℕ) :
    a k - a k * h k / 2 ≤ ‖atomCoef n a h ξ0 w ζ k‖ ∧
      ‖atomCoef n a h ξ0 w ζ k‖ ≤ a k + a k * h k / 2 := by
  have h1 := norm_atomCoef_sub (ξ0 := ξ0) G hw0 hw hw2 hζ k
  have h2 : ‖(a k : ℂ) * conj ξ0 ^ n (k + 1)‖ = a k := by
    rw [norm_mul, norm_pow, RCLike.norm_conj, hξ, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (G.a_pos k).le]
  have h3 := abs_norm_sub_norm_le (atomCoef n a h ξ0 w ζ k) ((a k : ℂ) * conj ξ0 ^ n (k + 1))
  rw [h2] at h3
  have h4 := abs_le.1 (h3.trans h1)
  constructor <;> linarith [h4.1, h4.2]

/-- Section 4: the singular set of the series with coefficients `atomCoef` is the closure of
`ξ0` together with the atoms of positive weight. -/
theorem atoms_singular (G : Good n a h) (hξ : ‖ξ0‖ = 1) (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w)
    (hw2 : ∑' j, w j ≤ 1 / 2) (hζ : ∀ j, ‖ζ j‖ = 1) (ξ : ℂ) :
    IsSingularRadius (series n (atomCoef n a h ξ0 w ζ)) ξ ↔
      ξ ∈ closure (insert ξ0 {x | ∃ j, 0 < w j ∧ ζ j = x}) := by
  set S := insert ξ0 {x | ∃ j, 0 < w j ∧ ζ j = x} with hS
  set c := atomCoef n a h ξ0 w ζ with hc
  set F := series n c with hF
  obtain ⟨B, hB⟩ := G.a_bdd
  have hB0 : 0 ≤ B := (G.a_pos 0).le.trans (hB 0)
  set b : ℕ → ℝ := fun k => a k * h k with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => mul_nonneg (G.a_pos k).le (G.h_pos k).le
  have hba : ∀ k, b k ≤ a k := fun k => mul_le_of_le_one_right (G.a_pos k).le (G.h_le k)
  have hbB : ∀ k, b k ≤ B := fun k => (hba k).trans (hB k)
  have haC : ∀ k, ‖(a k : ℂ)‖ ≤ B := fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (G.a_pos k).le]; exact hB k
  have hbC : ∀ k, ‖(b k : ℂ)‖ ≤ B := fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hb0 k)]; exact hbB k
  have hUb : UConv n b := uconv_mul G.uconv G.h_anti (fun k => (G.h_pos k).le) G.h_le
  set Ga := series n fun k => (a k : ℂ) with hGa
  set H := series n fun k => (b k : ℂ) with hH
  have hsplit : ∀ z : ℂ, ‖z‖ < 1 →
      Summable (fun j => (w j : ℂ) * H (conj (ζ j) * z)) ∧
      F z = Ga (conj ξ0 * z) + ∑' j, (w j : ℂ) * H (conj (ζ j) * z) := by
    intro z hz
    set f : ℕ → ℕ → ℂ := fun j k => (w j : ℂ) * term n (fun k => (b k : ℂ)) k (conj (ζ j) * z)
      with hf
    have hrot : ∀ x : ℂ, ‖x‖ = 1 → ‖conj x * z‖ = ‖z‖ := fun x hx => by
      rw [norm_mul, RCLike.norm_conj, hx, one_mul]
    have hfb : ∀ j k, ‖f j k‖ ≤ w j * (B * ‖z‖ ^ k) := fun j k => by
      rw [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 j)]
      exact mul_le_mul_of_nonneg_left
        (norm_term_le G.le_n hbC (hrot _ (hζ j)).le hz.le k) (hw0 j)
    have hfs : Summable (Function.uncurry f) := by
      refine Summable.of_norm_bounded ?_ (fun x => hfb x.1 x.2)
      exact Summable.mul_of_nonneg hw ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left B)
        hw0 (fun k => mul_nonneg hB0 (pow_nonneg (norm_nonneg _) _))
    have hrow : ∀ j, ∑' k, f j k = (w j : ℂ) * H (conj (ζ j) * z) := fun j => by
      simp only [hf, hH, series, tsum_mul_left]
    have hcol : ∀ k, ∑' j, f j k
        = (b k : ℂ) * (∑' j, (w j : ℂ) * conj (ζ j) ^ n (k + 1)) * z ^ n (k + 1) := fun k => by
      rw [← tsum_mul_left, ← tsum_mul_right]
      exact tsum_congr fun j => by simp only [hf, term, mul_pow]; ring
    have h1 : Summable fun j => ∑' k, f j k := hfs.prod
    have h2 : Summable fun k => ∑' j, f j k := (Summable.prod_symm (f := Function.uncurry f) hfs).prod
    refine ⟨h1.congr hrow, ?_⟩
    rw [← tsum_congr hrow, ← hfs.tsum_comm]
    have h3 : Summable fun k => term n (fun k => (a k : ℂ)) k (conj ξ0 * z) :=
      (summable_norm_term G.le_n haC ((hrot _ hξ).trans_lt hz)).of_norm
    rw [hF, hGa]
    unfold series
    rw [← h3.tsum_add h2]
    refine tsum_congr fun k => ?_
    rw [hcol, hc]
    simp only [term, atomCoef, hb, mul_pow]
    push_cast; ring
  have hcB : ∀ k, ‖c k‖ ≤ 2 * B := fun k => by
    have := (atomCoef_bounds G hξ hw0 hw hw2 hζ k).2
    have := hba k
    have := hB k
    have := (G.a_pos k).le
    simp only [hb] at *
    linarith
  -- radial values of `Ga` and `H`
  set gr : ℝ → ℝ := fun r => ∑' k, a k * r ^ n (k + 1) with hgr
  set hr : ℝ → ℝ := fun r => ∑' k, b k * r ^ n (k + 1) with hhr
  have hGr : ∀ r : ℝ, Ga r = (gr r : ℂ) := fun r => by
    rw [hGa, hgr]
    simp only [series, term, Complex.ofReal_tsum]
    push_cast; rfl
  have hHr : ∀ r : ℝ, H r = (hr r : ℂ) := fun r => by
    rw [hH, hhr]
    simp only [series, term, Complex.ofReal_tsum]
    push_cast; rfl
  have hhr_top : Tendsto hr (𝓝[<] 1) atTop := radial_tendsto G.le_n hb0 hbB G.div
  have hgr_top : Tendsto gr (𝓝[<] 1) atTop := by
    refine radial_tendsto G.le_n (fun k => (G.a_pos k).le) hB ?_
    exact tendsto_atTop_mono (fun N => Finset.sum_le_sum fun k _ => hba k) G.div
  have hIoo : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := Ioo_mem_nhdsLT zero_lt_one
  have hrn : ∀ r : ℝ, 0 < r → r < 1 → ∀ x : ℂ, ‖x‖ = 1 → ‖x * (r : ℂ)‖ < 1 :=
    fun r h0 h1 x hx => by rw [norm_mul, hx, one_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have hHle : ∀ r : ℝ, 0 < r → r < 1 → ∀ x : ℂ, ‖x‖ = 1 → ‖H (x * r)‖ ≤ hr r := by
    intro r h0 h1 x hx
    have hs := summable_norm_term G.le_n hbC (hrn r h0 h1 x hx)
    refine (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr fun k => ?_)
    rw [term, norm_mul, norm_pow, norm_mul, hx, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (hb0 k)]
  have hrle : ∀ r : ℝ, 0 < r → r < 1 → hr r ≤ gr r := by
    intro r h0 h1
    have hsg : Summable fun k => a k * r ^ n (k + 1) := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (G.a_pos k).le (pow_nonneg h0.le _))
        (fun k => ?_) ((summable_geometric_of_lt_one h0.le h1).mul_left B)
      exact mul_le_mul (hB k) (pow_le_pow_of_le_one h0.le h1.le (G.le_n k)) (pow_nonneg h0.le _) hB0
    refine Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (hba k)
      (pow_nonneg h0.le _)) ?_ hsg
    exact Summable.of_nonneg_of_le (fun k => mul_nonneg (hb0 k) (pow_nonneg h0.le _))
      (fun k => mul_le_mul_of_nonneg_right (hba k) (pow_nonneg h0.le _)) hsg
  -- a rotated point of the disc away from `1`
  have hKmem : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ∀ ε : ℝ, ε ≤ ‖y - x‖ → ∀ r : ℝ, 0 < r → r < 1 →
      conj x * ((r : ℂ) * y) ∈ Kset (ε / 2) := by
    intro x y hx hy ε hε r h0 h1
    have hry : ‖(r : ℂ) * y‖ = r := by
      rw [norm_mul, hy, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨by rw [norm_mul, RCLike.norm_conj, hx, one_mul, hry]; exact h1.le, ?_⟩
    have hxx : conj x * x = 1 := by
      rw [Complex.conj_mul', hx]; simp
    have e : 1 - conj x * ((r : ℂ) * y) = conj x * (x - r * y) := by
      rw [mul_sub, hxx]
    rw [e, norm_mul, RCLike.norm_conj, hx, one_mul]
    have d1 : 1 - r ≤ ‖x - r * y‖ := by
      have := norm_sub_norm_le x (r * y)
      rwa [hx, hry] at this
    have d2 : ‖y - x‖ ≤ (1 - r) + ‖x - r * y‖ := by
      have e2 : y - x = ((1 - r : ℝ) : ℂ) * y - (x - r * y) := by push_cast; ring
      rw [e2]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, hy, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hS1 : ∀ x ∈ S, ‖x‖ = 1 := by
    rintro x (rfl | ⟨j, -, rfl⟩)
    exacts [hξ, hζ j]
  -- the atoms are singular
  have hsing : ∀ x ∈ S, IsSingularRadius F x := by
    intro x hx
    refine ⟨hS1 x hx, fun ε hε C => ?_⟩
    suffices h : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ C < ‖F ((r : ℂ) * x)‖ from
      ⟨x, hS1 x hx, by simpa using hε, h⟩
    by_cases hx0 : x = ξ0
    · subst hx0
      obtain ⟨r, ⟨h0, h1⟩, hr'⟩ :=
        (hIoo.and (hgr_top.eventually_gt_atTop (2 * C))).exists
      refine ⟨r, h0, h1, ?_⟩
      have hz : ‖(r : ℂ) * x‖ < 1 := by rw [mul_comm]; exact hrn r h0 h1 x hξ
      obtain ⟨hs, he⟩ := hsplit _ hz
      have hcx : conj x * x = 1 := by rw [Complex.conj_mul', hξ]; simp
      have e1 : conj x * ((r : ℂ) * x) = r := by
        rw [mul_left_comm, hcx, mul_one]
      have htail : ‖∑' j, (w j : ℂ) * H (conj (ζ j) * ((r : ℂ) * x))‖ ≤ 1 / 2 * hr r := by
        have hle : ∀ j, ‖(w j : ℂ) * H (conj (ζ j) * ((r : ℂ) * x))‖ ≤ w j * hr r := by
          intro j
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 j), mul_left_comm (conj (ζ j)),
            mul_comm (r : ℂ)]
          refine mul_le_mul_of_nonneg_left (hHle r h0 h1 _ ?_) (hw0 j)
          rw [norm_mul, RCLike.norm_conj, hζ, one_mul, hξ]
        have hsn : Summable fun j => ‖(w j : ℂ) * H (conj (ζ j) * ((r : ℂ) * x))‖ := hs.norm
        refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hle (hw.mul_right _)).trans ?_)
        rw [tsum_mul_right]
        exact mul_le_mul_of_nonneg_right hw2 (tsum_nonneg fun k =>
          mul_nonneg (hb0 k) (pow_nonneg h0.le _))
      rw [he, e1, hGr]
      have h3 := norm_le_add_norm_add (gr r : ℂ)
        (∑' j, (w j : ℂ) * H (conj (ζ j) * ((r : ℂ) * x)))
      rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun k =>
        mul_nonneg (G.a_pos k).le (pow_nonneg h0.le _))] at h3
      have := hrle r h0 h1
      linarith
    · obtain ⟨j0, hj0, rfl⟩ := hx.resolve_left hx0
      set x := ζ j0 with hxdef
      have hxn : ‖x‖ = 1 := hζ j0
      set W := ∑' j, if ζ j = x then w j else 0 with hW
      have hWs : Summable fun j => if ζ j = x then w j else 0 :=
        Summable.of_nonneg_of_le (fun j => by split_ifs <;> simp [hw0])
          (fun j => by split_ifs <;> simp [hw0]) hw
      have hW0 : 0 < W := by
        refine lt_of_lt_of_le hj0 ?_
        have := hWs.le_tsum j0 (fun j _ => by split_ifs <;> simp [hw0])
        rwa [ite_eq_left hxdef.symm] at this
      have hlim : Tendsto (fun r : ℝ => ∑' j, (w j : ℂ) * H (conj (ζ j) * ((r : ℂ) * x)) / hr r)
          (𝓝[<] 1) (𝓝 (∑' j, ((if ζ j = x then w j else 0 : ℝ) : ℂ))) := by
        refine tendsto_tsum_of_dominated_convergence (bound := w) hw (fun j => ?_) ?_
        · split_ifs with hj
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [hhr_top.eventually_gt_atTop 0] with r hr0
            have e : conj (ζ j) * ((r : ℂ) * x) = r := by
              rw [hj, mul_left_comm, Complex.conj_mul', hxn]; simp
            rw [e, hHr, mul_div_cancel_right₀]
            exact_mod_cast hr0.ne'
          · have hd : 0 < ‖x - ζ j‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hj))
            obtain ⟨C', hC'⟩ := limitFn_bounded hUb (half_pos hd)
            rw [Complex.ofReal_zero]
            refine squeeze_zero_norm' (a := fun r => w j * C' * (hr r)⁻¹) ?_ ?_
            · filter_upwards [hIoo, hhr_top.eventually_gt_atTop 0] with r h01 hr0
              have hm := hKmem (ζ j) x (hζ j) hxn _ le_rfl r h01.1 h01.2
              have hlt : ‖conj (ζ j) * ((r : ℂ) * x)‖ < 1 := by
                rw [norm_mul, RCLike.norm_conj, hζ, one_mul, mul_comm]
                exact hrn r h01.1 h01.2 x hxn
              have h2 := hC' _ hm
              rw [limitFn_eq G.le_n hbC hlt] at h2
              rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (hw0 j), Real.norm_of_nonneg hr0.le, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 (hw0 j)) (inv_nonneg.2 hr0.le)
            · simpa using (tendsto_inv_atTop_zero.comp hhr_top).const_mul (w j * C')
        · filter_upwards [hIoo, hhr_top.eventually_gt_atTop 0] with r h01 hr0 j
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (hw0 j), Real.norm_of_nonneg hr0.le, div_le_iff₀ hr0]
          refine mul_le_mul_of_nonneg_left ?_ (hw0 j)
          rw [mul_left_comm (conj (ζ j)), mul_comm (r : ℂ)]
          refine hHle r h01.1 h01.2 _ ?_
          rw [norm_mul, RCLike.norm_conj, hζ, one_mul, hxn]
      rw [← Complex.ofReal_tsum, ← hW] at hlim
      have hd : 0 < ‖x - ξ0‖ := norm_pos_iff.2 (sub_ne_zero.2 hx0)
      obtain ⟨C', hC'⟩ := limitFn_bounded G.uconv (half_pos hd)
      have h2 : ∀ᶠ r : ℝ in 𝓝[<] 1, W / 2 <
          ‖∑' j, (w j : ℂ) * H (conj (ζ j) * ((r : ℂ) * x)) / hr r‖ := by
        refine hlim.norm.eventually_const_lt ?_
        rw [Complex.norm_real, Real.norm_of_nonneg hW0.le]; linarith
      have h3 : ∀ᶠ r : ℝ in 𝓝[<] 1, (C + C') * 2 / W < hr r := hhr_top.eventually_gt_atTop _
      obtain ⟨r, h01, h4, h5, hr0⟩ :=
        (hIoo.and (h2.and (h3.and (hhr_top.eventually_gt_atTop 0)))).exists
      refine ⟨r, h01.1, h01.2, ?_⟩
      have hz : ‖(r : ℂ) * x‖ < 1 := by rw [mul_comm]; exact hrn r h01.1 h01.2 x hxn
      obtain ⟨-, he⟩ := hsplit _ hz
      have hGb : ‖Ga (conj ξ0 * ((r : ℂ) * x))‖ ≤ C' := by
        have hm := hKmem ξ0 x hξ hxn _ le_rfl r h01.1 h01.2
        have hlt : ‖conj ξ0 * ((r : ℂ) * x)‖ < 1 := by
          rw [norm_mul, RCLike.norm_conj, hξ, one_mul]; exact hz
        rw [hGa, ← limitFn_eq G.le_n haC hlt]
        exact hC' _ hm
      rw [tsum_div_const, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        lt_div_iff₀ hr0] at h4
      rw [div_lt_iff₀ hW0] at h5
      have h6 := norm_le_add_norm_add (∑' j, (w j : ℂ) * H (conj (ζ j) * ((r : ℂ) * x)))
        (Ga (conj ξ0 * ((r : ℂ) * x)))
      rw [add_comm (∑' j, _), ← he] at h6
      linarith
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_contra hcl
    rw [Metric.mem_closure_iff] at hcl
    push Not at hcl
    obtain ⟨ε, hε, hfar⟩ := hcl
    have hfar' : ∀ y : ℂ, ‖y - ξ‖ < ε / 2 → ∀ s ∈ S, ε / 2 ≤ ‖y - s‖ := by
      intro y hy s hs
      have h1 := hfar s hs
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub ξ y s
      rw [norm_sub_rev ξ y] at h2
      linarith
    obtain ⟨CG, hCG⟩ := limitFn_bounded G.uconv (show 0 < ε / 2 / 2 by linarith)
    obtain ⟨CH, hCH⟩ := limitFn_bounded hUb (show 0 < ε / 2 / 2 by linarith)
    obtain ⟨y, hy1, hyd, r, h0, h1, hlt⟩ := hx.2 (ε / 2) (half_pos hε) (CG + 1 / 2 * max CH 0)
    have hz : ‖(r : ℂ) * y‖ < 1 := by rw [mul_comm]; exact hrn r h0 h1 y hy1
    have hrot : ∀ u : ℂ, ‖u‖ = 1 → ‖conj u * ((r : ℂ) * y)‖ < 1 := fun u hu => by
      rw [norm_mul, RCLike.norm_conj, hu, one_mul]; exact hz
    obtain ⟨hs, he⟩ := hsplit _ hz
    refine absurd hlt (not_lt.2 ?_)
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hGa, ← limitFn_eq G.le_n haC (hrot _ hξ)]
      exact hCG _ (hKmem ξ0 y hξ hy1 _ (hfar' y hyd ξ0 (mem_insert _ _)) r h0 h1)
    · have hle : ∀ j, ‖(w j : ℂ) * H (conj (ζ j) * ((r : ℂ) * y))‖ ≤ w j * max CH 0 := by
        intro j
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 j)]
        rcases (hw0 j).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) (hw0 j)
        rw [hH, ← limitFn_eq G.le_n hbC (hrot _ (hζ j))]
        exact hCH _ (hKmem (ζ j) y (hζ j) hy1 _
          (hfar' y hyd _ (mem_insert_of_mem _ ⟨j, h, rfl⟩)) r h0 h1)
      have hsn := hs.norm
      refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hle (hw.mul_right _)).trans ?_)
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right hw2 (le_max_right _ _)
  · exact closure_minimal (t := {ξ | IsSingularRadius F ξ}) hsing (isClosed_singular F) hx

end Atoms

/-! ## The conclusions for one support -/

/-- The series with coefficients `c` is analytic and unbounded in the disc, and its set of
singular directions is `E`. -/
structure HasSingularSet (n : ℕ → ℕ) (c : ℕ → ℂ) (E : Set ℂ) : Prop where
  hasSum : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => term n c k z) (series n c z)
  analytic : AnalyticOnNhd ℂ (series n c) {z : ℂ | ‖z‖ < 1}
  unbounded : ∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖series n c z‖
  singular : ∀ ξ : ℂ, IsSingularRadius (series n c) ξ ↔ ξ ∈ E

/-- The positive series with weights `a`: its sum is `G`, convergence is uniform on compact
subsets of the closed disc avoiding `1`, and `1` is its only singular direction. -/
def OneSingular (n : ℕ → ℕ) (a : ℕ → ℝ) (G : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k => term n (fun k => (a k : ℂ)) k z) (G z)) ∧
  (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, ‖z‖ ≤ 1 ∧ z ≠ 1) →
    TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, term n (fun k => (a k : ℂ)) k z)
      G atTop K) ∧
  AnalyticOnNhd ℂ G {z : ℂ | ‖z‖ < 1} ∧
  (∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖G z‖) ∧
  ∀ ξ : ℂ, IsSingularRadius G ξ ↔ ξ = 1

lemma singular_congr {F G : ℂ → ℂ} (h : ∀ z : ℂ, ‖z‖ < 1 → F z = G z) (ξ : ℂ) :
    IsSingularRadius F ξ ↔ IsSingularRadius G ξ := by
  have key : ∀ (u : ℂ) (r : ℝ), ‖u‖ = 1 → 0 < r → r < 1 → F ((r : ℂ) * u) = G ((r : ℂ) * u) := by
    intro u r hu h0 h1
    refine h _ ?_
    rwa [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
  constructor <;> intro ⟨hξ, hs⟩ <;> refine ⟨hξ, fun ε hε B => ?_⟩ <;>
    obtain ⟨u, hu, hd, r, h0, h1, hB⟩ := hs ε hε B <;>
    refine ⟨u, hu, hd, r, h0, h1, ?_⟩
  · rwa [← key u r hu h0 h1]
  · rwa [key u r hu h0 h1]

lemma hasSingularSet_atoms {n : ℕ → ℕ} {a h : ℕ → ℝ} (G : Good n a h) {ξ0 : ℂ} {w : ℕ → ℝ}
    {ζ : ℕ → ℂ} (hξ : ‖ξ0‖ = 1) (hw0 : ∀ j, 0 ≤ w j) (hw : Summable w)
    (hw2 : ∑' j, w j ≤ 1 / 2) (hζ : ∀ j, ‖ζ j‖ = 1) {E : Set ℂ}
    (hE : closure (insert ξ0 {x | ∃ j, 0 < w j ∧ ζ j = x}) = E) :
    HasSingularSet n (atomCoef n a h ξ0 w ζ) E := by
  obtain ⟨B, hB⟩ := G.a_bdd
  have hcB : ∀ k, ‖atomCoef n a h ξ0 w ζ k‖ ≤ 2 * B := fun k => by
    have h1 := (atomCoef_bounds G hξ hw0 hw hw2 hζ k).2
    have h2 := mul_le_of_le_one_right (G.a_pos k).le (G.h_le k)
    have := hB k
    have := (G.a_pos k).le
    linarith
  have hsing := atoms_singular G hξ hw0 hw hw2 hζ
  refine ⟨fun z hz => hasSum_series G.le_n hcB hz, analytic_series G.le_n hcB, fun C => ?_,
    fun ξ => by rw [hsing, hE]⟩
  have h0 : IsSingularRadius (series n (atomCoef n a h ξ0 w ζ)) ξ0 :=
    (hsing ξ0).2 (subset_closure (mem_insert _ _))
  obtain ⟨u, hu, -, r, hr0, hr1, hC⟩ := h0.2 1 one_pos C
  refine ⟨(r : ℂ) * u, ?_, hC⟩
  rwa [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]

lemma oneSingular_of_good {n : ℕ → ℕ} {a h : ℕ → ℝ} (G : Good n a h) :
    OneSingular n a (limitFn n a) := by
  obtain ⟨B, hB⟩ := G.a_bdd
  have haC : ∀ k, ‖(a k : ℂ)‖ ≤ B := fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (G.a_pos k).le]; exact hB k
  have heq : ∀ z : ℂ, ‖z‖ < 1 → limitFn n a z = series n (fun k => (a k : ℂ)) z :=
    fun z hz => limitFn_eq G.le_n haC hz
  have hatom : atomCoef n a h 1 (fun _ => 0) (fun _ => 1) = fun k => (a k : ℂ) := by
    funext k
    simp [atomCoef]
  have hS : HasSingularSet n (fun k => (a k : ℂ)) {1} := by
    rw [← hatom]
    refine hasSingularSet_atoms G norm_one (fun _ => le_rfl) summable_zero (by simp) (fun _ => norm_one) ?_
    simp
  refine ⟨fun z hz => ?_, fun K hK hK1 => ?_, ?_, fun C => ?_, fun ξ => ?_⟩
  · rw [heq z hz]; exact hS.hasSum z hz
  · obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, K ⊆ Kset δ := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, empty_subset _⟩
      obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne (f := fun z : ℂ => ‖1 - z‖)
        (Continuous.continuousOn (by fun_prop))
      exact ⟨‖1 - x‖, norm_pos_iff.2 (sub_ne_zero.2 (hK1 x hx).2.symm),
        fun z hz => ⟨(hK1 z hz).1, hmin hz⟩⟩
    exact (uconv_limitFn G.uconv hδ).mono hsub
  · refine hS.analytic.congr ?_ fun z hz => (heq z hz).symm
    exact isOpen_lt continuous_norm continuous_const
  · obtain ⟨z, hz, h⟩ := hS.unbounded C
    exact ⟨z, hz, by rwa [heq z hz]⟩
  · rw [singular_congr heq, hS.singular, mem_singleton_iff]

/-- A dense sequence in a nonempty closed subset of the circle. -/
lemma exists_dense_in {E : Set ℂ} (hne : E.Nonempty) (hE : IsClosed E) :
    ∃ ζ : ℕ → ℂ, (∀ j, ζ j ∈ E) ∧ closure (range ζ) = E := by
  have : Nonempty E := hne.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  refine ⟨fun j => (u j : ℂ), fun j => (u j).2, Subset.antisymm ?_ fun x hx => ?_⟩
  · exact closure_minimal (range_subset_iff.2 fun j => (u j).2) hE
  · have h := image_closure_subset_closure_image (s := range u)
      (continuous_subtype_val : Continuous ((↑) : E → ℂ))
    rw [← range_comp] at h
    exact h ⟨⟨x, hx⟩, hu _, rfl⟩

/-- Every nonempty closed subset of the circle is a singular set on the given support. -/
lemma realize_closed {n : ℕ → ℕ} {a h : ℕ → ℝ} (G : Good n a h) (E : Set ℂ) (hne : E.Nonempty)
    (hE : IsClosed E) (hs : E ⊆ sphere 0 1) :
    ∃ c : ℕ → ℂ, (∀ k, a k - a k * h k / 2 ≤ ‖c k‖ ∧ ‖c k‖ ≤ a k + a k * h k / 2) ∧
      HasSingularSet n c E := by
  obtain ⟨ζ, hζE, hd⟩ := exists_dense_in hne hE
  have hζ : ∀ j, ‖ζ j‖ = 1 := fun j => by simpa using hs (hζE j)
  have hξ : ‖ζ 0‖ = 1 := hζ 0
  set w : ℕ → ℝ := fun j => 1 / 4 * (1 / 2) ^ j with hwdef
  have hw0 : ∀ j, 0 < w j := fun j => by positivity
  have hw : Summable w := summable_geometric_two.mul_left _
  have hw2 : ∑' j, w j ≤ 1 / 2 := by
    rw [hwdef, tsum_mul_left, tsum_geometric_two]; norm_num
  refine ⟨atomCoef n a h (ζ 0) w ζ,
    atomCoef_bounds G hξ (fun j => (hw0 j).le) hw hw2 hζ,
    hasSingularSet_atoms G hξ (fun j => (hw0 j).le) hw hw2 hζ ?_⟩
  have : insert (ζ 0) {x | ∃ j, 0 < w j ∧ ζ j = x} = range ζ := by
    ext x
    simp only [mem_insert_iff, mem_ofPred_eq, hw0, true_and, mem_range]
    exact ⟨fun h => h.elim (fun h => ⟨0, h.symm⟩) id, Or.inr⟩
  rw [this, hd]

/-- The symmetric closed sets containing `1` are singular sets with positive coefficients. -/
lemma realize_positive {n : ℕ → ℕ} {a h : ℕ → ℝ} (G : Good n a h) (E : Set ℂ) (h1 : (1 : ℂ) ∈ E)
    (hE : IsClosed E) (hs : E ⊆ sphere 0 1) (hconj : ∀ ξ ∈ E, conj ξ ∈ E) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k ∧ a k - a k * h k / 2 ≤ c k ∧ c k ≤ a k + a k * h k / 2) ∧
      HasSingularSet n (fun k => (c k : ℂ)) E := by
  obtain ⟨ζ, hζE, hd⟩ := exists_dense_in ⟨1, h1⟩ hE
  have hζ : ∀ j, ‖ζ j‖ = 1 := fun j => by simpa using hs (hζE j)
  set ζ' : ℕ → ℂ := fun i => if i % 2 = 0 then ζ (i / 2) else conj (ζ (i / 2)) with hζ'def
  set w : ℕ → ℝ := fun i => 1 / 8 * (1 / 2) ^ (i / 2) with hwdef
  have hw0 : ∀ i, 0 < w i := fun i => by positivity
  have we : ∀ j, w (2 * j) = 1 / 8 * (1 / 2) ^ j := fun j => by
    simp only [hwdef]; rw [show 2 * j / 2 = j by omega]
  have wo : ∀ j, w (2 * j + 1) = 1 / 8 * (1 / 2) ^ j := fun j => by
    simp only [hwdef]; rw [show (2 * j + 1) / 2 = j by omega]
  have ze : ∀ j, ζ' (2 * j) = ζ j := fun j => by
    simp only [hζ'def]; rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]
  have zo : ∀ j, ζ' (2 * j + 1) = conj (ζ j) := fun j => by
    simp only [hζ'def]; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
  have hg : Summable fun j : ℕ => (1 / 8 : ℝ) * (1 / 2) ^ j := summable_geometric_two.mul_left _
  have hge : Summable fun j => w (2 * j) := hg.congr fun j => (we j).symm
  have hgo : Summable fun j => w (2 * j + 1) := hg.congr fun j => (wo j).symm
  have hw : Summable w := Summable.even_add_odd hge hgo
  have hw2 : ∑' j, w j ≤ 1 / 2 := by
    rw [← tsum_even_add_odd hge hgo, tsum_congr we, tsum_congr wo, tsum_mul_left,
      tsum_geometric_two]
    norm_num
  have hζ' : ∀ i, ‖ζ' i‖ = 1 := fun i => by
    simp only [hζ'def]; split_ifs
    · exact hζ _
    · rw [RCLike.norm_conj]; exact hζ _
  have hw0' : ∀ i, 0 ≤ w i := fun i => (hw0 i).le
  have hsing : HasSingularSet n (atomCoef n a h 1 w ζ') E := by
    refine hasSingularSet_atoms G norm_one hw0' hw hw2 hζ' ?_
    have hsub : insert 1 {x | ∃ j, 0 < w j ∧ ζ' j = x} ⊆ E := by
      rintro x (rfl | ⟨j, -, rfl⟩)
      · exact h1
      simp only [hζ'def]; split_ifs
      · exact hζE _
      · exact hconj _ (hζE _)
    refine Subset.antisymm (closure_minimal hsub hE) ?_
    rw [← hd]
    refine closure_mono (range_subset_iff.2 fun j => ?_)
    exact mem_insert_of_mem _ ⟨2 * j, hw0 _, ze j⟩
  have hreal : ∀ k, (atomCoef n a h 1 w ζ' k).im = 0 := by
    intro k
    set e := n (k + 1) with he
    have hs' := (norm_atom_sum hw0' hw hw2 hζ' e).1
    have hsum : conj (∑' i, (w i : ℂ) * conj (ζ' i) ^ e) = ∑' i, (w i : ℂ) * conj (ζ' i) ^ e := by
      have hs2 : Summable fun j => ((1 / 8 * (1 / 2) ^ j : ℝ) : ℂ) * conj (ζ j) ^ e := by
        have := hs'.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
        exact this.congr fun j => by simp only [Function.comp, we, ze]
      have hs3 : Summable fun j => ((1 / 8 * (1 / 2) ^ j : ℝ) : ℂ) * ζ j ^ e := by
        have h2 : Function.Injective fun j : ℕ => 2 * j + 1 := fun x y h => by
          simp only at h; omega
        have := hs'.comp_injective h2
        exact this.congr fun j => by simp only [Function.comp, wo, zo, RCLike.conj_conj]
      have ee : ∀ j, (w (2 * j) : ℂ) * conj (ζ' (2 * j)) ^ e
          = ((1 / 8 * (1 / 2) ^ j : ℝ) : ℂ) * conj (ζ j) ^ e := fun j => by rw [we, ze]
      have oo : ∀ j, (w (2 * j + 1) : ℂ) * conj (ζ' (2 * j + 1)) ^ e
          = ((1 / 8 * (1 / 2) ^ j : ℝ) : ℂ) * ζ j ^ e := fun j => by
        rw [wo, zo, RCLike.conj_conj]
      have hsplit : ∑' i, (w i : ℂ) * conj (ζ' i) ^ e
          = (∑' j, ((1 / 8 * (1 / 2) ^ j : ℝ) : ℂ) * conj (ζ j) ^ e)
            + ∑' j, ((1 / 8 * (1 / 2) ^ j : ℝ) : ℂ) * ζ j ^ e := by
        rw [← tsum_even_add_odd (hs2.congr fun j => (ee j).symm) (hs3.congr fun j => (oo j).symm),
          tsum_congr ee, tsum_congr oo]
      rw [hsplit, map_add, Complex.conj_tsum, Complex.conj_tsum, add_comm]
      congr 1 <;> exact tsum_congr fun j => by
        simp only [map_mul, map_pow, Complex.conj_ofReal, RCLike.conj_conj]
    have him := Complex.conj_eq_iff_im.1 hsum
    unfold atomCoef
    rw [← he, map_one, one_pow, Complex.im_ofReal_mul, Complex.add_im, Complex.one_im,
      Complex.im_ofReal_mul, him]
    ring
  set c : ℕ → ℝ := fun k => (atomCoef n a h 1 w ζ' k).re with hcdef
  have hcc : (fun k => (c k : ℂ)) = atomCoef n a h 1 w ζ' :=
    funext fun k => Complex.ext (by simp [hcdef]) (by simp [hreal k])
  refine ⟨c, fun k => ?_, hcc ▸ hsing⟩
  have h2 := norm_atomCoef_sub (ξ0 := 1) G hw0' hw hw2 hζ' k
  rw [map_one, one_pow, mul_one, ← congrFun hcc k, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le] at h2
  have h3 := mul_le_of_le_one_right (G.a_pos k).le (G.h_le k)
  have h4 := G.a_pos k
  exact ⟨by linarith [h2.1], by linarith [h2.1], by linarith [h2.2]⟩

/-! ## Exponential growth of the exponents -/

/-- Infimum of the gap roots over positive indices separated by more than `m`. -/
noncomputable def gapRootInf (n : ℕ → ℕ) (m : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ j k : ℕ, 0 < j ∧ j + m < k ∧
    x = Real.rpow ((n k : ℝ) - (n j : ℝ)) (1 / ((k : ℝ) - (j : ℝ)))}

/-- The properties (1) and (2) of the exponents, and the condition for every pair. -/
structure GapSequence (η : ℝ) (n : ℕ → ℕ) : Prop where
  zero : n 0 = 0
  strictMono : StrictMono n
  gap : ∀ k : ℕ, η ^ (k + 1) < (n (k + 1) : ℝ) - (n k : ℝ)
  pairs : ∀ j k : ℕ, j < k → η ^ (k - j) < (n k : ℝ) - (n j : ℝ)
  root : Tendsto (fun k : ℕ => Real.rpow (n (k + 1) : ℝ) (1 / ((k : ℝ) + 1))) atTop (𝓝 η)
  liminf : Tendsto (gapRootInf n) atTop (𝓝 η)

lemma gapSequence_of {η : ℝ} (hη : 1 < η) {n : ℕ → ℕ} (h0 : n 0 = 0)
    (hgap : ∀ k : ℕ, η ^ (k + 1) < (n (k + 1) : ℝ) - (n k : ℝ))
    (g : ℕ → ℝ) (hg : Tendsto (fun k => g k / k) atTop (𝓝 0))
    (hlog : ∀ᶠ k : ℕ in atTop, Real.log (n k) ≤ k * Real.log η + g k) : GapSequence η n := by
  have hη0 : 0 < η := by linarith
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k => by
    have h1 := hgap k
    have h2 : (0 : ℝ) < η ^ (k + 1) := by positivity
    have : (n k : ℝ) < n (k + 1) := by linarith
    exact_mod_cast this
  have hpairs : ∀ j k : ℕ, j < k → η ^ (k - j) < (n k : ℝ) - (n j : ℝ) := by
    intro j k hjk
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have h1 : (n j : ℝ) ≤ n i := by exact_mod_cast hmono.monotone (by omega : j ≤ i)
    have h2 := hgap i
    have h3 : η ^ (i + 1 - j) ≤ η ^ (i + 1) := pow_le_pow_right₀ hη.le (Nat.sub_le _ _)
    linarith
  have hlow : ∀ k, 0 < k → η ^ k < (n k : ℝ) := by
    intro k hk
    have := hpairs 0 k hk
    simpa [h0] using this
  have hroot : Tendsto (fun k : ℕ => (n k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 η) := by
    have hup : Tendsto (fun k : ℕ => Real.exp (Real.log η + g k / k)) atTop (𝓝 η) := by
      have := (tendsto_const_nhds (x := Real.log η)).add hg
      rw [add_zero] at this
      have := (Real.continuous_exp.tendsto _).comp this
      rwa [Real.exp_log hη0] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 := Real.rpow_le_rpow (by positivity) (hlow k hk).le
        (show (0 : ℝ) ≤ 1 / k by positivity)
      rw [← Real.rpow_natCast η k, ← Real.rpow_mul hη0.le, mul_one_div_cancel hk'.ne',
        Real.rpow_one] at h1
      exact h1
    · filter_upwards [eventually_gt_atTop 0, hlog] with k hk hl
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hn0 : (0 : ℝ) < n k := lt_trans (by positivity) (hlow k hk)
      rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp, mul_one_div, div_le_iff₀ hk', add_mul,
        div_mul_cancel₀ _ hk'.ne', mul_comm (Real.log η)]
      exact hl
  refine ⟨h0, hmono, hgap, hpairs, ?_, ?_⟩
  · have := hroot.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    rfl
  -- the liminf
  have hlowx : ∀ j k : ℕ, j < k →
      η ≤ ((n k : ℝ) - n j) ^ (1 / ((k : ℝ) - j)) := by
    intro j k hjk
    have hd : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by
      have : 0 < k - j := by omega
      exact_mod_cast this
    have h1 := Real.rpow_le_rpow (by positivity) (hpairs j k hjk).le
      (show (0 : ℝ) ≤ 1 / ((k - j : ℕ) : ℝ) by positivity)
    rw [← Real.rpow_natCast η (k - j), ← Real.rpow_mul hη0.le, mul_one_div_cancel hd.ne',
      Real.rpow_one, Nat.cast_sub hjk.le] at h1
    exact h1
  have hbdd : ∀ d : ℕ, BddBelow {x : ℝ | ∃ j k : ℕ, 0 < j ∧ j + d < k ∧
      x = Real.rpow ((n k : ℝ) - (n j : ℝ)) (1 / ((k : ℝ) - (j : ℝ)))} := by
    intro d
    refine ⟨η, ?_⟩
    rintro x ⟨j, k, -, hjk, rfl⟩
    exact hlowx j k (by omega)
  have hsq : Tendsto (fun k : ℕ => Nat.sqrt k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun k hk => Nat.le_sqrt.2 hk⟩
  have hratio : Tendsto (fun k : ℕ => (Nat.sqrt k : ℝ) / k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((Nat.sqrt k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsq)
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hs : 0 < Nat.sqrt k := Nat.sqrt_pos.2 hk
    have hs' : (0 : ℝ) < Nat.sqrt k := by exact_mod_cast hs
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [inv_eq_one_div, div_le_div_iff₀ hk' hs', one_mul]
    exact_mod_cast Nat.sqrt_le k
  have hup : Tendsto (fun k : ℕ =>
      ((n k : ℝ) ^ (1 / (k : ℝ))) ^ (1 - (Nat.sqrt k : ℝ) / k)⁻¹) atTop (𝓝 η) := by
    have h1 : Tendsto (fun k : ℕ => (1 - (Nat.sqrt k : ℝ) / k)⁻¹) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).inv₀ (by norm_num)
      simpa using this
    have := hroot.rpow h1 (Or.inl hη0.ne')
    rwa [Real.rpow_one] at this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hup.eventually_lt_const (show η < η + ε by linarith))
  refine ⟨0, fun d _ => ?_⟩
  set k := max N (2 * d + 4) with hk
  set j := Nat.sqrt k with hj
  have hk4 : 4 ≤ k := by omega
  have hj0 : 0 < j := Nat.sqrt_pos.2 (by omega)
  have hj2 : 2 * j ≤ k := by
    have h1 : j * j ≤ k := Nat.sqrt_le k
    have h2 : 2 ≤ j := Nat.le_sqrt.2 (by omega)
    exact (Nat.mul_le_mul_right j h2).trans h1
  have hjk : j + d < k := by omega
  have hmem : ((n k : ℝ) - n j) ^ (1 / ((k : ℝ) - j)) ∈
      {x : ℝ | ∃ j k : ℕ, 0 < j ∧ j + d < k ∧
        x = Real.rpow ((n k : ℝ) - (n j : ℝ)) (1 / ((k : ℝ) - (j : ℝ)))} :=
    ⟨j, k, hj0, hjk, rfl⟩
  have h1 : gapRootInf n d ≤ ((n k : ℝ) - n j) ^ (1 / ((k : ℝ) - j)) := csInf_le (hbdd d) hmem
  have h2 : η ≤ gapRootInf n d := by
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro x ⟨j', k', -, h, rfl⟩
    exact hlowx j' k' (by omega)
  have hk' : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hjk' : (0 : ℝ) < (k : ℝ) - j := by
    have : (j : ℝ) < k := by
      have : j < k := by omega
      exact_mod_cast this
    linarith
  have h3 : ((n k : ℝ) - n j) ^ (1 / ((k : ℝ) - j))
      ≤ ((n k : ℝ) ^ (1 / (k : ℝ))) ^ (1 - (j : ℝ) / k)⁻¹ := by
    have hnjk : (0 : ℝ) ≤ (n k : ℝ) - n j := by
      have := hpairs j k (by omega)
      have : (0 : ℝ) < η ^ (k - j) := by positivity
      linarith
    have e : 1 / (k : ℝ) * (1 - (j : ℝ) / k)⁻¹ = 1 / ((k : ℝ) - j) := by
      have := hk'.ne'
      have := hjk'.ne'
      field_simp
    rw [← Real.rpow_mul (Nat.cast_nonneg _), e]
    exact Real.rpow_le_rpow hnjk (by simp) (by positivity)
  have h4 := h3.trans_lt (hN k (le_max_left _ _))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Theorem 1 -/

/-- Block sizes `3 ^ ⌊log₃ (b + 1)⌋` for the block number `b + 1`. -/
def m1 (b : ℕ) : ℕ := Nat.log 3 (b + 1)

/-- The exponents (5). -/
noncomputable def n1 (η : ℝ) : ℕ → ℕ :=
  expo m1 (fun _ _ => 0) (fun b y => y + ⌈η ^ Ncum m1 (b + 1)⌉₊ + m1 b + 1)

lemma len1 (b : ℕ) : b + 1 < 3 * 3 ^ m1 b ∧ 3 ^ m1 b ≤ b + 1 := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (b + 1)
  rw [Nat.succ_eq_add_one, pow_succ'] at h1
  exact ⟨h1, Nat.pow_log_le_self 3 (Nat.succ_ne_zero b)⟩

lemma N1_lower (b : ℕ) : b * (b + 1) ≤ 6 * Ncum m1 b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Ncum_succ]
    have := (len1 b).1
    nlinarith

lemma n1_gap (η : ℝ) (hη : 1 < η) (k : ℕ) :
    η ^ (k + 1) < (n1 η (k + 1) : ℝ) - n1 η k :=
  expo_gap _ _ _ η hη (fun _ _ => by omega) (fun _ _ => by omega) k

lemma n1_gapSequence (η : ℝ) (hη : 1 < η) : GapSequence η (n1 η) := by
  have hη0 : 0 < η := by linarith
  set A : ℕ → ℕ → ℕ := fun _ _ => 0 with hA
  set M : ℕ → ℕ → ℕ := fun b y => y + ⌈η ^ Ncum m1 (b + 1)⌉₊ + m1 b + 1 with hM
  have hn : n1 η = expo m1 A M := rfl
  -- the bound for the last exponent of each block
  have hlast : ∀ b, (last m1 A M b : ℝ) ≤ ((b : ℝ) + 3) ^ (2 * b) * η ^ Ncum m1 b := by
    intro b
    induction b with
    | zero => simp [last, Ncum, cum]
    | succ b ih =>
      set y := last m1 A M b with hy
      set P := η ^ Ncum m1 (b + 1) with hP
      set Q : ℝ := ((b : ℝ) + 4) ^ (2 * b) with hQ
      have hP1 : 1 ≤ P := one_le_pow₀ hη.le
      have hQ1 : 1 ≤ Q := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith)
      have hQP : 1 ≤ Q * P := one_le_mul_of_one_le_of_one_le hQ1 hP1
      have hyP : (y : ℝ) ≤ Q * P := by
        refine ih.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
        · exact pow_le_pow_left₀ (by positivity) (by linarith) _
        · exact pow_le_pow_right₀ hη.le (cum_mono _ (Nat.le_succ b))
      have hL : ((3 ^ m1 b : ℕ) : ℝ) ≤ b + 1 := by exact_mod_cast (len1 b).2
      have hm : m1 b ≤ b := by
        have h1 := (len1 b).2
        have h2 := Nat.lt_pow_self (n := m1 b) (by norm_num : 1 < 3)
        omega
      have hm' : (m1 b : ℝ) ≤ b := by exact_mod_cast hm
      have hd : (dig (3 ^ m1 b - 1) : ℝ) ≤ b := by
        have := dig_le (m1 b) (3 ^ m1 b - 1) (Nat.sub_lt (by positivity) one_pos)
        exact_mod_cast this.trans hm
      have hceil : (⌈P⌉₊ : ℝ) ≤ P + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hstep : (last m1 A M (b + 1) : ℝ)
          = (3 ^ m1 b : ℕ) * ((y : ℝ) + ⌈P⌉₊ + m1 b + 1) + dig (3 ^ m1 b - 1) := by
        rw [last]
        simp only [hA, hM, ← hP]
        push_cast; ring
      rw [hstep]
      have hPQ : P ≤ Q * P := le_mul_of_one_le_left (by positivity) hQ1
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      have hbr : (y : ℝ) + ⌈P⌉₊ + m1 b + 1 ≤ ((b : ℝ) + 4) * (Q * P) := by
        have h1 : (b : ℝ) + 2 ≤ (b + 2) * (Q * P) := le_mul_of_one_le_right (by linarith) hQP
        linear_combination hyP + hceil + hm' + hPQ + h1
      have h1 : ((3 ^ m1 b : ℕ) : ℝ) * ((y : ℝ) + ⌈P⌉₊ + m1 b + 1) + dig (3 ^ m1 b - 1)
          ≤ ((b : ℝ) + 1) * (((b : ℝ) + 4) * (Q * P)) + b :=
        add_le_add (mul_le_mul hL hbr (by positivity) (by positivity)) hd
      have h2 : (b : ℝ) ≤ b * (Q * P) := le_mul_of_one_le_right hb0 hQP
      have e : ((b + 1 : ℕ) : ℝ) + 3 = b + 4 := by push_cast; ring
      rw [e, show 2 * (b + 1) = 2 * b + 2 by ring, pow_add, ← hQ]
      have h3 : 0 ≤ (2 * (b : ℝ) + 12) * (Q * P) := by positivity
      linear_combination h1 + h2 + h3
  set g : ℕ → ℝ := fun k => 2 * ((blk m1 k : ℝ) + 1) * Real.log ((blk m1 k : ℝ) + 4)
    + ((blk m1 k : ℝ) + 1) * Real.log η with hg
  -- position of `k` relative to its block
  have hpos : ∀ k, 0 < k → ∃ b, blk m1 (k - 1) = b ∧ k ≤ Ncum m1 (b + 1) ∧
      Ncum m1 (b + 1) ≤ k + b ∧ b * (b + 1) ≤ 6 * k := by
    intro k hk
    obtain ⟨b, j, hj, hkj, hb⟩ := index_split m1 (k - 1)
    have h1 := (len1 b).2
    have h2 := N1_lower b
    refine ⟨b, hb, ?_, ?_, ?_⟩ <;> (try rw [Ncum_succ]) <;> omega
  have hlogk : ∀ k, 0 < k → Real.log (n1 η k) ≤ k * Real.log η
      + (2 * ((blk m1 (k-1) : ℝ) + 1) * Real.log ((blk m1 (k-1) : ℝ) + 4)
        + (blk m1 (k-1) : ℝ) * Real.log η) := by
    intro k hk
    obtain ⟨b, hb, h1, h2, -⟩ := hpos k hk
    have hgs : StrictMono (n1 η) := strictMono_nat_of_lt_succ fun i => by
      have h1 := n1_gap η hη i
      have h2 : (0 : ℝ) < η ^ (i + 1) := by positivity
      have : (n1 η i : ℝ) < n1 η (i + 1) := by linarith
      exact_mod_cast this
    have hk0 : 0 < n1 η k := lt_of_le_of_lt (Nat.zero_le _) (hgs hk)
    have hle : n1 η k ≤ last m1 A M (b + 1) := by
      rw [hn, ← expo_Ncum]
      exact hgs.monotone h1
    have h3 : (n1 η k : ℝ) ≤ ((b : ℝ) + 4) ^ (2 * (b + 1)) * η ^ Ncum m1 (b + 1) := by
      have := hlast (b + 1)
      rw [show ((b + 1 : ℕ) : ℝ) + 3 = b + 4 by push_cast; ring] at this
      exact le_trans (by exact_mod_cast hle) this
    have hb4 : (0 : ℝ) < (b : ℝ) + 4 := by positivity
    have h4 := Real.log_le_log (by exact_mod_cast hk0) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h4
    have h5 : (Ncum m1 (b + 1) : ℝ) ≤ k + b := by exact_mod_cast h2
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.log_pos hη).le
    rw [hb]
    push_cast at h4
    linear_combination h4 + h6
  refine gapSequence_of hη (h0 := rfl) (n1_gap η hη)
    (fun k => 2 * ((blk m1 (k-1) : ℝ) + 1) * Real.log ((blk m1 (k-1) : ℝ) + 4)
        + (blk m1 (k-1) : ℝ) * Real.log η) ?_ ?_
  · have hbt : Tendsto (fun k => blk m1 (k - 1)) atTop atTop :=
      (tendsto_loc (one_le_len m1)).comp (tendsto_sub_atTop_nat 1)
    have hbr : Tendsto (fun k => (blk m1 (k - 1) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hbt
    have hlim : Tendsto (fun x : ℝ => 6 * (2 * Real.log (x + 4) + Real.log η) / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log (x + 4) / x) atTop (𝓝 0) := by
        have h2 := Real.isLittleO_log_id_atTop.comp_tendsto
          (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_id)
        have h3 : (fun x : ℝ => x + 4) =O[atTop] (fun x : ℝ => x) := by
          refine Asymptotics.IsBigO.of_bound 5 ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
          linarith
        exact (h2.trans_isBigO h3).tendsto_div_nhds_zero
      have h4 : Tendsto (fun x : ℝ => 12 * (Real.log (x + 4) / x) + 6 * Real.log η * x⁻¹)
          atTop (𝓝 (12 * 0 + 6 * Real.log η * 0)) :=
        (h1.const_mul 12).add (tendsto_inv_atTop_zero.const_mul _)
      rw [mul_zero, mul_zero, add_zero] at h4
      exact h4.congr fun x => by ring
    have hlη := (Real.log_pos hη).le
    refine squeeze_zero' ?_ ?_ (hlim.comp hbr)
    · refine Eventually.of_forall fun k => ?_
      have : (0 : ℝ) ≤ Real.log ((blk m1 (k-1) : ℝ) + 4) :=
        Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (blk m1 (k-1)); linarith)
      positivity
    · filter_upwards [eventually_gt_atTop 0, hbt.eventually_gt_atTop 0] with k hk hb0
      obtain ⟨b, hb, -, -, h6⟩ := hpos k hk
      rw [hb] at hb0 ⊢
      simp only [Function.comp, hb]
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
      have h7 : (b : ℝ) * (b + 1) ≤ 6 * k := by exact_mod_cast h6
      have hl : (0 : ℝ) ≤ Real.log ((b : ℝ) + 4) := Real.log_nonneg (by linarith)
      rw [div_le_div_iff₀ hk' hb']
      have h8 : 0 ≤ 2 * Real.log ((b : ℝ) + 4) + Real.log η := by positivity
      have h9 := mul_le_mul_of_nonneg_left h7 h8
      have h10 : 0 ≤ (b : ℝ) * b * Real.log η + (b : ℝ) * Real.log η * 0 := by
        rw [mul_zero, add_zero]; positivity
      have h11 : 0 ≤ (b : ℝ) * Real.log η := by positivity
      nlinarith
  · filter_upwards [eventually_gt_atTop 0] with k hk using hlogk k hk

/-- Harmonic weights. -/
noncomputable def a1 (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- The slowly decreasing factor of the series `H`. -/
noncomputable def h1 (k : ℕ) : ℝ := 1 / (1 + Real.log ((k : ℝ) + 1))

lemma n1_uconv (η : ℝ) : UConv (n1 η) a1 := by
  set v : ℕ → ℝ := fun b => 1 / ((Ncum m1 b : ℝ) + 1) with hv
  have hv0 : ∀ b, 0 ≤ v b := fun b => by positivity
  have hvlen : ∀ b, v b * 3 ^ m1 b ≤ 12 / ((b : ℝ) + 1) := by
    intro b
    have h2 : (b : ℝ) * (b + 1) ≤ 6 * Ncum m1 b := by exact_mod_cast N1_lower b
    have h3 : ((3 : ℝ) ^ m1 b) ≤ b + 1 := by exact_mod_cast (len1 b).2
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    simp only [hv]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ b + 1 by positivity)
    nlinarith
  refine uconv_blocks m1 _ _ v hv0 (fun ρ hρ0 hρ1 => ?_) ?_ a1 ?_
  · have hpow : ∀ s : ℕ, 1 ≤ 3 ^ s := fun s => Nat.one_le_pow _ _ (by norm_num)
    refine summable_grouped (fun b => mul_nonneg (hv0 b) (pow_nonneg (by positivity) _))
      (fun s => 3 ^ s - 1) (fun s => ?_) (by simp) (fun s t h => ?_) 24 ρ (by norm_num) hρ0 hρ1
      (fun s => ?_)
    · have := Nat.lt_pow_self (n := s) (by norm_num : 1 < 3); omega
    · exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h) 1
    · have hterm : ∀ b ∈ Finset.Ico (3 ^ s - 1) (3 ^ (s + 1) - 1),
          v b * (3 * ρ) ^ m1 b ≤ 12 / 3 ^ s * ρ ^ s := by
        intro b hb
        rw [Finset.mem_Ico] at hb
        have h0 := hpow s
        have hm : m1 b = s := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
        have h5 := hvlen b
        rw [hm] at h5 ⊢
        rw [mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 _)
        have h6 : (3 : ℝ) ^ s ≤ b + 1 := by exact_mod_cast (show 3 ^ s ≤ b + 1 by omega)
        exact h5.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) h6)
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      have h0 := hpow s
      have hc : (3 ^ (s + 1) - 1) - (3 ^ s - 1) = 2 * 3 ^ s := by rw [pow_succ]; omega
      rw [Nat.card_Ico, hc, nsmul_eq_mul]
      refine le_of_eq ?_
      push_cast
      field_simp
      ring
  · have h12 : Tendsto (fun b : ℕ => 12 * (1 / ((b : ℝ) + 1))) atTop (𝓝 (12 * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 12
    rw [mul_zero] at h12
    refine squeeze_zero (fun b => mul_nonneg (hv0 b) (by positivity)) (fun b => ?_) h12
    rw [mul_one_div]
    exact hvlen b
  · have hdiff : ∀ b j, j < 3 ^ m1 b →
        |a1 (Ncum m1 b + j) - v b| ≤ v b * (v b * 3 ^ m1 b) := by
      intro b j hj
      have hj' : (j : ℝ) ≤ 3 ^ m1 b := by exact_mod_cast hj.le
      set u : ℝ := (Ncum m1 b : ℝ) + 1 with hu
      have hu0 : 0 < u := by positivity
      have e : a1 (Ncum m1 b + j) - v b = -((j : ℝ) / (u * (u + j))) := by
        have h1 : a1 (Ncum m1 b + j) = 1 / (u + j) := by
          simp only [a1, hu]; push_cast; ring_nf
        have h2 : v b = 1 / u := rfl
        have : u + (j : ℝ) ≠ 0 := by positivity
        rw [h1, h2]
        field_simp
        ring
      rw [e, abs_neg, abs_of_nonneg (by positivity)]
      have h2 : v b = 1 / u := rfl
      rw [h2, show 1 / u * (1 / u * 3 ^ m1 b) = (3 : ℝ) ^ m1 b / (u * u) by
        field_simp]
      exact div_le_div₀ (by positivity) hj' (by positivity)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) hu0.le)
    have hsq : Summable fun b : ℕ => 144 * (1 / ((b : ℝ) + 1) ^ 2) := by
      have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      refine (h.congr fun b => ?_).mul_left 144
      push_cast; ring
    have hblock : ∀ b, ∑ j ∈ Finset.range (3 ^ m1 b), |a1 (Ncum m1 b + j) - v (blk m1 (Ncum m1 b + j))|
        ≤ 144 * (1 / ((b : ℝ) + 1) ^ 2) := by
      intro b
      refine (Finset.sum_le_card_nsmul _ _ (v b * (v b * 3 ^ m1 b)) fun j hj => ?_).trans ?_
      · rw [Finset.mem_range] at hj
        rw [blk_add m1 hj]
        exact hdiff b j hj
      · rw [Finset.card_range, nsmul_eq_mul]
        have h := hvlen b
        have h0 : 0 ≤ v b * 3 ^ m1 b := mul_nonneg (hv0 b) (by positivity)
        have h2 := mul_le_mul h h h0 (by positivity)
        refine le_trans (le_of_eq ?_) (h2.trans_eq (by rw [one_div, div_eq_mul_inv, ← inv_pow]; ring))
        push_cast; ring
    refine summable_of_sum_range_le (fun k => abs_nonneg _)
      (c := ∑' b : ℕ, 144 * (1 / ((b : ℝ) + 1) ^ 2)) fun K => ?_
    have hK : K ≤ Ncum m1 K := le_cum (one_le_len m1) K
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
      fun k _ _ => abs_nonneg _).trans ?_
    unfold Ncum
    rw [sum_blocks]
    exact (Finset.sum_le_sum fun b _ => hblock b).trans
      (hsq.sum_le_tsum _ fun b _ => by positivity)

lemma h1_pos (k : ℕ) : 0 < h1 k := by
  have : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) k; linarith)
  unfold h1; positivity

lemma h1_anti : Antitone h1 := by
  intro i j hij
  have h0 : 0 ≤ Real.log ((i : ℝ) + 1) := Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) i; linarith)
  have hle : Real.log ((i : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma h1_tendsto : Tendsto h1 atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 1 + Real.log ((k : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  exact h.inv_tendsto_atTop.congr fun k => by simp [h1]

lemma a1_h1_div : Tendsto (fun N => ∑ k ∈ Finset.range N, a1 k * h1 k) atTop atTop := by
  set f : ℕ → ℝ := fun k => Real.log (1 + Real.log ((k : ℝ) + 1)) with hf
  have hA : ∀ k : ℕ, 1 ≤ 1 + Real.log ((k : ℝ) + 1) := fun k => by
    have : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by
      have := Nat.cast_nonneg (α := ℝ) k; linarith)
    linarith
  have hstep : ∀ k, f (k + 1) - f k ≤ a1 k * h1 k := by
    intro k
    set x : ℝ := (k : ℝ) + 1 with hx
    have hx0 : 0 < x := by positivity
    set A := 1 + Real.log x with hAdef
    set B := 1 + Real.log (x + 1) with hBdef
    have hA0 : 0 < A := lt_of_lt_of_le one_pos (hA k)
    have hfk : f k = Real.log A := rfl
    have hfk1 : f (k + 1) = Real.log B := by
      simp only [hf, hBdef, hx]; push_cast; rfl
    have hAB : B - A ≤ 1 / x := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
      rw [Real.log_div (by positivity) hx0.ne'] at h1
      have h2 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
      simp only [hAdef, hBdef]; linarith
    have hB0 : 0 < B := by
      have : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hx0 (by linarith)
      simp only [hAdef] at hA0
      simp only [hBdef]; linarith
    have h3 := Real.log_le_sub_one_of_pos (show 0 < B / A by positivity)
    rw [Real.log_div hB0.ne' hA0.ne'] at h3
    have h4 : B / A - 1 = (B - A) / A := by field_simp
    have h5 : (B - A) / A ≤ 1 / x / A := div_le_div_of_nonneg_right hAB hA0.le
    have h6 : a1 k * h1 k = 1 / x / A := by
      have : h1 k = 1 / A := rfl
      rw [this, show a1 k = 1 / x from rfl]; ring
    rw [hfk, hfk1, h6]; linarith
  have htel : ∀ N, f N - f 0 ≤ ∑ k ∈ Finset.range N, a1 k * h1 k := by
    intro N
    rw [← Finset.sum_range_sub]
    exact Finset.sum_le_sum fun k _ => hstep k
  have hft : Tendsto f atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)))
  have := tendsto_atTop_add_const_right atTop (-(f 0)) hft
  exact tendsto_atTop_mono (fun N => by rw [← sub_eq_add_neg]; exact htel N) this

lemma good1 (η : ℝ) (hη : 1 < η) : Good (n1 η) a1 h1 := by
  have hgs := n1_gapSequence η hη
  refine ⟨fun k => ?_, fun k => by unfold a1; positivity, ⟨1, fun k => ?_⟩, h1_pos,
    fun k => ?_, h1_anti, n1_uconv η, a1_h1_div⟩
  · exact (Nat.le_succ k).trans (hgs.strictMono.id_le _)
  · unfold a1
    rw [div_le_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) k; linarith
  · have : h1 0 = 1 := by simp [h1]
    exact this ▸ h1_anti (Nat.zero_le k)

/-- **Theorem 1.** For every `η > 1` there is one sequence of exponents with (1) and (2) such that
the harmonic series on it has `1` as its only singular radius, every nonempty closed subset of
the circle is a singular set with `k |c_k| → 1`, and every closed conjugation invariant subset
containing `1` is a singular set with positive coefficients and `k c_k → 1`. -/
theorem theorem_one (η : ℝ) (hη : 1 < η) :
    ∃ n : ℕ → ℕ, GapSequence η n ∧
      (∃ G : ℂ → ℂ, OneSingular n (fun k => 1 / ((k : ℝ) + 1)) G) ∧
      (∀ E : Set ℂ, E.Nonempty → IsClosed E → E ⊆ sphere 0 1 →
        ∃ c : ℕ → ℂ, (∀ k, c k ≠ 0) ∧
          Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ‖c k‖) atTop (𝓝 1) ∧ HasSingularSet n c E) ∧
      (∀ E : Set ℂ, (1 : ℂ) ∈ E → IsClosed E → E ⊆ sphere 0 1 → (∀ ξ ∈ E, conj ξ ∈ E) →
        ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
          Tendsto (fun k : ℕ => ((k : ℝ) + 1) * c k) atTop (𝓝 1) ∧
          HasSingularSet n (fun k => (c k : ℂ)) E) := by
  have G := good1 η hη
  have hlim : ∀ x : ℕ → ℝ, (∀ k, a1 k - a1 k * h1 k / 2 ≤ x k ∧ x k ≤ a1 k + a1 k * h1 k / 2) →
      Tendsto (fun k : ℕ => ((k : ℝ) + 1) * x k) atTop (𝓝 1) := by
    intro x hx
    have hz := h1_tendsto.div_const 2
    rw [zero_div] at hz
    have l := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    have u := (tendsto_const_nhds (x := (1 : ℝ))).add hz
    rw [sub_zero] at l
    rw [add_zero] at u
    have e : ∀ k : ℕ, ((k : ℝ) + 1) * a1 k = 1 := fun k => by
      unfold a1; field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun k => ?_) (fun k => ?_)
    · have := mul_le_mul_of_nonneg_left (hx k).1 (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
      linear_combination this + (h1 k / 2 - 1) * e k
    · have := mul_le_mul_of_nonneg_left (hx k).2 (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
      linear_combination this + (h1 k / 2 + 1) * e k
  refine ⟨n1 η, n1_gapSequence η hη, ⟨_, oneSingular_of_good G⟩, fun E hne hE hs => ?_,
    fun E h1E hE hs hconj => ?_⟩
  · obtain ⟨c, hc, hS⟩ := realize_closed G E hne hE hs
    refine ⟨c, fun k hk => ?_, hlim _ hc, hS⟩
    have h2 := (hc k).1
    rw [hk, norm_zero] at h2
    have h3 := mul_le_of_le_one_right (G.a_pos k).le (G.h_le k)
    have h4 := G.a_pos k
    linarith
  · obtain ⟨c, hc, hS⟩ := realize_positive G E h1E hE hs hconj
    exact ⟨c, fun k => (hc k).1, hlim _ fun k => (hc k).2, hS⟩

/-! ## Theorem 2, second part: an arbitrarily slowly growing factor -/

section Envelope

variable (T : ℕ → ℕ)

/-- Number of blocks of stage `s` when `S` indices precede it. -/
def stageCount (s S : ℕ) : ℕ := max (S + 1) (max (s + 1) (T (s + 1)))

/-- Number of indices before stage `s`. -/
def stageStart : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageStart s + stageCount T s (stageStart s) * 3 ^ s

/-- Number of blocks of stage `s`. -/
def cnt (s : ℕ) : ℕ := stageCount T s (stageStart T s)

/-- The length `D_s` of stage `s`. -/
def Dlen (s : ℕ) : ℕ := cnt T s * 3 ^ s

lemma one_le_cnt (s : ℕ) : 1 ≤ cnt T s := by unfold cnt stageCount; omega

/-- The stage of block `b`; blocks of stage `s` have length `3 ^ s`. -/
def m2 (b : ℕ) : ℕ := loc (one_le_cnt T) b

lemma stageStart_succ (s : ℕ) : stageStart T (s + 1) = stageStart T s + Dlen T s := rfl

lemma m2_add {s i : ℕ} (hi : i < cnt T s) : m2 T (cum (cnt T) s + i) = s :=
  loc_eq (one_le_cnt T) (Nat.le_add_right _ _) (by rw [cum_succ]; omega)

lemma Ncum_stage (s : ℕ) : Ncum (m2 T) (cum (cnt T) s) = stageStart T s := by
  induction s with
  | zero => simp [Ncum, cum, stageStart]
  | succ s ih =>
    have h : ∀ i, i ≤ cnt T s →
        Ncum (m2 T) (cum (cnt T) s + i) = stageStart T s + i * 3 ^ s := by
      intro i
      induction i with
      | zero => simp [ih]
      | succ i ih' =>
        intro hi
        rw [← add_assoc, Ncum_succ, ih' (by omega), m2_add T (by omega : i < cnt T s)]
        ring
    rw [cum_succ, h _ le_rfl, stageStart_succ, Dlen]

/-- The stage of the index `k` is bracketed by the stage boundaries. -/
lemma stage_bounds (k : ℕ) :
    stageStart T (m2 T (blk (m2 T) k)) ≤ k ∧
      k < stageStart T (m2 T (blk (m2 T) k) + 1) := by
  set b := blk (m2 T) k with hb
  set s := m2 T b with hs
  have h1 : cum (cnt T) s ≤ b := cum_loc_le (one_le_cnt T) b
  have h2 : b < cum (cnt T) (s + 1) := lt_cum_loc (one_le_cnt T) b
  have h3 : Ncum (m2 T) b ≤ k := cum_loc_le (one_le_len (m2 T)) k
  have h4 : k < Ncum (m2 T) (b + 1) := lt_cum_loc (one_le_len (m2 T)) k
  constructor
  · rw [← Ncum_stage]
    exact le_trans (cum_mono _ h1) h3
  · rw [← Ncum_stage]
    exact lt_of_lt_of_le h4 (cum_mono _ h2)

/-- Each stage carries total weight one. -/
noncomputable def a2 (k : ℕ) : ℝ := 1 / (Dlen T (m2 T (blk (m2 T) k)) : ℝ)

/-- The exponents of the second construction. -/
noncomputable def n2 (η : ℝ) : ℕ → ℕ :=
  expo (m2 T) (fun _ y => y) (fun b _ => ⌈η ^ Ncum (m2 T) (b + 1)⌉₊ + m2 T b + 1)

lemma n2_gap (η : ℝ) (hη : 1 < η) (k : ℕ) :
    η ^ (k + 1) < (n2 T η (k + 1) : ℝ) - n2 T η k :=
  expo_gap _ _ _ η hη (fun _ _ => by omega) (fun _ _ => le_rfl) k

lemma Dlen_pos (s : ℕ) : 0 < Dlen T s :=
  Nat.mul_pos (one_le_cnt T s) (pow_pos (by norm_num) _)

lemma Dlen_strictMono : StrictMono (Dlen T) := strictMono_nat_of_lt_succ fun s => by
  have h1 : stageStart T (s + 1) + 1 ≤ cnt T (s + 1) := by unfold cnt stageCount; omega
  have h2 : cnt T (s + 1) ≤ Dlen T (s + 1) :=
    Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
  rw [stageStart_succ] at h1
  omega

lemma a2_anti : Antitone (a2 T) := by
  intro i j hij
  have h1 : m2 T (blk (m2 T) i) ≤ m2 T (blk (m2 T) j) :=
    loc_mono (one_le_cnt T) (loc_mono (one_le_len (m2 T)) hij)
  exact one_div_le_one_div_of_le (by exact_mod_cast Dlen_pos T _)
    (by exact_mod_cast (Dlen_strictMono T).monotone h1)

lemma a2_le (k : ℕ) : a2 T k ≤ 2 / ((k : ℝ) + 1) := by
  obtain ⟨-, h2⟩ := stage_bounds T k
  set s := m2 T (blk (m2 T) k) with hs
  have h3 : stageStart T s + 1 ≤ Dlen T s := by
    have h1 : stageStart T s + 1 ≤ cnt T s := by unfold cnt stageCount; omega
    exact h1.trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))
  rw [stageStart_succ] at h2
  have h4 : k + 1 ≤ 2 * Dlen T s := by omega
  have h5 : (k : ℝ) + 1 ≤ 2 * Dlen T s := by exact_mod_cast h4
  unfold a2
  rw [← hs, div_le_div_iff₀ (by exact_mod_cast Dlen_pos T s) (by positivity)]
  linarith

lemma a2_sum (s : ℕ) : ∑ k ∈ Finset.range (stageStart T s), a2 T k = s := by
  induction s with
  | zero => simp [stageStart]
  | succ s ih =>
    rw [stageStart_succ, Finset.sum_range_add, ih]
    have h : ∀ i ∈ Finset.range (Dlen T s), a2 T (stageStart T s + i) = 1 / (Dlen T s : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨h1, h2⟩ := stage_bounds T (stageStart T s + i)
      have hmono : Monotone (stageStart T) :=
        monotone_nat_of_le_succ fun t => by rw [stageStart_succ]; omega
      set s' := m2 T (blk (m2 T) (stageStart T s + i)) with hs'
      have h3 : s' = s := by
        by_contra h
        rcases lt_or_gt_of_ne h with h | h
        · have := hmono (show s' + 1 ≤ s by omega)
          omega
        · have := hmono (show s + 1 ≤ s' by omega)
          rw [stageStart_succ] at this
          omega
      unfold a2
      rw [← hs', h3]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one_div_cancel (by exact_mod_cast (Dlen_pos T s).ne'), Nat.cast_add_one]

lemma a2_div : Tendsto (fun N => ∑ k ∈ Finset.range N, a2 T k) atTop atTop := by
  have hmono : Monotone fun N => ∑ k ∈ Finset.range N, a2 T k := fun i j h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => by
      unfold a2; positivity
  refine tendsto_atTop_atTop_of_monotone hmono fun B => ?_
  obtain ⟨s, hs⟩ := exists_nat_ge B
  exact ⟨stageStart T s, by rw [a2_sum]; exact hs⟩

lemma n2_uconv (η : ℝ) : UConv (n2 T η) (a2 T) := by
  set v : ℕ → ℝ := fun b => 1 / (Dlen T (m2 T b) : ℝ) with hv
  have hv0 : ∀ b, 0 ≤ v b := fun b => by positivity
  have hvlen : ∀ b, v b * 3 ^ m2 T b = 1 / (cnt T (m2 T b) : ℝ) := by
    intro b
    have h1 : (cnt T (m2 T b) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.1 (one_le_cnt T _))
    simp only [hv, Dlen]
    push_cast
    field_simp
  refine uconv_blocks (m2 T) _ _ v hv0 (fun ρ hρ0 hρ1 => ?_) ?_ (a2 T) ?_
  · refine summable_grouped (fun b => mul_nonneg (hv0 b) (pow_nonneg (by positivity) _))
      (cum (cnt T)) (le_cum (one_le_cnt T)) (by simp [cum]) (cum_mono _) 1 ρ one_pos.le hρ0 hρ1
      (fun s => ?_)
    have h1 : (cnt T s : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.1 (one_le_cnt T _))
    rw [Finset.sum_Ico_eq_sum_range, cum_succ, Nat.add_sub_cancel_left]
    have h2 : ∀ i ∈ Finset.range (cnt T s),
        v (cum (cnt T) s + i) * (3 * ρ) ^ m2 T (cum (cnt T) s + i) = ρ ^ s / cnt T s := by
      intro i hi
      simp only [hv]
      rw [m2_add T (Finset.mem_range.1 hi), Dlen, mul_pow]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ h1, one_mul]
  · have hm : Tendsto (m2 T) atTop atTop := tendsto_loc (one_le_cnt T)
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm
    refine squeeze_zero (fun b => mul_nonneg (hv0 b) (by positivity)) (fun b => ?_) h1
    rw [hvlen]
    simp only [Function.comp]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h2 : m2 T b + 1 ≤ cnt T (m2 T b) := by unfold cnt stageCount; omega
    exact_mod_cast h2
  · refine summable_zero.congr fun k => ?_
    simp [a2, hv]

lemma good2 (η : ℝ) (hη : 1 < η) : Good (n2 T η) (a2 T) (fun _ => 1) := by
  have hmono : StrictMono (n2 T η) := strictMono_nat_of_lt_succ fun k => by
    have h1 := n2_gap T η hη k
    have h2 : (0 : ℝ) < η ^ (k + 1) := pow_pos (by linarith) _
    have : (n2 T η k : ℝ) < n2 T η (k + 1) := by linarith
    exact_mod_cast this
  refine ⟨fun k => (Nat.le_succ k).trans (hmono.id_le _),
    fun k => by unfold a2; have := Dlen_pos T (m2 T (blk (m2 T) k)); positivity,
    ⟨2, fun k => (a2_le T k).trans ?_⟩, fun _ => one_pos, fun _ => le_rfl, antitone_const,
    n2_uconv T η, by simpa using a2_div T⟩
  refine div_le_self (by norm_num) ?_
  have := Nat.cast_nonneg (α := ℝ) k
  linarith

/-- Every gap in a stage `s ≥ 1` is at most `(η ^ 3 ^ s + 2 s + 2) η ^ k`. -/
lemma n2_upper_gap (η : ℝ) (hη : 1 < η) (k : ℕ) :
    (n2 T η (k + 1) : ℝ) - n2 T η k
      ≤ (η ^ 3 ^ (m2 T (blk (m2 T) k)) + 2 * m2 T (blk (m2 T) k) + 2) * η ^ (k + 1) := by
  obtain ⟨b, j, hj, rfl, hb⟩ := index_split (m2 T) k
  rw [hb]
  set s := m2 T b with hs
  set μ := ⌈η ^ Ncum (m2 T) (b + 1)⌉₊ + s + 1 with hμ
  have key : n2 T η (Ncum (m2 T) b + j + 1) ≤ n2 T η (Ncum (m2 T) b + j) + μ + s := by
    unfold n2
    rw [expo_block _ _ _ hj]
    have hd := dig_le s j hj
    cases j with
    | zero =>
      rw [add_zero, expo_Ncum]
      omega
    | succ i =>
      rw [← add_assoc (Ncum (m2 T) b) i 1, expo_block _ _ _ (show i < 3 ^ m2 T b by rw [← hs]; omega)]
      rw [← hs, ← hμ]
      have e : (i + 1 + 1) * μ = (i + 1) * μ + μ := by ring
      omega
  have hk : (n2 T η (Ncum (m2 T) b + j + 1) : ℝ) ≤ n2 T η (Ncum (m2 T) b + j) + μ + s := by
    exact_mod_cast key
  have hN : η ^ Ncum (m2 T) (b + 1) ≤ η ^ 3 ^ s * η ^ (Ncum (m2 T) b + j + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hη.le (by rw [Ncum_succ, ← hs]; omega)
  have hceil : (⌈η ^ Ncum (m2 T) (b + 1)⌉₊ : ℝ) ≤ η ^ Ncum (m2 T) (b + 1) + 1 :=
    (Nat.ceil_lt_add_one (pow_nonneg (by linarith) _)).le
  have h1 : (1 : ℝ) ≤ η ^ (Ncum (m2 T) b + j + 1) := one_le_pow₀ hη.le
  have h2 : (2 * s + 2 : ℝ) ≤ (2 * s + 2) * η ^ (Ncum (m2 T) b + j + 1) :=
    le_mul_of_one_le_right (by positivity) h1
  have hμ' : (μ : ℝ) = ⌈η ^ Ncum (m2 T) (b + 1)⌉₊ + s + 1 := by rw [hμ]; push_cast; ring
  linear_combination hk + hN + hceil + h2 + hμ'

end Envelope

/-- The conclusions of the second part of Theorem 2 for the envelope `ω`. -/
theorem theorem_two_envelope (η : ℝ) (hη : 1 < η) (ω : ℕ → ℝ) (hω0 : ∀ k, 0 < ω k)
    (hω : Tendsto ω atTop atTop) :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℝ), GapSequence η n ∧
      (∀ᶠ k : ℕ in atTop, (n k : ℝ) ≤ ω k * η ^ k) ∧
      (∀ k, 0 < a k) ∧ Antitone a ∧ (∀ k : ℕ, a k ≤ 2 / ((k : ℝ) + 1)) ∧
      (∃ G : ℂ → ℂ, OneSingular n a G) ∧
      (∀ E : Set ℂ, E.Nonempty → IsClosed E → E ⊆ sphere 0 1 →
        ∃ c : ℕ → ℂ, (∀ k, a k / 2 ≤ ‖c k‖ ∧ ‖c k‖ ≤ 3 * a k / 2) ∧ HasSingularSet n c E) ∧
      (∀ E : Set ℂ, (1 : ℂ) ∈ E → IsClosed E → E ⊆ sphere 0 1 → (∀ ξ ∈ E, conj ξ ∈ E) →
        ∃ c : ℕ → ℝ, (∀ k, 0 < c k ∧ a k / 2 ≤ c k ∧ c k ≤ 3 * a k / 2) ∧
          HasSingularSet n (fun k => (c k : ℂ)) E) := by
  have hη0 : 0 < η := by linarith
  set κ : ℝ := 1 - η⁻¹ with hκdef
  have hκ : 0 < κ := by
    have := inv_lt_one_of_one_lt₀ hη
    simp only [hκdef]; linarith
  set I : ℕ → ℝ := fun k => ⨅ l, ω (k + l) with hI
  have hIbdd : ∀ k, BddBelow (range fun l => ω (k + l)) := fun k =>
    ⟨0, by rintro x ⟨l, rfl⟩; exact (hω0 _).le⟩
  have hIle : ∀ k, I k ≤ ω k := fun k => by
    have := ciInf_le (hIbdd k) 0
    simpa only [add_zero] using this
  have hImono : Monotone I := fun i j hij => by
    refine le_ciInf fun l => ?_
    have := ciInf_le (hIbdd i) (j - i + l)
    rwa [show i + (j - i + l) = j + l by omega] at this
  have hItop : Tendsto I atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.eventually_ge_atTop B)
    filter_upwards [eventually_ge_atTop N] with k hk
    exact le_ciInf fun l => hN _ (by omega)
  set P : ℕ → ℝ := fun k => η ^ Real.sqrt k with hP
  have hPtop : Tendsto P atTop atTop := by
    have hsq : Tendsto (fun k : ℕ => Real.sqrt k) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_atTop_of_base_gt_one η hη).comp hsq
  have hPmono : Monotone P := fun i j hij =>
    Real.rpow_le_rpow_of_exponent_le hη.le (Real.sqrt_le_sqrt (by exact_mod_cast hij))
  set V : ℕ → ℝ := fun k => min (P k) (κ * I k) with hV
  have hVmono : Monotone V := fun i j hij =>
    min_le_min (hPmono hij) (mul_le_mul_of_nonneg_left (hImono hij) hκ.le)
  have hVtop : Tendsto V atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [hPtop.eventually_ge_atTop B, (hItop.const_mul_atTop hκ).eventually_ge_atTop B]
      with k h1 h2 using le_min h1 h2
  have hT : ∀ s : ℕ, ∃ t : ℕ, ∀ k, t ≤ k → η ^ 3 ^ s + 2 * s + 2 ≤ V k := fun s =>
    eventually_atTop.1 (hVtop.eventually_ge_atTop _)
  choose T hT using hT
  have G := good2 T η hη
  set n := n2 T η with hn
  set S1 := stageStart T 1 with hS1
  -- the upper bound for large indices
  have hupper : ∀ᶠ K : ℕ in atTop, (n K : ℝ) ≤ V K * η ^ K / κ := by
    filter_upwards [eventually_ge_atTop S1,
      hVtop.eventually_ge_atTop (max 0 (κ * n S1))] with K hK hVK
    have hVK0 : 0 ≤ V K := (le_max_left _ _).trans hVK
    have hstep : ∀ k, S1 ≤ k → k ≤ K →
        (n k : ℝ) ≤ n S1 + V K * ((η ^ (k + 1) - η ^ (S1 + 1)) / (η - 1)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; simp
      | succ k hk ih =>
        intro hkK
        have h1 := ih (by omega)
        have h2 := n2_upper_gap T η hη k
        have h3 : η ^ 3 ^ (m2 T (blk (m2 T) k)) + 2 * m2 T (blk (m2 T) k) + 2 ≤ V K := by
          obtain ⟨b1, b2⟩ := stage_bounds T k
          set s := m2 T (blk (m2 T) k) with hs
          have hs1 : 1 ≤ s := by
            by_contra h
            have h0 : s = 0 := by omega
            rw [h0, zero_add, ← hS1] at b2
            omega
          have h4 : T s ≤ k + 1 := by
            have h5 : T s ≤ cnt T (s - 1) := by
              unfold cnt stageCount
              rw [show s - 1 + 1 = s by omega]
              omega
            have h6 : cnt T (s - 1) ≤ Dlen T (s - 1) :=
              Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
            have h7 := stageStart_succ T (s - 1)
            rw [show s - 1 + 1 = s by omega] at h7
            omega
          exact (hT s (k + 1) h4).trans (hVmono hkK)
        have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hη0.le (k + 1))
        have e : (η ^ (k + 1 + 1) - η ^ (S1 + 1)) / (η - 1)
            = (η ^ (k + 1) - η ^ (S1 + 1)) / (η - 1) + η ^ (k + 1) := by
          have : η - 1 ≠ 0 := by
            intro h; linarith
          field_simp
          ring
        rw [e, mul_add]
        linarith
    have h1 := hstep K hK le_rfl
    have h2 : (η ^ (K + 1) - η ^ (S1 + 1)) / (η - 1) ≤ (η ^ K - 1) / κ := by
      have hη1 : 0 < η - 1 := by linarith
      have e : (η ^ K - 1) / κ = (η ^ (K + 1) - η) / (η - 1) := by
        have : κ = (η - 1) / η := by simp only [hκdef]; field_simp
        rw [this, pow_succ]
        field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ hη1.le
      have : η ^ 1 ≤ η ^ (S1 + 1) := pow_le_pow_right₀ hη.le (by omega)
      rw [pow_one] at this
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hVK0
    have h4 : (n S1 : ℝ) ≤ V K / κ := by
      rw [le_div_iff₀ hκ, mul_comm]; exact (le_max_right _ _).trans hVK
    have e : V K * η ^ K / κ = V K / κ + V K * ((η ^ K - 1) / κ) := by ring
    rw [e]; linarith
  have hgs : GapSequence η n := by
    have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k => by
      have h1 := n2_gap T η hη k
      have h2 : (0 : ℝ) < η ^ (k + 1) := pow_pos hη0 _
      have : (n k : ℝ) < n (k + 1) := by
        simp only [hn]; linarith
      exact_mod_cast this
    refine gapSequence_of hη (h0 := rfl) (n2_gap T η hη)
      (fun k => Real.sqrt k * Real.log η - Real.log κ) ?_ ?_
    · have h1 : Tendsto (fun k : ℕ => (Real.sqrt k)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 := (h1.mul_const (Real.log η)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (Real.log κ))
      rw [zero_mul, sub_zero] at h2
      refine h2.congr fun k => ?_
      rw [sub_div, mul_div_right_comm, Real.sqrt_div_self]
    · filter_upwards [hupper, eventually_gt_atTop 0] with k hk hk0
      have hnk : (0 : ℝ) < n k := by
        have : 0 < n k := lt_of_le_of_lt (Nat.zero_le _) (hmono hk0)
        exact_mod_cast this
      have h1 : (n k : ℝ) ≤ P k * η ^ k / κ :=
        hk.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hη0.le _)) hκ.le)
      have hP0 : 0 < P k := Real.rpow_pos_of_pos hη0 _
      have h2 := Real.log_le_log hnk h1
      rw [Real.log_div (mul_ne_zero hP0.ne' (pow_ne_zero _ hη0.ne')) hκ.ne',
        Real.log_mul hP0.ne' (pow_ne_zero _ hη0.ne'), Real.log_pow, Real.log_rpow hη0] at h2
      linarith
  have henv : ∀ᶠ k : ℕ in atTop, (n k : ℝ) ≤ ω k * η ^ k := by
    filter_upwards [hupper] with k hk
    refine hk.trans ?_
    rw [div_le_iff₀ hκ]
    have h1 : V k ≤ κ * ω k := (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hIle k) hκ.le)
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hη0.le _)).trans_eq (by ring)
  refine ⟨n, a2 T, hgs, henv, G.a_pos, a2_anti T, a2_le T, ⟨_, oneSingular_of_good G⟩,
    fun E hne hE hs => ?_, fun E h1E hE hs hconj => ?_⟩
  · obtain ⟨c, hc, hS⟩ := realize_closed G E hne hE hs
    exact ⟨c, fun k => ⟨by linarith [(hc k).1], by linarith [(hc k).2]⟩, hS⟩
  · obtain ⟨c, hc, hS⟩ := realize_positive G E h1E hE hs hconj
    exact ⟨c, fun k => ⟨(hc k).1, by linarith [(hc k).2.1], by linarith [(hc k).2.2]⟩, hS⟩

/-! ### Further claims of the written pages -/

/-- README / Section 3: `G(r) → +∞` along the positive radius. -/
theorem radial_harmonic (n : ℕ → ℕ) (hn : ∀ k, k ≤ n (k + 1)) :
    Tendsto (fun r : ℝ => ∑' k : ℕ, 1 / ((k : ℝ) + 1) * r ^ n (k + 1)) (𝓝[<] 1) atTop := by
  refine radial_tendsto (B := 1) hn (fun k => by positivity) (fun k => ?_) ?_
  · rw [div_le_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) k; linarith
  · exact Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- REVIEW: the series of absolute values diverges everywhere on the circle. -/
theorem abs_diverges (n : ℕ → ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ¬ Summable fun k => ‖term n (fun k => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) k z‖ := by
  intro h
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := fun k : ℕ => 1 / ((k : ℝ) + 1))
    (fun k => by positivity)).2 Real.tendsto_sum_range_one_div_nat_succ_atTop (h.congr fun k => ?_)
  rw [term, norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Section 1, the bound (4). -/
theorem block_bound (δ : ℝ) (hδ : 0 < δ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ m M : ℕ, ∀ z ∈ Kset δ,
      ‖∑ j ∈ Finset.range (3 ^ m), z ^ ((j + 1) * M + dig j)‖ ≤ 3 ^ m * ρ ^ m := by
  obtain ⟨ρ, h0, h1, h⟩ := exists_rho δ hδ
  refine ⟨ρ, h0, h1, fun m M z hz => ?_⟩
  have h3 : ‖z‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.1
  rw [block_poly, norm_mul, norm_pow, norm_prod, ← mul_pow]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) h3).trans ?_
  refine (Finset.prod_le_prod₀ (g := fun _ => 3 * ρ) (fun _ _ => norm_nonneg _)
    fun i _ => ?_).trans_eq (by simp)
  have e : z ^ (1 + 2 * (M * 3 ^ i)) = z * (z ^ (M * 3 ^ i)) ^ 2 := by
    rw [pow_add, pow_one, ← pow_mul, mul_comm 2]
  rw [e]
  refine h z hz _ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hz.1

/-- Section 1: the maximum `ρ_δ` exists and lies in `[1/3, 1)`. -/
theorem rho_max (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ ρ : ℝ, 1 / 3 ≤ ρ ∧ ρ < 1 ∧
    IsGreatest ((fun x : ℂ × ℂ => ‖1 + x.2 + x.1 * x.2 ^ 2‖ / 3) ''
      (Kset δ ×ˢ closedBall (0 : ℂ) 1)) ρ := by
  have hK : IsCompact (Kset δ ×ˢ closedBall (0 : ℂ) 1) := by
    refine IsCompact.prod ?_ (isCompact_closedBall _ _)
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz => by simpa using hz.1
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_const.sub continuous_id)))
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ Kset δ ×ˢ closedBall (0 : ℂ) 1 :=
    ⟨⟨by simp, by simpa using hδ1⟩, by simp⟩
  have hc : ContinuousOn (fun x : ℂ × ℂ => ‖1 + x.2 + x.1 * x.2 ^ 2‖ / 3)
      (Kset δ ×ˢ closedBall (0 : ℂ) 1) := Continuous.continuousOn (by fun_prop)
  obtain ⟨ρ, hρ⟩ := (hK.image_of_continuousOn hc).exists_isGreatest ⟨_, mem_image_of_mem _ h0⟩
  refine ⟨ρ, ?_, ?_, hρ⟩
  · exact le_trans (by simp) (hρ.2 (mem_image_of_mem _ h0))
  · obtain ⟨σ, -, hσ1, hσ⟩ := exists_rho δ hδ
    obtain ⟨x, hx, rfl⟩ := hρ.1
    have := hσ x.1 hx.1 x.2 (by simpa using hx.2)
    linarith

/-- Section 2: "(2) always implies (1)", with the all pairs condition. -/
theorem two_implies_one (η : ℝ) (hη : 1 < η) (n : ℕ → ℕ) (h0 : n 0 = 0)
    (hgap : ∀ k : ℕ, η ^ (k + 1) < (n (k + 1) : ℝ) - (n k : ℝ))
    (hroot : Tendsto (fun k : ℕ => Real.rpow (n (k + 1) : ℝ) (1 / ((k : ℝ) + 1))) atTop (𝓝 η)) :
    GapSequence η n := by
  have hη0 : 0 < η := by linarith
  have hpos : ∀ k, 0 < (n (k + 1) : ℝ) := fun k => by
    have h1 := hgap k
    have h2 : (0 : ℝ) < η ^ (k + 1) := by positivity
    have h3 := Nat.cast_nonneg (α := ℝ) (n k)
    linarith
  have h1 : Tendsto (fun k : ℕ => Real.log (n k) / k) atTop (𝓝 (Real.log η)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (hroot.log hη0.ne').congr fun k => ?_
    change Real.log ((n (k + 1) : ℝ) ^ (1 / ((k : ℝ) + 1))) = _
    rw [Real.log_rpow (hpos k), Nat.cast_add_one]; ring
  refine gapSequence_of hη h0 hgap (fun k => Real.log (n k) - k * Real.log η) ?_
    (Eventually.of_forall fun k => by linarith)
  have := h1.sub_const (Real.log η)
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : (k : ℝ) ≠ 0 := by positivity
  field_simp

/-- README / REVIEW: the exponents carrying a one singular series have no Hadamard gaps and no
bounded factor. In particular this applies to those of `theorem_one`. -/
theorem no_hadamard (n : ℕ → ℕ) (hn : StrictMono n) (a : ℕ → ℝ) (G : ℂ → ℂ)
    (h : OneSingular n a G) (q : ℝ) (hq : 1 < q) :
    ¬ ∀ᶠ k in atTop, q * n k ≤ n (k + 1) := by
  intro hgap
  obtain ⟨h1, -, -, h4, h5⟩ := h
  have heq : ∀ z : ℂ, ‖z‖ < 1 → G z = series n (fun k => (a k : ℂ)) z :=
    fun z hz => (h1 z hz).tsum_eq.symm
  have hu : ∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖series n (fun k => (a k : ℂ)) z‖ := fun B => by
    obtain ⟨z, hz, hB⟩ := h4 B
    exact ⟨z, hz, heq z hz ▸ hB⟩
  have := hadamard_gap_all_singular n _ q hq hn hgap (fun z hz => (h1 z hz).summable) hu (-1)
    (by simp)
  have := (h5 (-1)).1 ((singular_congr heq _).2 this)
  norm_num at this

/-- The necessary and sufficient form of the two descriptions of singular sets. -/
theorem singular_sets_exact (η : ℝ) (hη : 1 < η) :
    ∃ n : ℕ → ℕ, GapSequence η n ∧
      (∀ E : Set ℂ, (E.Nonempty ∧ IsClosed E ∧ E ⊆ sphere 0 1) ↔
        ∃ c : ℕ → ℂ, (∀ k, c k ≠ 0) ∧
          Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ‖c k‖) atTop (𝓝 1) ∧ HasSingularSet n c E) ∧
      (∀ E : Set ℂ, ((1 : ℂ) ∈ E ∧ IsClosed E ∧ E ⊆ sphere 0 1 ∧ ∀ ξ ∈ E, conj ξ ∈ E) ↔
        ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧ Tendsto (fun k : ℕ => ((k : ℝ) + 1) * c k) atTop (𝓝 1) ∧
          HasSingularSet n (fun k => (c k : ℂ)) E) := by
  obtain ⟨n, hg, -, hc, hp⟩ := theorem_one η hη
  have hset : ∀ (c : ℕ → ℂ) (E : Set ℂ), HasSingularSet n c E →
      E = {ξ | IsSingularRadius (series n c) ξ} := fun c E h => Set.ext fun ξ => (h.singular ξ).symm
  refine ⟨n, hg, fun E => ⟨fun h => hc E h.1 h.2.1 h.2.2, ?_⟩,
    fun E => ⟨fun h => hp E h.1 h.2.1 h.2.2.1 h.2.2.2, ?_⟩⟩
  · rintro ⟨c, -, -, h⟩
    rw [hset c E h]
    exact ⟨exists_singular _ h.unbounded, isClosed_singular _, fun x hx => by simpa using hx.1⟩
  · rintro ⟨c, hc0, -, h⟩
    have := singularSet_of_nonneg n c (fun k => (hc0 k).le)
      (fun z hz => (h.hasSum z hz).summable) h.unbounded
    rw [hset _ E h]
    exact ⟨this.2.2.1, this.1, this.2.1, this.2.2.2⟩

/-- The negative answer to the question, stated as a negation. -/
theorem erdos_renyi_negative (η : ℝ) (hη : 1 < η) :
    ¬ ∀ (n : ℕ → ℕ) (c : ℕ → ℂ), StrictMono n → Tendsto (gapRootInf n) atTop (𝓝 η) →
      (∀ z : ℂ, ‖z‖ < 1 → Summable fun k => term n c k z) →
      (∀ B : ℝ, ∃ z : ℂ, ‖z‖ < 1 ∧ B < ‖series n c z‖) →
      ∀ ξ : ℂ, ‖ξ‖ = 1 → IsSingularRadius (series n c) ξ := by
  intro h
  obtain ⟨n, hg, -, hc, -⟩ := theorem_one η hη
  obtain ⟨c, -, -, hS⟩ := hc {1} (singleton_nonempty _) isClosed_singleton (by simp)
  have := h n c hg.strictMono hg.liminf (fun z hz => (hS.hasSum z hz).summable) hS.unbounded (-1)
    (by simp)
  have := (hS.singular _).1 this
  norm_num at this

/-- Section 2: the block sizes, for block numbers `b ≥ 1`. -/
theorem block_sizes (b : ℕ) (hb : 1 ≤ b) :
    b < 3 * 3 ^ m1 (b - 1) ∧ 3 ^ m1 (b - 1) ≤ b ∧
      b * (b + 1) < 6 * Ncum m1 b ∧ 2 * Ncum m1 b ≤ b * (b + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨(len1 c).1, (len1 c).2, ?_, ?_⟩
  · rw [Ncum_succ]
    have := N1_lower c
    have := (len1 c).1
    nlinarith
  · clear hb
    induction c with
    | zero => simp [Ncum, cum, m1]
    | succ c ih =>
      rw [Ncum_succ]
      have := (len1 (c + 1)).2
      nlinarith

/-- Section 2: `Y_b = O_η(b)`. -/
theorem Y_linear (η : ℝ) (hη : 1 < η) :
    ∃ C : ℝ, ∀ b : ℕ, (n1 η (Ncum m1 b) : ℝ) / η ^ Ncum m1 b ≤ C * (b + 1) := by
  have hη0 : 0 < η := by linarith
  set Y : ℕ → ℝ := fun b => (n1 η (Ncum m1 b) : ℝ) / η ^ Ncum m1 b with hY
  have hY0 : ∀ b, 0 ≤ Y b := fun b => by positivity
  have hrec : ∀ b, Y (b + 1) ≤ (3 ^ m1 b : ℕ) / η ^ (3 ^ m1 b) * Y b + (3 ^ m1 b : ℕ)
      + (((3 ^ m1 b * (m1 b + 2) + m1 b : ℕ)) : ℝ) / η ^ Ncum m1 (b + 1) := by
    intro b
    have e1 : n1 η (Ncum m1 b) = last m1 (fun _ _ => 0)
        (fun b y => y + ⌈η ^ Ncum m1 (b + 1)⌉₊ + m1 b + 1) b := expo_Ncum _ _ _ b
    have e2 : n1 η (Ncum m1 (b + 1)) = 3 ^ m1 b * (n1 η (Ncum m1 b)
        + ⌈η ^ Ncum m1 (b + 1)⌉₊ + m1 b + 1) + dig (3 ^ m1 b - 1) := by
      rw [e1]
      refine (expo_Ncum _ _ _ (b + 1)).trans ?_
      rw [last, Nat.zero_add]
    have hd := dig_le (m1 b) (3 ^ m1 b - 1) (by have := one_le_len m1 b; omega)
    have hc := (Nat.ceil_lt_add_one (pow_nonneg hη0.le (Ncum m1 (b + 1)))).le
    have h3 : (n1 η (Ncum m1 (b + 1)) : ℝ) ≤ (3 ^ m1 b : ℕ) * (n1 η (Ncum m1 b))
        + (3 ^ m1 b : ℕ) * η ^ Ncum m1 (b + 1) + ((3 ^ m1 b * (m1 b + 2) + m1 b : ℕ) : ℝ) := by
      rw [e2]
      have hL : (0 : ℝ) ≤ (3 ^ m1 b : ℕ) := Nat.cast_nonneg _
      have h4 := mul_le_mul_of_nonneg_left hc hL
      have h5 : (dig (3 ^ m1 b - 1) : ℝ) ≤ m1 b := by exact_mod_cast hd
      push_cast at h4 ⊢
      nlinarith
    have hP : (0 : ℝ) < η ^ Ncum m1 (b + 1) := by positivity
    simp only [hY]
    rw [div_le_iff₀ hP]
    refine h3.trans_eq ?_
    have hsplit : η ^ Ncum m1 (b + 1) = η ^ Ncum m1 b * η ^ (3 ^ m1 b) := by
      rw [Ncum_succ, pow_add]
    have a1' : η ^ Ncum m1 b ≠ 0 := by positivity
    have a2' : η ^ (3 ^ m1 b) ≠ 0 := by positivity
    rw [hsplit]
    field_simp
  have hL : Tendsto (fun b => 3 ^ m1 b) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun B => ⟨3 * B, fun b hb => ?_⟩
    have := (len1 b).1
    omega
  have h1 : ∀ᶠ b in atTop, ((3 ^ m1 b : ℕ) : ℝ) / η ^ (3 ^ m1 b) ≤ 1 / 2 := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 hη).comp hL
    simp only [pow_one] at this
    exact this.eventually_le_const (by norm_num)
  have h2 : ∀ᶠ b : ℕ in atTop,
      (((3 ^ m1 b * (m1 b + 2) + m1 b : ℕ)) : ℝ) / η ^ Ncum m1 (b + 1) ≤ 1 := by
    have t := tendsto_pow_const_div_const_pow_of_one_lt 1 hη
    have hN : Tendsto (fun b => Ncum m1 (b + 1)) atTop atTop :=
      tendsto_atTop_mono (fun b => (Nat.le_succ b).trans (le_cum (one_le_len m1) (b + 1)))
        tendsto_id
    have t2 := (t.comp hN).eventually_le_const (show (0 : ℝ) < 1 / 24 by norm_num)
    filter_upwards [t2, eventually_ge_atTop 4] with b hb hb4
    simp only [Function.comp, pow_one] at hb
    have hP : (0 : ℝ) < η ^ Ncum m1 (b + 1) := by positivity
    rw [div_le_iff₀ hP] at hb ⊢
    have hNb : (b + 1) * (b + 2) ≤ 6 * Ncum m1 (b + 1) := N1_lower (b + 1)
    have hLb := (len1 b).2
    have hmb : m1 b ≤ b := by
      have : m1 b < 3 ^ m1 b := Nat.lt_pow_self (by norm_num)
      omega
    have key : 3 ^ m1 b * (m1 b + 2) + m1 b ≤ 24 * Ncum m1 (b + 1) := by
      have : 3 ^ m1 b * (m1 b + 2) ≤ (b + 1) * (b + 2) := Nat.mul_le_mul hLb (by omega)
      have : b ≤ (b + 1) * (b + 2) := by nlinarith
      omega
    have key' : (((3 ^ m1 b * (m1 b + 2) + m1 b : ℕ)) : ℝ) ≤ 24 * (Ncum m1 (b + 1) : ℝ) := by
      exact_mod_cast key
    linarith
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h1.and h2)
  obtain ⟨C0, hC0⟩ := ((Finset.range (B + 1)).image Y).bddAbove
  set C := max C0 2 with hC
  have hC2 : 2 ≤ C := le_max_right _ _
  refine ⟨C, fun b => ?_⟩
  change Y b ≤ C * (b + 1)
  induction b with
  | zero =>
    have : Y 0 ≤ C := (hC0 (Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_range.2 (by omega))))).trans (le_max_left _ _)
    simpa using this
  | succ b ih =>
    rcases Nat.lt_or_ge b B with h | h
    · have : Y (b + 1) ≤ C :=
        (hC0 (Finset.mem_coe.2 (Finset.mem_image_of_mem _
          (Finset.mem_range.2 (by omega))))).trans (le_max_left _ _)
      refine this.trans (le_mul_of_one_le_right (by linarith) ?_)
      have := Nat.cast_nonneg (α := ℝ) (b + 1); linarith
    · obtain ⟨k1, k2⟩ := hB b h
      have k3 : ((3 ^ m1 b : ℕ) : ℝ) ≤ b + 1 := by exact_mod_cast (len1 b).2
      have k4 := mul_le_mul_of_nonneg_right k1 (hY0 b)
      have k5 := hrec b
      have k6 := Nat.cast_nonneg (α := ℝ) b
      rw [Nat.cast_add_one]
      nlinarith

/-- REVIEW: in a long enough block the exponents meet every residue class. -/
theorem all_residues (Q m M : ℕ) (hQ : 0 < Q) (hm : 2 * Q ^ 2 ≤ m) (t : ℕ) :
    ∃ j < 3 ^ m, ((j + 1) * M + dig j) % Q = t % Q := by
  classical
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Finset.range m) (t := Finset.univ) (f := fun i => ((M * 3 ^ i : ℕ) : ZMod Q))
    (n := 2 * Q) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by rw [Finset.card_univ, ZMod.card, Finset.card_range]; nlinarith)
  set F := (Finset.range m).filter fun i => ((M * 3 ^ i : ℕ) : ZMod Q) = r with hF
  -- digit strings over a set of positions
  have key : ∀ k (e : ℕ → ℕ), (∀ i < k, e i < 3) →
      ∑ i ∈ Finset.range k, e i * 3 ^ i < 3 ^ k ∧
      dig (∑ i ∈ Finset.range k, e i * 3 ^ i)
        = ∑ i ∈ Finset.range k, if e i = 2 then 1 else 0 := by
    intro k
    induction k with
    | zero => intro e _; simp [dig]
    | succ k ih =>
      intro e he
      obtain ⟨h1, h2⟩ := ih e fun i hi => he i (by omega)
      have h3 := he k (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ⟨?_, ?_⟩
      · have : e k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
        rw [pow_succ]; omega
      · rw [add_comm, dig_high k _ h1 _ h3, h2]
  set b : ℕ := ((t : ZMod Q) - M).val with hb
  set a' : ℕ := (-(2 * (b : ZMod Q))).val with ha'
  have haQ : a' < Q := ZMod.val_lt _
  have hbQ : b < Q := ZMod.val_lt _
  obtain ⟨S, hSF, hS⟩ := Finset.exists_subset_card_eq (s := F) (n := a' + b) (by omega)
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := b) (by omega)
  set e : ℕ → ℕ := fun i => if i ∈ T then 2 else if i ∈ S then 1 else 0 with he
  have he3 : ∀ i < m, e i < 3 := fun i _ => by simp only [he]; split_ifs <;> omega
  obtain ⟨h1, h2⟩ := key m e he3
  refine ⟨_, h1, ?_⟩
  have hSm : S ⊆ Finset.range m := hSF.trans (Finset.filter_subset _ _)
  have hTm : T ⊆ Finset.range m := hTS.trans hSm
  have hdig : dig (∑ i ∈ Finset.range m, e i * 3 ^ i) = b := by
    rw [h2, ← hT, Finset.card_eq_sum_ones]
    have : ∀ i ∈ Finset.range m, (if e i = 2 then 1 else 0) = if i ∈ T then 1 else 0 := by
      intro i _
      simp only [he]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl this, Finset.sum_ite_mem, Finset.inter_eq_right.2 hTm]
  have hsum : (((∑ i ∈ Finset.range m, e i * 3 ^ i) * M : ℕ) : ZMod Q) = (a' + 2 * b : ℕ) * r := by
    have h3 : ∀ i ∈ Finset.range m, ((e i * 3 ^ i * M : ℕ) : ZMod Q)
        = (if i ∈ S then r else 0) + (if i ∈ T then r else 0) := by
      intro i _
      have hr' : i ∈ S → ((M : ZMod Q) * 3 ^ i) = r := fun hi => by
        have := (Finset.mem_filter.1 (hSF hi)).2
        push_cast at this; exact this
      by_cases hiT : i ∈ T
      · have hiS := hTS hiT
        simp only [he, hiT, hiS, ite_true]
        push_cast; rw [← hr' hiS]; ring
      · by_cases hiS : i ∈ S
        · simp only [he, hiT, hiS, ite_true, ite_false]
          push_cast; rw [← hr' hiS]; ring
        · simp [he, hiT, hiS]
    rw [Finset.sum_mul, Nat.cast_sum, Finset.sum_congr rfl h3, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 hSm,
      Finset.inter_eq_right.2 hTm, Finset.sum_const, Finset.sum_const, hS, hT,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, add_mul, one_mul, Nat.cast_add, hsum, hdig]
  have eb : (b : ZMod Q) = (t : ZMod Q) - M := ZMod.natCast_zmod_val _
  have ea : (a' : ZMod Q) = -(2 * (b : ZMod Q)) := ZMod.natCast_zmod_val _
  push_cast
  rw [ea, eb]; ring

end ErdosRenyiSingularRadii

