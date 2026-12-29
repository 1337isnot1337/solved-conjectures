import Conjectures.ChowYuIndependentBases.DigitFactor
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Chow–Yu in independent bases: the digit measure and its Fourier transform (`FOURIER.md` §1)

For a digit law `L` in dimension `d` and a base `q ≥ 2` let `x = ∑_{j ≥ 1} q^{-j} ξ_j` with
independent digits `ξ_j` of law `L`, and `μ = law(x)` (`digitMeasure`, `cantorMeasure`).

* `fourier_tendsto_prod`: `μ̂(t) = lim_n ∏_{j ≤ n} φ(t / q^j)`, where
  `φ(y) = ∑_a w_a e(a · y)` (`DigitLaw.digitChar`, with `|φ| = g`), the product formula
  `μ̂(a/q^ℓ) = ∏_{j ≥ 1} g(a/q^{ℓ+j})` of (1) in `FOURIER.md` (in modulus);
* `Dq q n ℓ`: the number of marked positions (pairs of consecutive base-`q` digits that are
  neither `00` nor `(q-1)(q-1)`) among the first `s - ℓ - 1` positions from the left of `n`,
  where `s` is the number of digits of `n` (`DIGITS.md` §1);
* `norm_fourier_le`: inequality (1) of `FOURIER.md`: there are `m ≥ 1` and `λ > 0` with
  `|μ̂(a/q^ℓ)| ≤ exp(-λ D_q(m |a_i|, ℓ))` for every `a ∈ ℤ^d`, `ℓ ≥ 0` and coordinate `i`.
-/

namespace ChowYuIndependentBases

open MeasureTheory Filter Topology Complex

/-- Number of base-`q` digits of `n`. -/
def numDigits (q n : ℕ) : ℕ := (Nat.digits q n).length

/-- Position `k` (counted from zero on the right) is the lower end of a marked pair. -/
def IsMarked (q n k : ℕ) : Prop :=
  ¬ (digitAt q n (k + 1) = 0 ∧ digitAt q n k = 0) ∧
    ¬ (digitAt q n (k + 1) = q - 1 ∧ digitAt q n k = q - 1)

instance (q n k : ℕ) : Decidable (IsMarked q n k) := by unfold IsMarked; infer_instance

/-- `D_q(n, ℓ)` of `DIGITS.md` §1: writing the digits of `n` from the left as `d_1, …, d_s`,
the number of `1 ≤ i < s - ℓ` with `d_i d_{i+1}` neither `00` nor `(q-1)(q-1)`.  Position
`i` from the left is the pair at right positions `k + 1, k` with `k = s - i - 1`. -/
def Dq (q n ℓ : ℕ) : ℕ := ((Finset.Ico ℓ (numDigits q n - 1)).filter (IsMarked q n)).card

namespace DigitLaw

variable {d : ℕ} (L : DigitLaw d)

/-- The digit characteristic function `φ(y) = ∑_a w_a e(a · y)`, so `g = |φ|`. -/
noncomputable def digitChar (y : Fin d → ℝ) : ℂ := ∑ a ∈ L.D, (L.w a : ℂ) * eC (dotR a y)

lemma factor_eq_norm (y : Fin d → ℝ) : L.factor y = ‖L.digitChar y‖ := rfl

/-- The finite form of (1) in `FOURIER.md`: with `m, λ` from `factor_gap` (for `δ = q^{-2}`),
for `n ≥ numDigits q (m |a_i|)` the partial product `∏_{j<n} g(a / q^{ℓ+j+1})` is at most
`exp(-λ D_q(m |a_i|, ℓ))`. -/
theorem prod_factor_le (q : ℕ) (hq : 2 ≤ q) :
    ∃ m : ℕ, 0 < m ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ (a : Fin d → ℤ) (ℓ : ℕ) (i : Fin d) (n : ℕ),
      numDigits q (m * (a i).natAbs) ≤ n →
      ∏ j ∈ Finset.range n, L.factor (fun k => (a k : ℝ) / (q : ℝ) ^ (ℓ + j + 1)) ≤
        Real.exp (-lam * Dq q (m * (a i).natAbs) ℓ) := by
  obtain ⟨m, hm, -, hgap⟩ := L.factor_gap
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨lam, hlam, hg⟩ := hgap (1 / (q : ℝ) ^ 2) (by positivity)
  refine ⟨m, hm, lam, hlam, fun a ℓ i n hn => ?_⟩
  set N := m * (a i).natAbs with hN
  set y : ℕ → Fin d → ℝ := fun j k => (a k : ℝ) / (q : ℝ) ^ (ℓ + j + 1) with hy
  set Mk := (Finset.Ico ℓ (numDigits q N - 1)).filter (IsMarked q N) with hMk
  set T := Mk.image (fun k => k + 1 - ℓ) with hT
  have hinj : Set.InjOn (fun k => k + 1 - ℓ) (Mk : Set ℕ) := by
    intro k1 hk1 k2 hk2 h
    simp only [hMk, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hk1 hk2
    simp only at h
    omega
  have hTcard : T.card = Dq q N ℓ := Finset.card_image_of_injOn hinj
  have hTsub : T ⊆ Finset.range n := by
    intro j hj
    simp only [hT, Finset.mem_image, hMk, Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨k, ⟨⟨h1, h2⟩, _⟩, rfl⟩ := hj
    exact Finset.mem_range.mpr (by omega)
  have h0 : ∀ j, 0 ≤ L.factor (y j) := fun j => norm_nonneg _
  have h1 : ∀ j, L.factor (y j) ≤ 1 := fun j => L.factor_le_one _
  -- the factors at marked positions are small
  have hsmall : ∀ j ∈ T, L.factor (y j) ≤ Real.exp (-lam) := by
    intro j hj
    simp only [hT, Finset.mem_image, hMk, Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨k, ⟨⟨hk1, hk2⟩, hmark⟩, rfl⟩ := hj
    apply hg
    refine ⟨i, fun z => ?_⟩
    have hj' : ℓ + (k + 1 - ℓ) + 1 = k + 2 := by omega
    have hd := dist_int_of_mark (N := N) (J := k + 2) hq (by omega)
      (by simpa using hmark.1) (by simpa using hmark.2)
    have hval : (m : ℝ) * y (k + 1 - ℓ) i = ((a i).sign : ℝ) * ((N : ℝ) / (q : ℝ) ^ (k + 2)) := by
      simp only [hy, hj', hN]
      push_cast
      rw [show ((a i : ℝ)) = ((a i).sign : ℝ) * (((a i).natAbs : ℕ) : ℝ) by
        rw [Nat.cast_natAbs]
        exact_mod_cast (Int.sign_mul_abs (a i)).symm]
      ring
    rw [hval]
    rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg]
      have := hd (-z)
      push_cast at this ⊢
      rw [show -1 * ((N : ℝ) / (q : ℝ) ^ (k + 2)) - z = -((N : ℝ) / (q : ℝ) ^ (k + 2) - -z) by
        ring, abs_neg]
      exact this
    · -- a zero coordinate has no marks
      exfalso
      have : N = 0 := by simp [hN, hzero]
      rw [this] at hk2
      simp [numDigits] at hk2
    · rw [Int.sign_eq_one_of_pos hpos]
      have := hd z
      push_cast
      rw [one_mul]
      exact this
  -- split the product
  rw [← Finset.prod_sdiff hTsub]
  have hrest : ∏ j ∈ Finset.range n \ T, L.factor (y j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j)
  have hTprod : ∏ j ∈ T, L.factor (y j) ≤ Real.exp (-lam) ^ T.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ => h0 j) hsmall
  have hTnn : 0 ≤ ∏ j ∈ T, L.factor (y j) := Finset.prod_nonneg fun j _ => h0 j
  calc (∏ j ∈ Finset.range n \ T, L.factor (y j)) * ∏ j ∈ T, L.factor (y j)
      ≤ 1 * ∏ j ∈ T, L.factor (y j) :=
        mul_le_mul_of_nonneg_right hrest hTnn
    _ ≤ Real.exp (-lam) ^ T.card := by rw [one_mul]; exact hTprod
    _ = Real.exp (-lam * Dq q N ℓ) := by rw [← Real.exp_nat_mul, hTcard]; ring_nf

/-- The type of digits. -/
abbrev Digit := {a // a ∈ L.D}

/-- The law of one digit: `∑_a w_a δ_a`. -/
noncomputable def digitMeasure : Measure L.Digit :=
  ∑ a : L.Digit, ENNReal.ofReal (L.w a) • Measure.dirac a

instance : IsProbabilityMeasure L.digitMeasure := by
  constructor
  simp only [digitMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (L.w_pos a.1 a.2).le)]
  rw [Finset.sum_coe_sort L.D L.w, L.w_sum, ENNReal.ofReal_one]

lemma integral_digitMeasure (F : L.Digit → ℂ) :
    ∫ a, F a ∂L.digitMeasure = ∑ a : L.Digit, (L.w a : ℂ) * F a := by
  have hfin : ∀ a : L.Digit, IsFiniteMeasure (ENNReal.ofReal (L.w a) • Measure.dirac a) :=
    fun a => ⟨by simp⟩
  rw [digitMeasure, integral_finsetSum_measure (fun a _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (L.w_pos a.1 a.2).le,
    Complex.real_smul]

/-- The product law of the digit sequence. -/
noncomputable def seqMeasure : Measure (ℕ → L.Digit) :=
  Measure.infinitePi (fun _ : ℕ => L.digitMeasure)

instance : IsProbabilityMeasure L.seqMeasure := by unfold seqMeasure; infer_instance

/-- The point `x = ∑_{j ≥ 1} q^{-j} ξ_j`. -/
noncomputable def point (q : ℕ) (ω : ℕ → L.Digit) : Fin d → ℝ :=
  fun i => ∑' j : ℕ, ((ω j).1 i : ℝ) / (q : ℝ) ^ (j + 1)

/-- The partial sum `x_n = ∑_{j ≤ n} q^{-j} ξ_j`. -/
noncomputable def partialPoint (q : ℕ) (n : ℕ) (ω : ℕ → L.Digit) : Fin d → ℝ :=
  fun i => ∑ j ∈ Finset.range n, ((ω j).1 i : ℝ) / (q : ℝ) ^ (j + 1)

/-- The digit measure `μ = law(x)`. -/
noncomputable def cantorMeasure (q : ℕ) : Measure (Fin d → ℝ) := L.seqMeasure.map (L.point q)

/-- `μ̂(t) = ∫ e(t · x) dμ(x)`. -/
noncomputable def fourier (q : ℕ) (t : Fin d → ℝ) : ℂ :=
  ∫ x, eC (∑ i, t i * x i) ∂L.cantorMeasure q

lemma digit_bound : ∃ R : ℝ, ∀ a ∈ L.D, ∀ i, |((a i : ℤ) : ℝ)| ≤ R := by
  refine ⟨∑ a ∈ L.D, ∑ i, |((a i : ℤ) : ℝ)|, fun a ha i => ?_⟩
  calc |((a i : ℤ) : ℝ)| ≤ ∑ i, |((a i : ℤ) : ℝ)| :=
        Finset.single_le_sum (f := fun i => |((a i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
    _ ≤ ∑ a ∈ L.D, ∑ i, |((a i : ℤ) : ℝ)| :=
        Finset.single_le_sum (f := fun a => ∑ i, |((a i : ℤ) : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ha

lemma tendsto_partialPoint (q : ℕ) (hq : 2 ≤ q) (ω : ℕ → L.Digit) :
    Tendsto (fun n => L.partialPoint q n ω) atTop (𝓝 (L.point q ω)) := by
  obtain ⟨R, hR⟩ := L.digit_bound
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  rw [tendsto_pi_nhds]
  intro i
  have hsum : Summable fun j : ℕ => ((ω j).1 i : ℝ) / (q : ℝ) ^ (j + 1) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ => R * (1 / (q : ℝ)) ^ (j + 1)) ?_ ?_
    · refine Summable.mul_left R ?_
      have := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / q by positivity)
        ((div_lt_one (by linarith)).mpr hqR)
      exact (summable_nat_add_iff 1).mpr this
    · intro j
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ (j + 1)),
        one_div_pow, div_eq_mul_one_div]
      gcongr
      exact hR _ (ω j).2 i
  exact hsum.hasSum.tendsto_sum_nat

lemma measurable_partialPoint (q n : ℕ) : Measurable (L.partialPoint q n) := by
  rw [measurable_pi_iff]
  intro i
  exact Finset.measurable_sum _ fun j _ =>
    (Measurable.of_discrete (f := fun a : L.Digit => ((a.1 i : ℤ) : ℝ) / (q : ℝ) ^ (j + 1))).comp
      (measurable_pi_apply j)

lemma measurable_point (q : ℕ) (hq : 2 ≤ q) : Measurable (L.point q) :=
  measurable_of_tendsto_metrizable (L.measurable_partialPoint q)
    (tendsto_pi_nhds.mpr fun ω => L.tendsto_partialPoint q hq ω)

lemma eC_partial (q n : ℕ) (t : Fin d → ℝ) (ω : ℕ → L.Digit) :
    eC (∑ i, t i * L.partialPoint q n ω i) =
      ∏ j ∈ Finset.range n, eC (dotR (ω j).1 (fun i => t i / (q : ℝ) ^ (j + 1))) := by
  have : ∑ i, t i * L.partialPoint q n ω i =
      ∑ j ∈ Finset.range n, dotR (ω j).1 (fun i => t i / (q : ℝ) ^ (j + 1)) := by
    simp only [partialPoint, dotR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this]
  unfold eC
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]

/-- The product formula: `μ̂(t) = lim_n ∏_{j<n} φ(t / q^{j+1})`. -/
theorem fourier_tendsto_prod (q : ℕ) (hq : 2 ≤ q) (t : Fin d → ℝ) :
    Tendsto (fun n => ∏ j ∈ Finset.range n, L.digitChar (fun i => t i / (q : ℝ) ^ (j + 1)))
      atTop (𝓝 (L.fourier q t)) := by
  set G : ℕ → L.Digit → ℂ := fun j a => eC (dotR a.1 (fun i => t i / (q : ℝ) ^ (j + 1))) with hG
  set F : ℕ → (ℕ → L.Digit) → ℂ := fun n ω => ∏ j ∈ Finset.range n, G j (ω j) with hF
  have hcont : Continuous fun x : Fin d → ℝ => eC (∑ i, t i * x i) := by unfold eC; fun_prop
  have hfourier : L.fourier q t = ∫ ω, eC (∑ i, t i * L.point q ω i) ∂L.seqMeasure := by
    unfold fourier cantorMeasure
    rw [integral_map (L.measurable_point q hq).aemeasurable hcont.aestronglyMeasurable]
  have hFmeas : ∀ n, Measurable (F n) := fun n =>
    Finset.measurable_prod _ fun j _ => (Measurable.of_discrete (f := G j)).comp
      (measurable_pi_apply j)
  have hnormG : ∀ j a, ‖G j a‖ = 1 := fun j a => norm_eC _
  have hlim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (eC (∑ i, t i * L.point q ω i))) := by
    intro ω
    have h1 : Tendsto (fun n => eC (∑ i, t i * L.partialPoint q n ω i)) atTop
        (𝓝 (eC (∑ i, t i * L.point q ω i))) :=
      (hcont.tendsto _).comp (L.tendsto_partialPoint q hq ω)
    refine h1.congr fun n => ?_
    rw [L.eC_partial]
  have hdom := tendsto_integral_of_dominated_convergence (μ := L.seqMeasure) (fun _ => (1 : ℝ))
    (fun n => (hFmeas n).aestronglyMeasurable) (integrable_const _)
    (fun n => Filter.Eventually.of_forall fun ω => by
      rw [hF]; simp only; rw [norm_prod]; simp [hnormG])
    (Filter.Eventually.of_forall hlim)
  rw [hfourier]
  refine hdom.congr fun n => ?_
  -- independence: the integral of a product over finitely many coordinates
  have hrestr : ∀ ω : ℕ → L.Digit, F n ω =
      (fun y : (Π j : Finset.range n, L.Digit) => ∏ j : Finset.range n, G j (y j))
        ((Finset.range n).restrict ω) := by
    intro ω
    simp only [hF, Finset.restrict]
    exact (Finset.prod_coe_sort (Finset.range n) (fun j => G j (ω j))).symm
  simp_rw [hrestr]
  have key := integral_restrict_infinitePi (μ := fun _ : ℕ => L.digitMeasure)
    (s := Finset.range n) (f := fun y => ∏ j : Finset.range n, G j (y j))
    (StronglyMeasurable.of_discrete.aestronglyMeasurable)
  rw [seqMeasure]
  refine key.trans ?_
  rw [integral_fintype_prod_eq_prod (fun (j : Finset.range n) (a : L.Digit) => G j a)]
  rw [← Finset.prod_coe_sort (Finset.range n)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [integral_digitMeasure, digitChar]
  exact (Finset.sum_coe_sort L.D (fun a => (L.w a : ℂ) * eC (dotR a _)))

/-- Inequality (1) of `FOURIER.md`: there are `m ≥ 1` and `λ > 0` (depending only on the
digit law and `q`) such that `|μ̂(a/q^ℓ)| ≤ exp(-λ D_q(m |a_i|, ℓ))` for all `a ∈ ℤ^d`,
`ℓ ≥ 0` and every coordinate `i`. -/
theorem norm_fourier_le (q : ℕ) (hq : 2 ≤ q) :
    ∃ m : ℕ, 0 < m ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ (a : Fin d → ℤ) (ℓ : ℕ) (i : Fin d),
      ‖L.fourier q (fun k => (a k : ℝ) / (q : ℝ) ^ ℓ)‖ ≤
        Real.exp (-lam * Dq q (m * (a i).natAbs) ℓ) := by
  obtain ⟨m, hm, lam, hlam, hprod⟩ := L.prod_factor_le q hq
  refine ⟨m, hm, lam, hlam, fun a ℓ i => ?_⟩
  have hlim := (L.fourier_tendsto_prod q hq (fun k => (a k : ℝ) / (q : ℝ) ^ ℓ)).norm
  refine le_of_tendsto hlim ?_
  rw [eventually_atTop]
  refine ⟨numDigits q (m * (a i).natAbs), fun n hn => ?_⟩
  rw [norm_prod]
  refine le_trans (le_of_eq ?_) (hprod a ℓ i n hn)
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← factor_eq_norm]
  congr 1
  funext k
  rw [div_div, ← pow_add, add_assoc]

end DigitLaw

end ChowYuIndependentBases
