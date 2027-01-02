import Conjectures.Erdos312UnitFractions.Basic
import Conjectures.Erdos312UnitFractions.Compression
import Conjectures.Erdos312UnitFractions.Elementary
import Conjectures.Erdos312UnitFractions.Statements
import Conjectures.Erdos312UnitFractions.Reduction
import Conjectures.Erdos312UnitFractions.PrimeSpectrum
import Conjectures.Erdos312UnitFractions.Thresholds

/-!
# Erdős–Graham problem 312: partial bounds (partial formalization)

Lean companion to `results/erdos-312-unit-fractions`.

* `Basic`: the mass `M(A)`, the gap `Δ(A)` over submultisets, lifting of subsums, and the
  bounded-threshold facts (`gap_le_half`, `gap_le_one_sub_mass`).
* `Compression`: compression moves, existence of a compressed form, the optimal remainder
  (`compressed_remainder`).
* `Elementary`: Kovač's example (`kovac_gap`, `kovac_mass_unbounded`), prime-divisor counts,
  the cofactor constraints (5) of `frequency-count.md`, and the single-factor and mixture
  modulus inequalities.
* `Statements`: the target `Erdos312`, the count `P_A(L)`, and the note's analytic estimates
  as named propositions (`FrequencyMainEstimate`, `PrimeSubsumClaim`, `HeavyPrimeCount`,
  `CubeSubsumClaim`, `PackingMeasureBound`, `CurveSieveEstimate`).
* `Reduction`: display (2) of `frequency-count.md`, the composite theorem, the equivalence with
  the prime case, and the all-`K > 1` form.
* `PrimeSpectrum`: the `√K log K` exponent from the main estimate and the prime subsum claim.
* `Thresholds`: the heavy-prime theorem and the cube-root threshold theorem.

The analytic estimates are claims of the written note (Fourier comparison, determinant
packing, curve counting) and are not proved here; every theorem that uses one takes it as an
explicit hypothesis.
-/


namespace Erdos312UnitFractions

open Real Finset

/-- `Δ(A) < ε` says exactly that some subsum lies in `(1 - ε, 1]`. -/
theorem gap_lt_iff {A : Multiset ℕ} {ε : ℝ} :
    gap A < ε ↔ ∃ S ≤ A, 1 - ε < mass S ∧ mass S ≤ 1 := by
  constructor
  · intro h
    obtain ⟨S, hS, hm, h1⟩ := best_attained A
    refine ⟨S, hS, ?_, hm ▸ h1⟩
    unfold gap at h; linarith
  · rintro ⟨S, hS, h1, h2⟩
    have := le_best hS h2
    unfold gap; linarith

/-- The problem page's quantifiers: one `c`, every `K > 1`, and every multiset with
sufficiently many terms, where "sufficiently many" may depend on `K`. -/
def Erdos312Source : Prop :=
  ∃ c > 0, ∀ K > 1, ∃ N₀ : ℕ, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → N₀ ≤ Multiset.card A →
    K < mass A → ∃ S ≤ A, 1 - Real.exp (-c * K) < mass S ∧ mass S ≤ 1

/-- Padding by `N` copies of a large integer costs at most a prescribed `ε` in the gap. -/
lemma gap_le_gap_padded (A : Multiset ℕ) (N M : ℕ) :
    gap A ≤ gap (A + Multiset.replicate N M) + N * (M : ℝ)⁻¹ := by
  obtain ⟨S, hS, hm, h1⟩ := best_attained (A + Multiset.replicate N M)
  have hle : S - Multiset.replicate N M ≤ A := Multiset.sub_le_iff_le_add.2 hS
  have h2 : mass (S - Multiset.replicate N M) ≤ mass S := mass_mono (Multiset.sub_le_self _ _)
  have h3 := le_best hle (by linarith)
  have h4 : mass S ≤ mass (S - Multiset.replicate N M) + N * (M : ℝ)⁻¹ := by
    rw [← mass_replicate, ← mass_add]
    exact mass_mono (Multiset.sub_le_iff_le_add.1 le_rfl)
  unfold gap; linarith

/-- The lower bound on the number of terms is immaterial: the problem page's form is
equivalent to the form used in the note. -/
theorem erdos312_iff_source : Erdos312 ↔ Erdos312Source := by
  rw [erdos312_iff_allK]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun K hK => ⟨0, fun A hA _ hm => gap_lt_iff.1 (h K hK A hA hm)⟩⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c / 2, by positivity, fun K hK A hA hm => ?_⟩
    obtain ⟨N, hN⟩ := h K hK
    have hlt : Real.exp (-c * K) < Real.exp (-(c / 2) * K) :=
      Real.exp_lt_exp.2 (by nlinarith)
    set δ := Real.exp (-(c / 2) * K) - Real.exp (-c * K)
    have hδ : 0 < δ := sub_pos.2 hlt
    obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / δ)
    have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    have h1 : gap (A + Multiset.replicate N M) < Real.exp (-c * K) := by
      refine gap_lt_iff.2 (hN _ (fun n hn => ?_) (by simp) ?_)
      · rcases Multiset.mem_add.1 hn with hn | hn
        · exact hA n hn
        · rw [Multiset.eq_of_mem_replicate hn]; exact_mod_cast hM0
      · rw [mass_add]; linarith [mass_nonneg (Multiset.replicate N M)]
    have h2 : (N : ℝ) * (M : ℝ)⁻¹ < δ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hM0]
      rw [div_lt_iff₀ hδ] at hM; linarith
    have := gap_le_gap_padded A N M
    simp only [δ] at h2
    linarith

/-- The case `L = √K` of `heavy_primes_bound`: the linear exponent holds whenever
`P_A(√K) ≤ K/2`, with `K = M(A)`. -/
theorem heavy_primes_sqrt (hF : FrequencyMainEstimate) (hP : PrimeSubsumClaim)
    (hH : HeavyPrimeCount) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → K₀ ≤ mass A →
      (primeDivisorCount A (Real.sqrt (mass A)) : ℝ) ≤ mass A / 2 →
      gap A ≤ Real.exp (-c * mass A) := by
  obtain ⟨c, hc, K₀, h⟩ := heavy_primes_bound hF hP hH
  refine ⟨c, hc, max K₀ 1, fun A hA hK hp => ?_⟩
  have h1 : 1 ≤ mass A := (le_max_right _ _).trans hK
  have := h A hA ((le_max_left _ _).trans hK) _ (Real.sqrt_pos.2 (by linarith)) hp
  rwa [Real.mul_self_sqrt (by linarith), min_self] at this

/-- Dyadic layers: if `0 < a` and `y < 2^n a`, then `y` is at most `a` plus the sum of the
`2^j a ≤ y` with `j < n`. -/
lemma le_dyadic_layers {a y : ℝ} (ha : 0 < a) : ∀ n : ℕ, y < 2 ^ n * a →
    y ≤ a + ∑ j ∈ Finset.range n, if 2 ^ j * a ≤ y then 2 ^ j * a else 0
  | 0, h => by simp at h; simp [h.le]
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    by_cases hy : 2 ^ n * a ≤ y
    · have hall : ∑ j ∈ Finset.range n, (if 2 ^ j * a ≤ y then 2 ^ j * a else 0) =
          ∑ j ∈ Finset.range n, 2 ^ j * a := by
        refine Finset.sum_congr rfl fun j hj => ite_eq_left (le_trans ?_ hy)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hj).le) ha.le
      have hg : ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * a = (2 ^ n - 1) * a := by
        rw [← Finset.sum_mul, geom_sum_eq (by norm_num)]; norm_num
      rw [hall, hg, ite_eq_left hy]
      rw [pow_succ] at h; nlinarith
    · rw [ite_eq_right hy, add_zero]; exact le_dyadic_layers ha n (not_le.1 hy)

/-- **Product bound of `heavy-primes.md`.** For large `x`, the heavy primes of a compressed
remainder satisfy `∑ log p ≤ C x² / log x`. -/
theorem heavy_log_sum (hP : PrimeSubsumClaim) (hH : HeavyPrimeCount) :
    ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ A R : Multiset ℕ, IsRemainder A R x →
      ∑ p ∈ heavySet x R, Real.log p ≤ C * (x ^ 2 / Real.log x) := by
  obtain ⟨C₂, x₂, hC₂, hT⟩ := heavy_card_total hP
  obtain ⟨C₃, x₃, hH⟩ := hH
  obtain ⟨x₄, hx₄1, hx₄⟩ := spectrum_sizes
  refine ⟨16 * C₂ + |C₃|, max x₂ (max x₃ x₄), fun x hx A R hR => ?_⟩
  have h2 : x₂ ≤ x := (le_max_left _ _).trans hx
  have h3 : x₃ ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have h4 : x₄ ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  obtain ⟨hlog, -, -⟩ := hx₄ x h4
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  set a := 16 * Real.log x
  have ha : 0 < a := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / a) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ ha] at hn
  have hlogx : ∀ p ∈ heavySet x R, Real.log p < x := fun p hp => by
    obtain ⟨hpp, -, hpe, -, -⟩ := heavy_facts hR hp
    exact (Real.log_lt_iff_lt_exp (by exact_mod_cast hpp.pos)).2 hpe
  have hlayer : ∀ j ∈ Finset.range n,
      ∑ p ∈ heavySet x R, (if 2 ^ j * a ≤ Real.log p then 2 ^ j * a else 0) ≤
        |C₃| * (x ^ 2 / a) * (1 / 2) ^ j := by
    intro j _
    have hL : 0 < 2 ^ j * a := by positivity
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((heavySet x R).filter fun p : ℕ => 2 ^ j * a ≤ Real.log p).card : ℝ) ≤
        |C₃| * (x / (2 ^ j * a)) ^ 2 := by
      rcases le_or_gt (2 ^ j * a) x with hLx | hLx
      · refine (hH x h3 (2 ^ j * a) ?_ hLx _ (fun p => R.count p) (fun p hp => ?_)
          (not_hasCloseSubsum hR.2.2 fun p _ => le_rfl)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        · exact le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
        · obtain ⟨hp, hpL⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpp, hlt, hpe, -, hheavy⟩ := heavy_facts hR hp
          exact ⟨hpp, hpL, hpe, hlt, hheavy⟩
      · rw [Finset.filter_false_of_mem fun p hp hpL => by linarith [hlogx p hp]]
        simp; positivity
    refine (mul_le_mul_of_nonneg_right hcard hL.le).trans (le_of_eq ?_)
    rw [one_div, inv_pow]; field_simp
  have hgeom : ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  calc ∑ p ∈ heavySet x R, Real.log p
      ≤ ∑ p ∈ heavySet x R, (a + ∑ j ∈ Finset.range n,
          if 2 ^ j * a ≤ Real.log p then 2 ^ j * a else 0) :=
        Finset.sum_le_sum fun p hp => le_dyadic_layers ha n ((hlogx p hp).trans hn)
    _ = (heavySet x R).card * a + ∑ j ∈ Finset.range n, ∑ p ∈ heavySet x R,
          (if 2 ^ j * a ≤ Real.log p then 2 ^ j * a else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ C₂ * (x / Real.log x) ^ 2 * a + |C₃| * (x ^ 2 / a) * 2 := by
        refine add_le_add (mul_le_mul_of_nonneg_right (hT x h2 A R hR) ha.le) ?_
        refine (Finset.sum_le_sum hlayer).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (16 * C₂ + |C₃| / 8) * (x ^ 2 / Real.log x) := by
        simp only [a]; field_simp; ring
    _ ≤ (16 * C₂ + |C₃|) * (x ^ 2 / Real.log x) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C₃]) (by positivity)

/-- **Remaining obstruction in `heavy-primes.md`.** For fixed `ε, δ > 0`, a multiset of large
mass `K` whose gap is at least `e^{-ηK}`, with `η` small in terms of `ε, δ`, has at least
`(1 - δ) K` distinct prime divisors below `e^{ε√K}`. -/
theorem many_small_primes_sqrt (hF : FrequencyMainEstimate) (hP : PrimeSubsumClaim)
    (hH : HeavyPrimeCount) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > 0, ∃ K₀ : ℝ, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → K₀ ≤ mass A →
      Real.exp (-η * mass A) ≤ gap A →
      (1 - δ) * mass A ≤ primeDivisorCount A (ε * Real.sqrt (mass A)) := by
  obtain ⟨C, x₀, hC, hx₀, h⟩ := heavy_primes_mass hF hP hH
  set q := C * (1 + 1 / ε ^ 2)
  have hq : 0 < q := by positivity
  set η := min 1 (δ / q)
  have hη : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη, x₀ / η, fun A hA hK hg => ?_⟩
  have hg0 : 0 < gap A := (Real.exp_pos _).trans_le hg
  have hK' : x₀ ≤ η * mass A := by rw [div_le_iff₀ hη] at hK; linarith
  have hM : 0 < mass A := by
    by_contra hc
    nlinarith
  have hx : max x₀ (Real.log (gap A)⁻¹) ≤ η * mass A := by
    refine max_le hK' ?_
    have := Real.log_le_log (Real.exp_pos _) hg
    rw [Real.log_exp] at this
    rw [Real.log_inv]; linarith
  have hxp : 0 ≤ max x₀ (Real.log (gap A)⁻¹) := le_trans (by linarith) (le_max_left _ _)
  have h1 := h A hA hg0 (ε * Real.sqrt (mass A)) (mul_pos hε (Real.sqrt_pos.2 hM))
  rw [mul_pow, Real.sq_sqrt hM.le] at h1
  have h2 : max x₀ (Real.log (gap A)⁻¹) ^ 2 / (ε ^ 2 * mass A) ≤ η * mass A / ε ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 := pow_le_pow_left₀ hxp hx 2
    have h6 : (η * mass A) ^ 2 ≤ η * mass A * mass A := by
      have : η ≤ 1 := min_le_left _ _
      have h7 : 0 ≤ η * mass A * mass A := by positivity
      nlinarith
    nlinarith [sq_nonneg ε, mul_le_mul_of_nonneg_right (h5.trans h6) (sq_nonneg ε)]
  have h3 : C * (max x₀ (Real.log (gap A)⁻¹) +
      max x₀ (Real.log (gap A)⁻¹) ^ 2 / (ε ^ 2 * mass A)) ≤ q * η * mass A := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hx h2) hC.le).trans (le_of_eq ?_)
    simp only [q]; ring
  have h4 : q * η ≤ δ := by
    have := min_le_right 1 (δ / q)
    rw [le_div_iff₀ hq] at this
    linarith
  nlinarith

/-- **Remaining obstruction in `cube-threshold.md`.** For fixed `δ > 0`, a multiset of large
mass `K` whose gap is at least `e^{-ηK}`, with `η` small in terms of `δ`, has at least
`(1 - δ) K` distinct prime divisors below `exp(K^{1/3} (log K)^8)`. -/
theorem many_small_primes_cube (hF : FrequencyMainEstimate) (hH : HeavyPrimeCount)
    (hQ : CubeSubsumClaim) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ K₀ : ℝ, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → K₀ ≤ mass A →
      Real.exp (-η * mass A) ≤ gap A →
      (1 - δ) * mass A ≤ primeDivisorCount A (cubeCut (mass A)) := by
  obtain ⟨C, x₀, hC, hx₀, h⟩ := cube_threshold_mass hF hH hQ
  set η := min 1 (δ / C)
  have hη : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη, x₀ / η, fun A hA hK hg => ?_⟩
  have hg0 : 0 < gap A := (Real.exp_pos _).trans_le hg
  have hK' : x₀ ≤ η * mass A := by rw [div_le_iff₀ hη] at hK; linarith
  have hM : 0 < mass A := by
    by_contra hc
    nlinarith
  have hx : max x₀ (Real.log (gap A)⁻¹) ≤ η * mass A := by
    refine max_le hK' ?_
    have := Real.log_le_log (Real.exp_pos _) hg
    rw [Real.log_exp] at this
    rw [Real.log_inv]; linarith
  have h1 := h A hA hg0
  have hη1 : η * mass A ≤ mass A := mul_le_of_le_one_left hM.le (min_le_left _ _)
  have h2 : (primeDivisorCount A (cubeCut (max x₀ (Real.log (gap A)⁻¹))) : ℝ) ≤
      primeDivisorCount A (cubeCut (mass A)) := by
    exact_mod_cast primeDivisorCount_mono A
      (cubeCut_mono (hx₀.trans (le_max_left _ _)) (hx.trans hη1))
  have h3 := mul_le_mul_of_nonneg_left hx hC.le
  have h4 : C * η ≤ δ := by
    have := min_le_right 1 (δ / C)
    rw [le_div_iff₀ hC] at this
    linarith
  nlinarith

end Erdos312UnitFractions
