import Conjectures.Erdos312UnitFractions.Reduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The improved exponent `√K log K` (`prime-spectrum.md`, Section 4)

Assembly of the headline bound from the main estimate (1) of `frequency-count.md` and the
subsum claim of Sections 1–3 of `prime-spectrum.md`.
-/

namespace Erdos312UnitFractions

open Real Finset Filter

/-- The properties of a compressed remainder used by the assembly arguments. -/
def IsRemainder (A R : Multiset ℕ) (x : ℝ) : Prop :=
  Compressed R ∧ (∀ n ∈ R, 2 ≤ n ∧ (n : ℝ) < Real.exp x ∧ ∃ m ∈ A, n ∣ m) ∧
    ∀ S ≤ R, ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1)

/-- `mass_le_heavyPart` in terms of `IsRemainder`. -/
lemma mass_le_heavyPart' (hF : FrequencyMainEstimate) :
    ∃ C x₀ : ℝ, 1 ≤ x₀ ∧ ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → 0 < gap A →
      ∀ x ≥ x₀, Real.log (gap A)⁻¹ ≤ x →
      ∃ R : Multiset ℕ, IsRemainder A R x ∧ mass A ≤ 1 + |C| * x + heavyPart x R := by
  obtain ⟨C, x₀, hx₀, h⟩ := mass_le_heavyPart hF
  refine ⟨C, x₀, hx₀, fun A hA hg x hx hlx => ?_⟩
  obtain ⟨R, h1, h2, h3, h4⟩ := h A hA hg x hx hlx
  refine ⟨R, ⟨h1, h2, h3⟩, ?_⟩
  have : C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  linarith

lemma heavy_facts {A R : Multiset ℕ} {x : ℝ} (hR : IsRemainder A R x) {p : ℕ}
    (hp : p ∈ heavySet x R) :
    p.Prime ∧ R.count p < p ∧ (p : ℝ) < Real.exp x ∧ (∃ m ∈ A, p ∣ m) ∧
      Real.log p / x < (R.count p : ℝ) * ((p : ℝ))⁻¹ := by
  obtain ⟨hpR, hpp, hlt⟩ := mem_heavySet.1 hp
  exact ⟨hpp, hR.1 p p hpp dvd_rfl, (hR.2.1 p hpR).2.1, (hR.2.1 p hpR).2.2, hlt⟩

/-- Heavy primes below `e^L` are counted by `P_A(L)`. -/
lemma card_small_heavy_le {A R : Multiset ℕ} {x : ℝ} (hA : ∀ n ∈ A, 0 < n)
    (hR : IsRemainder A R x) (L : ℝ) :
    ((heavySet x R).filter fun p : ℕ => (p : ℝ) < Real.exp L).card ≤
      primeDivisorCount A L := by
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hp, hpL⟩ := Finset.mem_filter.1 hp
  obtain ⟨hpp, -, -, ⟨m, hm, hdvd⟩, -⟩ := heavy_facts hR hp
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨m, Multiset.mem_toFinset.2 hm, ?_⟩, hpL⟩
  exact Nat.mem_primeFactors.2 ⟨hpp, hdvd, (hA m hm).ne'⟩

/-- The heavy mass splits at `e^L`: the part below is at most `P_A(L)`. -/
lemma heavyPart_le_split {A R : Multiset ℕ} {x : ℝ} (hA : ∀ n ∈ A, 0 < n)
    (hR : IsRemainder A R x) (L : ℝ) :
    heavyPart x R ≤ primeDivisorCount A L +
      ∑ p ∈ (heavySet x R).filter (fun p : ℕ => ¬ (p : ℝ) < Real.exp L),
        (R.count p : ℝ) * ((p : ℝ))⁻¹ := by
  rw [heavyPart, ← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => (p : ℝ) < Real.exp L)]
  have h1 := sum_heavy_le_card hR.1 (Finset.filter_subset
    (fun p : ℕ => (p : ℝ) < Real.exp L) (heavySet x R))
  have h2 : (((heavySet x R).filter fun p : ℕ => (p : ℝ) < Real.exp L).card : ℝ) ≤
      primeDivisorCount A L := by exact_mod_cast card_small_heavy_le hA hR L
  linarith

/-! ### Eventual inequalities -/

lemma eventually_log_pow_le (r : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ x₁ : ℝ, ∀ x ≥ x₁, Real.log x ^ r ≤ x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).bound (by norm_num : (0 : ℝ) < 1)
  have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (h.and h2)
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨h3, h4⟩ := hx₁ x hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg h4) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h3
  exact h3

/-- For large `x`: `1 ≤ log x`, `x ≤ x^{7/4}`, `x^{7/4} ≤ (x / log x)²`. -/
lemma spectrum_sizes : ∃ x₁ : ℝ, 1 ≤ x₁ ∧ ∀ x ≥ x₁, 1 ≤ Real.log x ∧ x ≤ x ^ (7 / 4 : ℝ) ∧
    x ^ (7 / 4 : ℝ) ≤ (x / Real.log x) ^ 2 := by
  obtain ⟨x₁, hx₁⟩ := eventually_log_pow_le 2 (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max x₁ (Real.exp 1), le_trans (Real.one_le_exp zero_le_one) (le_max_right _ _),
    fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxe
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  refine ⟨hlog, ?_, ?_⟩
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (7 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  · have h := hx₁ x ((le_max_left _ _).trans hx)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hx0 : (0 : ℝ) < x := by linarith
    have hl0 : (0 : ℝ) < Real.log x := by linarith
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc x ^ (7 / 4 : ℝ) * Real.log x ^ 2 ≤ x ^ (7 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = x ^ 2 := by
          rw [← Real.rpow_add hx0]; norm_num

/-! ### The number of heavy primes -/

/-- The total count of heavy primes (`prime-spectrum.md`, Section 4, and `heavy-primes.md`):
`#𝓗 ≤ C (x / log x)²`, assuming the subsum claim of Sections 1–3. -/
theorem heavy_card_total (hP : PrimeSubsumClaim) :
    ∃ C x₀ : ℝ, 0 ≤ C ∧ ∀ x ≥ x₀, ∀ A R : Multiset ℕ, IsRemainder A R x →
      ((heavySet x R).card : ℝ) ≤ C * (x / Real.log x) ^ 2 := by
  obtain ⟨a, C, x₀, ha, hP⟩ := hP
  obtain ⟨x₁, hx₁1, hx₁⟩ := spectrum_sizes
  refine ⟨2 + |C|, max x₀ x₁, by positivity, fun x hx A R hR => ?_⟩
  obtain ⟨hlog, hx74, hD⟩ := hx₁ x ((le_max_right _ _).trans hx)
  have hx1 : 1 ≤ x := hx₁1.trans ((le_max_right _ _).trans hx)
  have hx0 : (0 : ℝ) < x := by linarith
  have hl0 : (0 : ℝ) < Real.log x := by linarith
  set D := x / Real.log x
  rw [← Finset.card_filter_add_card_filter_not
    (fun p : ℕ => (p : ℝ) < x ^ (7 / 4 : ℝ))]
  push_cast
  -- small heavy primes
  have hsmall : (((heavySet x R).filter fun p : ℕ => (p : ℝ) < x ^ (7 / 4 : ℝ)).card : ℝ) ≤
      x ^ (7 / 4 : ℝ) + 1 := by
    have : ((heavySet x R).filter fun p : ℕ => (p : ℝ) < x ^ (7 / 4 : ℝ)) ⊆
        Finset.range ⌈x ^ (7 / 4 : ℝ)⌉₊ := by
      intro p hp
      rw [Finset.mem_range]
      exact Nat.lt_ceil.2 (Finset.mem_filter.1 hp).2
    have h1 := Finset.card_le_card this
    rw [Finset.card_range] at h1
    have h2 := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le (7 / 4 : ℝ))
    have : ((((heavySet x R).filter fun p : ℕ => (p : ℝ) < x ^ (7 / 4 : ℝ)).card : ℕ) : ℝ) ≤
        (⌈x ^ (7 / 4 : ℝ)⌉₊ : ℝ) := by exact_mod_cast h1
    linarith
  -- large heavy primes
  have hbig : (((heavySet x R).filter fun p : ℕ => ¬ (p : ℝ) < x ^ (7 / 4 : ℝ)).card : ℝ) <
      C * D ^ 2 := by
    by_contra hc
    rw [not_lt] at hc
    refine not_hasCloseSubsum hR.2.2 (m := fun p => R.count p) (fun p _ => le_rfl)
      (hP x ((le_max_left _ _).trans hx) _ _ (fun p hp => ?_) hc)
    obtain ⟨hp, hpx⟩ := Finset.mem_filter.1 hp
    rw [not_lt] at hpx
    obtain ⟨hpp, hlt, hpe, -, hheavy⟩ := heavy_facts hR hp
    refine ⟨hpp, hpx, hpe, hlt, ?_⟩
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlogp : Real.log x ≤ Real.log p :=
      Real.log_le_log hx0 (hx74.trans hpx)
    have h1 : (p : ℝ) / (a * D) = p * Real.log x / (a * x) := by
      simp only [D]; field_simp
    have h2 : p * Real.log x / (a * x) ≤ p * Real.log p / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]
      have h4 : Real.log x ≤ a * Real.log p := by nlinarith
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ p * x)
      nlinarith
    have h3 : p * Real.log p / x < R.count p := by
      have := mul_lt_mul_of_pos_left hheavy hpR
      rw [show (p : ℝ) * (Real.log p / x) = p * Real.log p / x by ring,
        show (p : ℝ) * ((R.count p : ℝ) * (p : ℝ)⁻¹) = R.count p by field_simp] at this
      exact this
    rw [h1]; exact (h2.trans h3.le)
  have hD1 : 1 ≤ D ^ 2 := by
    have : (1 : ℝ) ≤ x ^ (7 / 4 : ℝ) := hx1.trans hx74
    linarith
  have : C * D ^ 2 ≤ |C| * D ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  nlinarith

/-- **`prime-spectrum.md`, Section 4.** Assuming the main estimate (1) of `frequency-count.md`
and the subsum claim of Sections 1–3: with `x = max(x₀, log (1/Δ(A)))`,
`M(A) ≤ C (x / log x)²`. -/
theorem prime_spectrum_mass (hF : FrequencyMainEstimate) (hP : PrimeSubsumClaim) :
    ∃ C x₀ : ℝ, 0 < C ∧ Real.exp 1 ≤ x₀ ∧ ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → 0 < gap A →
      mass A ≤ C * (max x₀ (Real.log (gap A)⁻¹) / Real.log (max x₀ (Real.log (gap A)⁻¹))) ^ 2 := by
  obtain ⟨C₁, x₁, hx₁, hM⟩ := mass_le_heavyPart' hF
  obtain ⟨C₂, x₂, hC₂, hT⟩ := heavy_card_total hP
  obtain ⟨x₃, hx₃1, hx₃⟩ := spectrum_sizes
  set x₀ := max (max x₁ x₂) (max x₃ (Real.exp 1))
  refine ⟨2 + |C₁| + C₂, x₀, by positivity, le_trans (le_max_right _ _) (le_max_right _ _),
    fun A hA hg => ?_⟩
  set x := max x₀ (Real.log (gap A)⁻¹)
  have hxx₀ : x₀ ≤ x := le_max_left _ _
  have h1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxx₀
  have h2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxx₀
  have h3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx₀
  obtain ⟨R, hR, hm⟩ := hM A hA hg x h1 (le_max_right _ _)
  have hcard := hT x h2 A R hR
  have hH : heavyPart x R ≤ (heavySet x R).card := by
    have := sum_heavy_le_card hR.1 (Finset.Subset.refl (heavySet x R)); exact this
  obtain ⟨hlog, hx74, hD⟩ := hx₃ x h3
  have hx1 : 1 ≤ x := hx₃1.trans h3
  have hxD : x ≤ (x / Real.log x) ^ 2 := hx74.trans hD
  have hD1 : 1 ≤ (x / Real.log x) ^ 2 := hx1.trans hxD
  have : |C₁| * x ≤ |C₁| * (x / Real.log x) ^ 2 := mul_le_mul_of_nonneg_left hxD (abs_nonneg _)
  nlinarith

/-- **Headline theorem** (`README.md`, `prime-spectrum.md` (1)): assuming the main estimate
(1) of `frequency-count.md` and the subsum claim of Sections 1–3 of `prime-spectrum.md`,
there are `c > 0` and `K₀` such that `M(A) > K ≥ K₀` implies
`Δ(A) ≤ exp(-c √K log K)`. -/
theorem prime_spectrum_bound (hF : FrequencyMainEstimate) (hP : PrimeSubsumClaim) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → K < mass A →
      gap A ≤ Real.exp (-c * Real.sqrt K * Real.log K) := by
  obtain ⟨C₀, x₀, hC₀, hx₀, hM⟩ := prime_spectrum_mass hF hP
  set C := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  set c := 1 / (4 * Real.sqrt C)
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.2 hC0
  have hc : 0 < c := by positivity
  refine ⟨c, hc, max (max (C ^ 2) (Real.exp 1)) ((x₀ / c) ^ 2), fun K hK A hA hm => ?_⟩
  have hKC : C ^ 2 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hKe : Real.exp 1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKx : (x₀ / c) ^ 2 ≤ K := le_trans (le_max_right _ _) hK
  have hK1 : 1 ≤ K := (Real.one_le_exp zero_le_one).trans hKe
  have hK0 : 0 < K := by linarith
  have hlogK : 1 ≤ Real.log K := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hKe
  rcases (gap_nonneg A).eq_or_lt with h0 | hg
  · rw [← h0]; exact (Real.exp_pos _).le
  set x := max x₀ (Real.log (gap A)⁻¹)
  have hxx₀ : x₀ ≤ x := le_max_left _ _
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans (hx₀.trans hxx₀)
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (hx₀.trans hxx₀)
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hmass := hM A hA hg
  -- `K (log x)² < C x²`
  have hKx2 : K * Real.log x ^ 2 < C * x ^ 2 := by
    have h1 : K < C * (x / Real.log x) ^ 2 := by
      have : C₀ * (x / Real.log x) ^ 2 ≤ C * (x / Real.log x) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      linarith
    rw [div_pow, mul_div_assoc', lt_div_iff₀ (by positivity)] at h1
    exact h1
  -- `log x ≥ (1/4) log K`
  have hlx : Real.log K / 4 ≤ Real.log x := by
    have h1 : K ≤ C * x ^ 2 := by
      have : K ≤ K * Real.log x ^ 2 := le_mul_of_one_le_right hK0.le (by nlinarith)
      linarith
    have h2 : Real.log K ≤ Real.log C + 2 * Real.log x := by
      have := Real.log_le_log hK0 h1
      rw [Real.log_mul hC0.ne' (by positivity), Real.log_pow] at this
      push_cast at this; linarith
    have h3 : 2 * Real.log C ≤ Real.log K := by
      have := Real.log_le_log (by positivity) hKC
      rw [Real.log_pow] at this; push_cast at this; linarith
    linarith
  -- hence `c √K log K < x`
  have hmain : c * Real.sqrt K * Real.log K < x := by
    have hsq : (c * Real.sqrt K * Real.log K) ^ 2 < x ^ 2 := by
      have e1 : (c * Real.sqrt K * Real.log K) ^ 2 = K * Real.log K ^ 2 / (16 * C) := by
        simp only [c]
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0.le, div_pow, mul_pow, Real.sq_sqrt hC0.le]
        ring
      rw [e1, div_lt_iff₀ (by positivity)]
      have : K * Real.log K ^ 2 ≤ K * (4 * Real.log x) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hK0.le
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hx0.le hsq
  -- `x > x₀`, so `x = log (1/Δ)`
  have hx₀lt : x₀ ≤ c * Real.sqrt K * Real.log K := by
    have h1 : x₀ / c ≤ Real.sqrt K := by
      rcases le_or_gt (x₀ / c) 0 with h | h
      · exact h.trans (Real.sqrt_nonneg K)
      · exact Real.le_sqrt_of_sq_le hKx
    have h2 : x₀ ≤ c * Real.sqrt K := by rwa [div_le_iff₀ hc, mul_comm] at h1
    have : c * Real.sqrt K ≤ c * Real.sqrt K * Real.log K :=
      le_mul_of_one_le_right (by positivity) hlogK
    linarith
  have hxl : x = Real.log (gap A)⁻¹ := by
    rcases le_total x₀ (Real.log (gap A)⁻¹) with h | h
    · exact max_eq_right h
    · exfalso
      have : x = x₀ := max_eq_left h
      linarith
  rw [gap_eq_exp hg]
  refine Real.exp_le_exp.2 ?_
  rw [← hxl]
  have : -c * Real.sqrt K * Real.log K = -(c * Real.sqrt K * Real.log K) := by ring
  linarith

end Erdos312UnitFractions
