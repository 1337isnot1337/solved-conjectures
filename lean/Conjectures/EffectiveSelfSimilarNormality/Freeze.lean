import Conjectures.EffectiveSelfSimilarNormality.Visit
import Conjectures.EffectiveSelfSimilarNormality.Radical
import Conjectures.PisotRajchmanNormality.Homogeneous
import Conjectures.PisotRajchmanNormality.Reduction

/-!
# Changing the contraction ratios, and Fourier cancellation for lattice ratios
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

variable {m : ℕ} {p r r' t : Fin m → ℝ}

/-- The coded points of two systems with the same translations and nearby ratios. -/
lemma pt_sub_le (hr : Contracting r) {ρ D δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hr' : ∀ i, |r' i| ≤ ρ)
    (hD : ∀ ω : Code m, |pt r t ω| ≤ D) (hδ : ∀ i, |r i - r' i| ≤ δ) (ω : Code m) :
    |pt r t ω - pt r' t ω| ≤ δ * D / (1 - ρ) := by
  have hc' : Contracting r' := fun i => (hr' i).trans_lt hρ1
  obtain ⟨-, D', -, -, hD'0, -, -, hD'⟩ := exists_code_bounds hc' t
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD ω)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (ω 0))
  have h1ρ : 0 < 1 - ρ := by linarith
  have key : ∀ n (ω : Code m), |pt r t ω - pt r' t ω| ≤ δ * D / (1 - ρ) + ρ ^ n * (D + D') := by
    intro n
    induction n with
    | zero =>
      intro ω
      have h1 : 0 ≤ δ * D / (1 - ρ) := by positivity
      have h2 := abs_sub (pt r t ω) (pt r' t ω)
      rw [pow_zero, one_mul]
      linarith [hD ω, hD' ω]
    | succ n ih =>
      intro ω
      have e1 := pt_eq (t := t) hr ω 1
      have e2 := pt_eq (t := t) hc' ω 1
      set ω' : Code m := fun i => ω (1 + i)
      have e3 : pt r t ω - pt r' t ω
          = (r (ω 0) - r' (ω 0)) * pt r t ω' + r' (ω 0) * (pt r t ω' - pt r' t ω') := by
        rw [e1, e2]; simp only [PisotRajchmanNormality.trans, scale, range_one, sum_singleton, prod_singleton, range_zero,
          prod_empty]; ring
      rw [e3]
      calc _ ≤ δ * D + ρ * (δ * D / (1 - ρ) + ρ ^ n * (D + D')) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul (hδ _) (hD _) (abs_nonneg _) hδ0)
              (mul_le_mul (hr' _) (ih _) (abs_nonneg _) hρ0)
        _ = _ := by field_simp; ring
  have hlim : Tendsto (fun n : ℕ => δ * D / (1 - ρ) + ρ ^ n * (D + D')) atTop
      (𝓝 (δ * D / (1 - ρ) + 0 * (D + D'))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const _).const_add _
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key n ω

lemma norm_ft_sub_ft_le (hp : Weights p) {η : ℝ}
    (h : ∀ ω : Code m, |pt r t ω - pt r' t ω| ≤ η) (ξ : ℝ) :
    ‖ft ((codeLaw p).map (pt r t)) ξ - ft ((codeLaw p).map (pt r' t)) ξ‖
      ≤ 2 * Real.pi * |ξ| * η := by
  have hP := hp.isProbabilityMeasure_code
  have hm : ∀ r : Fin m → ℝ, Measurable fun ω : Code m => ex (ξ * pt r t ω) := fun r =>
    continuous_ex.measurable.comp ((measurable_pt r t).const_mul ξ)
  have hi : ∀ r : Fin m → ℝ, Integrable (fun ω : Code m => ex (ξ * pt r t ω)) (codeLaw p) :=
    fun r => Integrable.of_bound (hm r).aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_ex _).le)
  have he : ∀ r : Fin m → ℝ, ft ((codeLaw p).map (pt r t)) ξ
      = ∫ ω, ex (ξ * pt r t ω) ∂codeLaw p := fun r => by
    unfold ft
    exact integral_map (measurable_pt r t).aemeasurable
      (continuous_ex.comp (continuous_const_mul ξ)).aestronglyMeasurable
  rw [he, he, ← integral_sub (hi r) (hi r')]
  refine (norm_integral_le_of_norm_le_const (C := 2 * Real.pi * |ξ| * η)
    (ae_of_all _ fun ω => ?_)).trans (by simp)
  refine (norm_ex_sub_le _ _).trans ?_
  rw [← mul_sub, abs_mul, ← mul_assoc]
  gcongr
  exact h ω

variable {ν : Measure ℝ}

lemma ft_eq_sum (h : IsSelfSimilar ν p r t) (η : ℝ) :
    ft ν η = ∑ j, (p j : ℂ) * (ex (η * t j) * ft ν (r j * η)) := by
  have hP := h.prob
  have hc : Continuous fun u => ex (η * u) := continuous_ex.comp (continuous_const_mul η)
  have hm : ∀ j, Measurable fun u : ℝ => r j * u + t j := fun j => by fun_prop
  have hP' : ∀ j, IsProbabilityMeasure (ν.map fun u => r j * u + t j) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hm j).aemeasurable).2 hP
  conv_lhs => rw [ft, h.invariant]
  rw [integral_finsetSum_measure fun j _ => ?_]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_map (hm j).aemeasurable hc.aestronglyMeasurable,
      ENNReal.toReal_ofReal (h.weights.pos j).le, Complex.real_smul]
    congr 1
    unfold ft
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [← ex_add]; congr 1; ring
  · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_ex _).le)

/-- The one-letter bound. -/
lemma norm_ft_le_sum (h : IsSelfSimilar ν p r t) (η : ℝ) :
    ‖ft ν η‖ ≤ ∑ j, p j * ‖ft ν (r j * η)‖ := by
  rw [ft_eq_sum h]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_ex, one_mul, Complex.norm_real, Real.norm_of_nonneg (h.weights.pos j).le]

/-- The two-letter bound: the two orders of two letters have the same slope and different phases. -/
lemma norm_ft_le_two (h : IsSelfSimilar ν p r t) {i j : Fin m} (hij : i ≠ j) (η : ℝ) {U : ℝ}
    (hU : ∀ a b, ‖ft ν (r b * (r a * η))‖ ≤ U) :
    ‖ft ν η‖ ≤ (1 - 4 * (p i * p j) * nrm (η * ((1 - r j) * t i - (1 - r i) * t j)) ^ 2) * U := by
  classical
  let g : Fin m × Fin m → ℂ := fun x =>
    (p x.1 * p x.2 : ℝ) * (ex (η * (t x.1 + r x.1 * t x.2)) * ft ν (r x.2 * (r x.1 * η)))
  have e1 : ft ν η = ∑ x, g x := by
    rw [ft_eq_sum h, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ft_eq_sum h (r a * η), mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [g]
    rw [show η * (t a + r a * t b) = η * t a + r a * η * t b by ring, ex_add]
    push_cast; ring
  have hg : ∀ x, ‖g x‖ ≤ p x.1 * p x.2 * U := fun x => by
    have hpp : 0 < p x.1 * p x.2 := mul_pos (h.weights.pos _) (h.weights.pos _)
    simp only [g]
    rw [norm_mul, norm_mul, norm_ex, one_mul, Complex.norm_real, Real.norm_of_nonneg hpp.le]
    exact mul_le_mul_of_nonneg_left (hU _ _) hpp.le
  have hne : ((i, j) : Fin m × Fin m) ≠ (j, i) := fun h => hij (Prod.ext_iff.1 h).1
  have hmem : ((j, i) : Fin m × Fin m) ∈ univ.erase (i, j) := mem_erase.2 ⟨hne.symm, mem_univ _⟩
  have hpp : 0 < p i * p j := mul_pos (h.weights.pos _) (h.weights.pos _)
  have hpair : ‖g (i, j) + g (j, i)‖
      ≤ p i * p j * (2 - 4 * nrm (η * ((1 - r j) * t i - (1 - r i) * t j)) ^ 2) * U := by
    have e2 : g (i, j) + g (j, i) = (p i * p j : ℝ) * ((ex (η * (t i + r i * t j))
        + ex (η * (t j + r j * t i))) * ft ν (r j * (r i * η))) := by
      simp only [g]
      rw [show r i * (r j * η) = r j * (r i * η) by ring, mul_comm (p j)]; ring
    rw [e2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpp.le, mul_assoc (p i * p j)]
    refine mul_le_mul_of_nonneg_left ?_ hpp.le
    have h3 := norm_ex_add_ex_le (η * (t i + r i * t j)) (η * (t j + r j * t i))
    rw [show η * (t i + r i * t j) - η * (t j + r j * t i)
      = η * ((1 - r j) * t i - (1 - r i) * t j) by ring] at h3
    exact mul_le_mul h3 (hU _ _) (norm_nonneg _) ((norm_nonneg _).trans h3)
  have htot : ∑ x : Fin m × Fin m, p x.1 * p x.2 * U = U := by
    rw [← sum_mul, Fintype.sum_prod_type]
    simp only [← mul_sum, h.weights.sum, mul_one, one_mul]
  rw [← add_sum_erase _ _ (mem_univ ((i, j) : Fin m × Fin m)), ← add_sum_erase _ _ hmem] at htot
  rw [e1, ← add_sum_erase _ _ (mem_univ ((i, j) : Fin m × Fin m)), ← add_sum_erase _ _ hmem,
    ← add_assoc]
  refine (norm_add_le _ _).trans ?_
  have h4 : ‖∑ x ∈ (univ.erase ((i, j) : Fin m × Fin m)).erase (j, i), g x‖
      ≤ ∑ x ∈ (univ.erase ((i, j) : Fin m × Fin m)).erase (j, i), p x.1 * p x.2 * U :=
    (norm_sum_le _ _).trans (sum_le_sum fun x _ => hg x)
  simp only at htot
  nlinarith

/-- **Cancellation for lattice ratios.** The ratios are `± B ^ (-(n i / q))`, not all of the
exponents are integers, and `N` separated bands fit below the height of `ξ D`. -/
theorem frozen_decay {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B) (h : IsSelfSimilar ν p r t) {w₀ : ℝ}
    (hw0 : 0 < w₀) (hw : ∀ k, w₀ ≤ p k) {A : ℝ} (hA1 : 1 ≤ A) {q : ℕ} (hq : 1 ≤ q)
    {n : Fin m → ℕ} (hn : ∀ i, 0 < n i) (hnA : ∀ i, (n i : ℝ) / q ≤ A)
    (hr : ∀ i, |r i| = (B : ℝ) ^ (-((n i : ℝ) / q))) (hnon : ∃ i, ¬ q ∣ n i) {i j : Fin m}
    (hij : i ≠ j) {ξ : ℝ} (hξ : ξ * ((1 - r j) * t i - (1 - r i) * t j) ≠ 0) {N : ℕ}
    (hN : (A + 2 + A * (2 * A + m * A ^ 2)) * (20 * q) ^ (N + 2)
      ≤ Real.logb B |ξ * ((1 - r j) * t i - (1 - r i) * t j)|) :
    ‖ft ν ξ‖ ≤ (1 - w₀ ^ (2 * m * ⌊A * q⌋₊ + 1) *
      (4 * w₀ ^ 2 * (1 / (3 * (B : ℝ) ^ (A * q))) ^ 2)) ^ N := by
  classical
  have hP := h.prob
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have hB1 : (1 : ℝ) < B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hw1 : w₀ ≤ 1 := (hw i).trans (h.weights.sum ▸
    single_le_sum (f := p) (fun k _ => (h.weights.pos k).le) (mem_univ i))
  set D := (1 - r j) * t i - (1 - r i) * t j with hD
  -- the common divisor
  obtain ⟨ℓ, hℓ, hgcd⟩ := Finset.extract_gcd n (⟨i, mem_univ i⟩ : (univ : Finset (Fin m)).Nonempty)
  set g := univ.gcd n with hgdef
  have hℓ' : ∀ k, n k = g * ℓ k := fun k => hℓ k (mem_univ k)
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h0 => (hn i).ne' (by rw [hℓ', h0, zero_mul])
  have hℓ0 : ∀ k, 0 < ℓ k := fun k => Nat.pos_of_ne_zero fun h0 => (hn k).ne' (by rw [hℓ', h0, mul_zero])
  obtain ⟨iM, -, hiM⟩ := exists_max_image univ ℓ ⟨i, mem_univ i⟩
  set M := ℓ iM with hM
  have hMA : (M : ℝ) ≤ A * q := by
    have h1 := hnA iM
    rw [div_le_iff₀ hq0, hℓ'] at h1
    push_cast at h1
    refine le_trans ?_ h1
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hg0)
  have hMf : M ≤ ⌊A * q⌋₊ := Nat.le_floor hMA
  -- the reduced fraction
  set e := Nat.gcd g q with he
  have he0 : 0 < e := Nat.gcd_pos_of_pos_left _ hg0
  obtain ⟨a, ha⟩ : e ∣ g := Nat.gcd_dvd_left _ _
  obtain ⟨m', hm'⟩ : e ∣ q := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime a m' := by
    have := Nat.coprime_div_gcd_div_gcd (m := g) (n := q) he0
    rwa [← he, Nat.div_eq_of_eq_mul_right he0 ha, Nat.div_eq_of_eq_mul_right he0 hm'] at this
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => hg0.ne' (by rw [ha, h0, mul_zero])
  have hm'0 : m' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm'; omega
  have hm'2 : 2 ≤ m' := by
    by_contra hc
    have h1 : m' = 1 := by omega
    obtain ⟨k, hk⟩ := hnon
    refine hk ?_
    rw [hℓ', hm', h1, mul_one]
    exact Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _
  have hm'q : m' ≤ q := Nat.le_of_dvd (by omega) ⟨e, by rw [mul_comm]; exact hm'⟩
  set s := (a : ℝ) / m' with hs
  have hsg : s = (g : ℝ) / q := by
    have h1 : (e : ℝ) ≠ 0 := by positivity
    have h2 : (m' : ℝ) ≠ 0 := by positivity
    have h3 : (g : ℝ) = e * a := by exact_mod_cast ha
    have h4 : (q : ℝ) = e * m' := by exact_mod_cast hm'
    rw [hs, h3, h4]; field_simp
  have hs0 : 0 < s := by have : (0 : ℝ) < g := by exact_mod_cast hg0
                         rw [hsg]; positivity
  have hsA : s ≤ A := by
    refine le_trans ?_ (hnA i)
    rw [hsg, hℓ']; push_cast
    gcongr
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hℓ0 i)
  have haA : (a : ℝ) ≤ A * q := by
    have h1 : (a : ℝ) = s * m' := by rw [hs]; field_simp
    rw [h1]; gcongr
  set θ := (B : ℝ) ^ s with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hB0 _
  have hrθ : ∀ k, |r k| = (θ ^ ℓ k)⁻¹ := fun k => by
    rw [hr, hθ, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, ← Real.rpow_neg hB0.le, hsg, hℓ']
    congr 1; push_cast; ring
  -- the function along the levels
  let u : ℕ → ℝ := fun k => ‖ft ν (ξ / θ ^ k)‖
  have hshift : ∀ x k, ‖ft ν (r x * (ξ / θ ^ k))‖ = u (k + ℓ x) := by
    intro x k
    change _ = ‖ft ν (ξ / θ ^ (k + ℓ x))‖
    rw [← norm_ft_abs ν (r x * _), abs_mul, hrθ, ← norm_ft_abs ν (ξ / θ ^ (k + ℓ x))]
    congr 2
    rw [abs_div, abs_div, abs_of_pos (pow_pos hθ0 k), abs_of_pos (pow_pos hθ0 (k + ℓ x)), pow_add]
    field_simp
  have hshift2 : ∀ x y k, ‖ft ν (r y * (r x * (ξ / θ ^ k)))‖ = u (k + ℓ x + ℓ y) := by
    intro x y k
    change _ = ‖ft ν (ξ / θ ^ (k + ℓ x + ℓ y))‖
    rw [← norm_ft_abs ν (r y * _), abs_mul, abs_mul, hrθ, hrθ,
      ← norm_ft_abs ν (ξ / θ ^ (k + ℓ x + ℓ y))]
    congr 2
    rw [abs_div, abs_div, abs_of_pos (pow_pos hθ0 k), abs_of_pos (pow_pos hθ0 _), pow_add, pow_add]
    field_simp
  have hu : ∀ k, u k ≤ ∑ x, p x * u (k + ℓ x) := fun k =>
    (norm_ft_le_sum h _).trans (le_of_eq (sum_congr rfl fun x _ => by rw [hshift]))
  -- the loss at a level with a phase away from the integers
  set ε := 4 * w₀ ^ 2 * (1 / (3 * (B : ℝ) ^ (A * q))) ^ 2 with hε
  have hBA : 1 ≤ (B : ℝ) ^ (A * q) := Real.one_le_rpow hB1.le (by positivity)
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h1 : 1 / (3 * (B : ℝ) ^ (A * q)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc ε ≤ 4 * 1 ^ 2 * (1 / 3) ^ 2 := by rw [hε]; gcongr
      _ ≤ 1 := by norm_num
  have hloss : ∀ k, 1 / (3 * (B : ℝ) ^ a) ≤ nrm (|ξ * D| / θ ^ k) → ∀ U : ℝ, 0 ≤ U →
      (∀ k', k < k' → k' ≤ k + 2 * M → u k' ≤ U) → u k ≤ (1 - ε) * U := by
    intro k hk U hU0 hU
    refine (norm_ft_le_two h hij (ξ / θ ^ k) (U := U) fun x y => ?_).trans ?_
    · rw [hshift2]
      have := hℓ0 x; have := hiM x (mem_univ x); have := hiM y (mem_univ y)
      exact hU _ (by omega) (by omega)
    · refine mul_le_mul_of_nonneg_right ?_ hU0
      have h1 : nrm (ξ / θ ^ k * D) = nrm (|ξ * D| / θ ^ k) := by
        rw [div_mul_eq_mul_div]
        rcases abs_cases (ξ * D) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2]
        rw [neg_div, nrm_neg]
      rw [← hD, h1]
      have h3 : 1 / (3 * (B : ℝ) ^ (A * q)) ≤ nrm (|ξ * D| / θ ^ k) := by
        refine le_trans ?_ hk
        rw [← Real.rpow_natCast]
        gcongr
        exact hB1.le
      have h4 : w₀ ^ 2 ≤ p i * p j := by rw [sq]; exact mul_le_mul (hw i) (hw j) hw0.le (hw0.le.trans (hw i))
      have h5 : ε ≤ 4 * (p i * p j) * nrm (|ξ * D| / θ ^ k) ^ 2 := by
        rw [hε]
        have h6 : 0 ≤ 1 / (3 * (B : ℝ) ^ (A * q)) := by positivity
        have h7 := pow_le_pow_left₀ h6 h3 2
        exact mul_le_mul (by linarith) h7 (by positivity) (by linarith [sq_nonneg w₀])
      linarith
  -- the bands
  set C₀ := A + 2 + A * (2 * A + m * A ^ 2) with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  have hC₀2 : A + 2 ≤ C₀ := le_add_of_nonneg_right (by positivity)
  have hC₀3 : A * (2 * A + m * A ^ 2) ≤ C₀ := by rw [hC₀]; linarith
  set Λ := Real.logb B |ξ * D| with hΛ
  let R : ℕ → ℝ := fun v => C₀ * q ^ 2 * (20 * q) ^ v
  have h20 : (1 : ℝ) ≤ 20 * q := by linarith
  have hRlow : ∀ v, C₀ * q ^ 2 ≤ R v := fun v =>
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h20)
  have hRup : ∀ v < N, 10 * q * R v ≤ Λ / 2 := by
    intro v hv
    have h1 : C₀ * (20 * q) ^ (v + 3) ≤ Λ := by
      refine le_trans ?_ hN
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h20 (by omega)) hC₀0.le
    have h2 : 20 * q * R v ≤ C₀ * (20 * q) ^ (v + 3) := by
      have h3 : (q : ℝ) ^ 2 ≤ (20 * q) ^ 2 := by gcongr; linarith
      calc 20 * q * R v = C₀ * (20 * q) ^ (v + 1) * q ^ 2 := by simp only [R]; ring
        _ ≤ C₀ * (20 * q) ^ (v + 1) * (20 * q) ^ 2 := by gcongr
        _ = _ := by ring
    linarith
  have hR10 : ∀ v, R v ≤ 10 * q * R v := fun v =>
    le_mul_of_one_le_left ((by positivity : (0 : ℝ) ≤ C₀ * q ^ 2).trans (hRlow v)) (by linarith)
  have hgood : ∀ v, ∃ k : ℕ, v < N → R v ≤ Λ - k * s ∧ Λ - k * s ≤ 10 * q * R v ∧
      1 / (3 * (B : ℝ) ^ a) ≤ nrm (|ξ * D| / θ ^ k) := by
    intro v
    by_cases hv : v < N
    · have hR2 : A + 2 ≤ R v := by
        refine le_trans ?_ (hRlow v)
        exact hC₀2.trans (le_mul_of_one_le_right hC₀0.le (one_le_pow₀ hq1))
      have hR0 : 0 < 10 * q * R v := by positivity
      obtain ⟨k, hk⟩ := exists_good_level hB2 hB hm'2 ha1 hm'q hcop hsA hA1 (abs_pos.2 hξ) hR2
        (by linarith [hRup v hv])
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose lev hlev using hgood
  have hMq : 2 * (M : ℝ) + m * M ^ 2 ≤ (2 * A + m * A ^ 2) * q ^ 2 := by
    calc 2 * (M : ℝ) + m * M ^ 2 ≤ 2 * (A * q) + m * (A * q) ^ 2 := by gcongr
      _ ≤ 2 * (A * q ^ 2) + m * (A * q) ^ 2 := by
          gcongr
          exact le_self_pow₀ hq1 (by norm_num)
      _ = _ := by ring
  have hgapR : A * (2 * (M : ℝ) + m * M ^ 2) ≤ C₀ * q ^ 2 := by
    calc _ ≤ A * ((2 * A + m * A ^ 2) * q ^ 2) := by gcongr
      _ = A * (2 * A + m * A ^ 2) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hback : ∀ x y : ℕ, A * (2 * (M : ℝ) + m * M ^ 2) ≤ (y : ℝ) * s - x * s →
      x + 2 * M + m * M ^ 2 ≤ y := by
    intro x y hxy
    by_contra hc
    have h1 : (y : ℝ) < x + (2 * M + m * M ^ 2) := by
      have : y < x + (2 * M + m * M ^ 2) := by omega
      exact_mod_cast this
    have h2 : (y : ℝ) * s - x * s < A * (2 * (M : ℝ) + m * M ^ 2) := by
      have h3 : ((y : ℝ) - x) * s < (2 * M + m * M ^ 2) * s := by
        apply mul_lt_mul_of_pos_right _ hs0; linarith
      have h4 : (2 * (M : ℝ) + m * M ^ 2) * s ≤ (2 * (M : ℝ) + m * M ^ 2) * A := by gcongr
      linarith
    linarith
  have hfinal := visits h.weights hw0 hw1 hw hgcd ⟨iM, rfl⟩ hℓ0 (fun x => hiM x (mem_univ x)) hu
    (fun k => norm_ft_le ν _) hε0 hε1 N (fun s => lev (N - 1 - s))
    (fun s hs => hloss _ (hlev (N - 1 - s) (by omega)).2.2) (fun s' hs' => ?_) 0 (fun hN0 => ?_)
  · have hu0 : u 0 = ‖ft ν ξ‖ := by simp [u]
    rw [hu0] at hfinal
    refine hfinal.trans ?_
    have h1 : w₀ ^ (2 * m * ⌊A * q⌋₊ + 1) ≤ w₀ ^ (2 * m * M + 1) :=
      pow_le_pow_of_le_one hw0.le hw1 (by gcongr)
    have h2 : w₀ ^ (2 * m * M + 1) * ε ≤ 1 :=
      (mul_le_of_le_one_left hε0 (pow_le_one₀ hw0.le hw1)).trans hε1
    gcongr
  · obtain ⟨v, hv⟩ : ∃ v, N - 1 - s' = v + 1 := ⟨N - 1 - s' - 1, by omega⟩
    have hv' : N - 1 - (s' + 1) = v := by omega
    simp only [hv, hv']
    apply hback
    have h1 := (hlev (v + 1) (by omega)).1
    have h2 := (hlev v (by omega)).2.1
    have h3 : R (v + 1) = 20 * q * R v := by simp only [R]; ring
    have h4 : C₀ * q ^ 2 ≤ 10 * q * R v := (hRlow v).trans (hR10 v)
    linarith
  · have h1 := (hlev (N - 1) (by omega)).2.1
    have h2 := hRup (N - 1) (by omega)
    have h3 := hRlow (N - 1)
    have h5 := hR10 (N - 1)
    have h4 := hback 0 (lev (N - 1)) (by push_cast; linarith)
    change 0 + m * M ^ 2 ≤ lev (N - 1 - 0)
    rw [Nat.sub_zero]; omega

end EffectiveSelfSimilarNormality
