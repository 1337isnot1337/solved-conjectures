import Conjectures.RadialLimitsSmallCoefficients.Factor

/-!
# Lemma 5: polynomials that are small outside a small set

The polynomial of Lemma 5 is the product of `p (z ^ (D ^ j))` for `j < J`, with one factor `p`
from `Factor.lean` and a large integer `D`.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Real

namespace RadialLimitsSmallCoefficients

noncomputable section

/-- The sum of the absolute values of the coefficients. -/
def e1 (p : ℂ[X]) : ℝ := ∑' n, ‖p.coeff n‖

/-- The sum of the squared absolute values of the coefficients. -/
def e2 (p : ℂ[X]) : ℝ := ∑' n, ‖p.coeff n‖ ^ 2

theorem coeff_support_finite {φ : ℂ → ℝ} (h0 : φ 0 = 0) (p : ℂ[X]) :
    (Function.support fun n => φ (p.coeff n)).Finite := by
  refine p.support.finite_toSet.subset fun n hn => ?_
  rw [Finset.mem_coe, mem_support_iff]
  intro h; exact hn (by simp [h, h0])

theorem summable_coeff {φ : ℂ → ℝ} (h0 : φ 0 = 0) (p : ℂ[X]) :
    Summable fun n => φ (p.coeff n) :=
  summable_of_hasFiniteSupport (coeff_support_finite h0 p)

theorem e1_nonneg (p : ℂ[X]) : 0 ≤ e1 p := tsum_nonneg fun _ => norm_nonneg _

theorem e2_nonneg (p : ℂ[X]) : 0 ≤ e2 p := tsum_nonneg fun _ => sq_nonneg _

theorem e2_eq_sum (p : ℂ[X]) : e2 p = ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 := by
  refine tsum_eq_sum fun n hn => ?_
  rw [notMem_support_iff.1 hn]; simp

theorem coeff_le_e1 (p : ℂ[X]) (n : ℕ) : ‖p.coeff n‖ ≤ e1 p :=
  (summable_coeff (φ := fun z => ‖z‖) (by simp) p).le_tsum n fun _ _ => norm_nonneg _

theorem coeff_sq_le_e2 (p : ℂ[X]) (n : ℕ) : ‖p.coeff n‖ ^ 2 ≤ e2 p :=
  (summable_coeff (φ := fun z => ‖z‖ ^ 2) (by simp) p).le_tsum n fun _ _ => sq_nonneg _

theorem coeff_mul_expand (p q : ℂ[X]) {N : ℕ} (hN : p.natDegree < N) (n : ℕ) :
    (p * expand ℂ N q).coeff n = p.coeff (n % N) * q.coeff (n / N) := by
  have hN0 : 0 < N := by omega
  rw [coeff_mul, Finset.sum_eq_single (n % N, N * (n / N))]
  · rw [mul_comm N, coeff_expand_mul hN0]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    dsimp only at hab ⊢
    by_cases ha : a < N
    · rw [coeff_expand hN0]
      split_ifs with hd
      · obtain ⟨k, rfl⟩ := hd
        exfalso; apply hne
        have h1 : n % N = a := by rw [← hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have h2 : n / N = k := by
          rw [← hab, Nat.add_mul_div_left _ _ hN0, Nat.div_eq_of_lt ha, zero_add]
        rw [h1, h2]
      · rw [mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (Nat.mod_add_div n N)) h

/-- Sums over the digits `n % N` and `n / N` factor. -/
theorem tsum_digits {φ : ℂ → ℝ} (h0 : φ 0 = 0) (p q : ℂ[X]) {N : ℕ} (hN : p.natDegree < N) :
    ∑' n, φ (p.coeff (n % N)) * φ (q.coeff (n / N)) =
      (∑' n, φ (p.coeff n)) * ∑' n, φ (q.coeff n) := by
  have : NeZero N := ⟨by omega⟩
  have h1 : ∑' n, φ (p.coeff n) = ∑' i : Fin N, φ (p.coeff i) := by
    rw [(tsum_fintype _).trans (Fin.sum_univ_eq_sum_range (fun i => φ (p.coeff i)) N)]
    refine tsum_eq_sum fun n hn => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hn; omega), h0]
  rw [h1, mul_comm, tsum_mul_tsum_of_summable_norm (summable_coeff h0 q).norm
    (Summable.of_finite.norm), ← (Nat.divModEquiv N).tsum_eq]
  refine tsum_congr fun n => ?_
  simp [Nat.divModEquiv, mul_comm]

theorem e2_mul_expand (p q : ℂ[X]) {N : ℕ} (hN : p.natDegree < N) :
    e2 (p * expand ℂ N q) = e2 p * e2 q := by
  unfold e2
  rw [← tsum_digits (φ := fun z => ‖z‖ ^ 2) (by simp) p q hN]
  exact tsum_congr fun n => by rw [coeff_mul_expand p q hN, norm_mul, mul_pow]

theorem e1_mul_expand (p q : ℂ[X]) {N : ℕ} (hN : p.natDegree < N) :
    e1 (p * expand ℂ N q) = e1 p * e1 q := by
  unfold e1
  rw [← tsum_digits (φ := fun z => ‖z‖) (by simp) p q hN]
  exact tsum_congr fun n => by rw [coeff_mul_expand p q hN, norm_mul]

/-- The product of `p (z ^ (D ^ j))` for `j < J`. -/
def Psi (p : ℂ[X]) (D : ℕ) : ℕ → ℂ[X]
  | 0 => 1
  | J + 1 => p * expand ℂ D (Psi p D J)

theorem Psi_eval (p : ℂ[X]) (D J : ℕ) (z : ℂ) :
    (Psi p D (J + 1)).eval z = p.eval z * (Psi p D J).eval (z ^ D) := by
  rw [Psi, eval_mul, expand_eval]

section

variable {p : ℂ[X]} {D : ℕ} (hD : p.natDegree < D) (hp : p.coeff 0 = 1)
include hD

theorem Psi_e2 (J : ℕ) : e2 (Psi p D J) = e2 p ^ J := by
  induction J with
  | zero =>
    rw [pow_zero, Psi, e2, tsum_eq_single 0]
    · simp
    · intro n hn; simp [coeff_one, hn]
  | succ J ih => rw [Psi, e2_mul_expand _ _ hD, ih, pow_succ']

include hp

theorem Psi_coeff_zero (J : ℕ) : (Psi p D J).coeff 0 = 1 := by
  induction J with
  | zero => simp [Psi]
  | succ J ih => rw [Psi, coeff_mul_expand _ _ hD, Nat.zero_mod, Nat.zero_div, hp, ih, mul_one]

theorem Psi_coeff_le {η : ℝ} (hη : η ≤ 1) (hc : ∀ n, 1 ≤ n → ‖p.coeff n‖ ≤ η) (J : ℕ) :
    ∀ n, 1 ≤ n → ‖(Psi p D J).coeff n‖ ≤ η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hc 1 le_rfl)
  induction J with
  | zero =>
    intro n hn
    simpa [Psi, coeff_one, show n ≠ 0 by omega] using hη0
  | succ J ih =>
    intro n hn
    rw [Psi, coeff_mul_expand _ _ hD, norm_mul]
    have hq : ∀ m, ‖(Psi p D J).coeff m‖ ≤ 1 := fun m => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [Psi_coeff_zero hD hp]; simp
      · exact (ih m hm).trans hη
    rcases Nat.eq_zero_or_pos (n % D) with h | h
    · rw [h, hp, norm_one, one_mul]
      refine ih _ ?_
      have := Nat.mod_add_div n D
      rcases Nat.eq_zero_or_pos (n / D) with h' | h'
      · rw [h, h'] at this; omega
      · exact h'
    · calc _ ≤ η * 1 := mul_le_mul (hc _ h) (hq _) (norm_nonneg _) hη0
        _ = η := mul_one _

omit hp in
/-- Close to the centre the product is close to `1`. -/
theorem Psi_small {α ϑ : ℝ} (hα1 : α ≤ 1) (hα : ∀ w : ℂ, ‖w‖ ≤ α → ‖p.eval w‖ ≤ Real.exp ϑ)
    (J : ℕ) : ∀ w : ℂ, ‖w‖ ≤ α → ‖(Psi p D J).eval w‖ ≤ Real.exp (ϑ * J) := by
  induction J with
  | zero => intro w _; simp [Psi]
  | succ J ih =>
    intro w hw
    have h1 : ‖w ^ D‖ ≤ α := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (hw.trans hα1) (by omega)).trans hw
    rw [Psi_eval, norm_mul]
    calc _ ≤ Real.exp ϑ * Real.exp (ϑ * J) :=
          mul_le_mul (hα w hw) (ih _ h1) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

omit hp in
/-- Size of the product along a radius that ends at a good point. -/
theorem Psi_radius {α β ϑ C : ℝ} {good : Circle → Prop} {b : Circle → ℝ} {c : ℝ}
    (hϑ : 0 ≤ ϑ) (hC : 1 ≤ C) (hc : 0 ≤ c) (hc2 : c ≤ 1 / 2) (hb : ∀ ζ, 0 ≤ b ζ)
    (hα1 : α ≤ 1) (hα : ∀ w : ℂ, ‖w‖ ≤ α → ‖p.eval w‖ ≤ Real.exp ϑ)
    (hβD : β ^ D ≤ α)
    (hβ : ∀ ζ : Circle, ∀ r : ℝ, β ≤ r → r ≤ 1 → ‖p.eval (r * (ζ : ℂ)) - p.eval (ζ : ℂ)‖ ≤ ϑ)
    (h1 : ∀ ζ, good ζ → ‖p.eval (ζ : ℂ)‖ ≤ Real.exp (-c + b ζ) + ϑ)
    (h2 : ∀ ζ : Circle, good ζ → ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖p.eval (r * (ζ : ℂ))‖ ≤ C) (J : ℕ) :
    ∀ ζ : Circle, (∀ j < J, good (ζ ^ D ^ j)) →
      ‖(Psi p D J).eval (ζ : ℂ)‖ ≤
        Real.exp (-(c * J) + ∑ j ∈ Finset.range J, b (ζ ^ D ^ j) + 4 * ϑ * J) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖(Psi p D J).eval (r * (ζ : ℂ))‖ ≤
        C * Real.exp (∑ j ∈ Finset.range J, b (ζ ^ D ^ j) + 4 * ϑ * J) := by
  -- absorbing the additive errors
  have habs : ∀ ζ, Real.exp (-c + b ζ) + ϑ + ϑ ≤ Real.exp (-c + b ζ + 4 * ϑ) := by
    intro ζ
    have a1 : 1 / 2 ≤ Real.exp (-c + b ζ) := by
      linarith [Real.add_one_le_exp (-c + b ζ), hb ζ]
    have a2 := Real.add_one_le_exp (4 * ϑ)
    rw [Real.exp_add (-c + b ζ)]
    nlinarith [Real.exp_pos (-c + b ζ)]
  induction J with
  | zero => intro ζ _; simpa [Psi] using fun _ _ _ => hC
  | succ J ih =>
    intro ζ hg
    have hg0 : good ζ := by simpa using hg 0 (by omega)
    have hpow : ∀ j, (ζ ^ D) ^ D ^ j = ζ ^ D ^ (j + 1) := fun j => by rw [← pow_mul, pow_succ']
    have ih' := ih (ζ ^ D) fun j hj => by rw [hpow]; exact hg _ (by omega)
    simp only [hpow] at ih'
    rw [Finset.sum_range_succ' _ J, pow_zero, pow_one]
    set s := ∑ j ∈ Finset.range J, b (ζ ^ D ^ (j + 1)) with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => hb _
    refine ⟨?_, fun r hr0 hr1 => ?_⟩
    · rw [Psi_eval, norm_mul, ← Circle.coe_pow]
      calc _ ≤ Real.exp (-c + b ζ + 4 * ϑ) * Real.exp (-(c * J) + s + 4 * ϑ * J) :=
            mul_le_mul ((h1 ζ hg0).trans (by linarith [habs ζ])) ih'.1 (norm_nonneg _)
              (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring
    · rw [Psi_eval, norm_mul]
      have e : ((r : ℂ) * ζ) ^ D = ((r ^ D : ℝ) : ℂ) * ((ζ ^ D : Circle) : ℂ) := by
        rw [mul_pow]; push_cast; rfl
      rw [e]
      have hrD0 : 0 ≤ r ^ D := pow_nonneg hr0 _
      rcases le_or_gt β r with hr | hr
      · have a1 : ‖p.eval (r * (ζ : ℂ))‖ ≤ Real.exp (-c + b ζ + 4 * ϑ) := by
          have := norm_add_le (p.eval (r * (ζ : ℂ)) - p.eval (ζ : ℂ)) (p.eval (ζ : ℂ))
          rw [sub_add_cancel] at this
          linarith [hβ ζ r hr hr1, h1 ζ hg0, habs ζ]
        calc _ ≤ Real.exp (-c + b ζ + 4 * ϑ) * (C * Real.exp (s + 4 * ϑ * J)) :=
              mul_le_mul a1 (ih'.2 _ hrD0 (pow_le_one₀ hr0 hr1)) (norm_nonneg _) (Real.exp_pos _).le
          _ = C * Real.exp (-c + (s + b ζ) + 4 * ϑ * (J + 1)) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
              push_cast; linarith
      · have a2 : ‖((r ^ D : ℝ) : ℂ) * ((ζ ^ D : Circle) : ℂ)‖ ≤ α := by
          rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hrD0]
          exact (pow_le_pow_left₀ hr0 hr.le _).trans hβD
        calc _ ≤ C * Real.exp (ϑ * J) :=
              mul_le_mul (h2 ζ hg0 r hr0 hr1) (Psi_small hD hα1 hα J _ a2) (norm_nonneg _)
                (by linarith)
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
              have := hb ζ
              have : 0 ≤ ϑ * J := by positivity
              push_cast; linarith

end

/-- Polynomials are uniformly continuous along radii up to the circle. -/
theorem exists_radial (p : ℂ[X]) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ ζ : Circle, ∀ r : ℝ, β ≤ r → r ≤ 1 →
      ‖p.eval (r * (ζ : ℂ)) - p.eval (ζ : ℂ)‖ ≤ ϑ := by
  obtain ⟨τ, hτ0, hτ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous p.continuous.continuousOn)
    ϑ hϑ
  have hβ0 : 0 ≤ 1 - min (τ / 2) 1 := by linarith [min_le_right (τ / 2) 1]
  have hβ1 : 0 < min (τ / 2) 1 := by positivity
  refine ⟨1 - min (τ / 2) 1, hβ0, by linarith, fun ζ r hr hr1 => ?_⟩
  have hr0 : 0 ≤ r := hβ0.trans hr
  have n1 : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe, mul_one]
  have := hτ (r * (ζ : ℂ)) (by rw [mem_closedBall_zero_iff, n1]; exact hr1) (ζ : ℂ) (by simp) (by
    rw [dist_eq_norm, show (r : ℂ) * ζ - ζ = ((r - 1 : ℝ) : ℂ) * ζ by push_cast; ring, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith [min_le_left (τ / 2) 1])
  rw [dist_eq_norm] at this
  exact this.le

/-- The absolute constant of Lemma 5. -/
def C1 : ℝ := Real.exp 21

/-- **Lemma 5.** The bound `B` for the sum of squares does not depend on `η`. -/
theorem lemma5 {L κ : ℝ} (hL : 1 ≤ L) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → η < 1 → ∃ (Ψ : ℂ[X]) (E : Set Circle), MeasurableSet E ∧
      mT E ≤ ENNReal.ofReal κ ∧ Ψ.coeff 0 = 1 ∧ (∀ n, 1 ≤ n → ‖Ψ.coeff n‖ ≤ η) ∧ e2 Ψ ≤ B ∧
      ∀ ζ : Circle, ζ ∉ E → ‖Ψ.eval (ζ : ℂ)‖ ≤ Real.exp (-L) ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ‖Ψ.eval (r * (ζ : ℂ))‖ ≤ C1 := by
  set δ := κ / (56 * L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδL : 56 * L * δ = κ := by rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 := by nlinarith
  obtain ⟨K, hK, hfac⟩ := exists_factor hδ0 hδ1 hδ0 hδ1
  refine ⟨Real.exp (7 * L * K), Real.exp_pos _, fun η hη0 hη1 => ?_⟩
  -- the scale `h`, the number of factors `J` and the error `ϑ`
  set h := min (1 / 20) (η ^ 2 / K) with hh
  have h0 : 0 < h := by positivity
  have h1 : h ≤ 1 / 20 := min_le_left _ _
  have hKh : K * h ≤ η ^ 2 := by
    calc K * h ≤ K * (η ^ 2 / K) := by gcongr; exact min_le_right _ _
      _ = η ^ 2 := by field_simp
  set J := ⌈6 * L / h⌉₊ with hJ
  have hJ1 : 6 * L ≤ J * h := by
    have := Nat.le_ceil (6 * L / h)
    rwa [div_le_iff₀ h0] at this
  have hJ2 : J * h ≤ 7 * L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 6 * L / h by positivity)
    have h3 : (J : ℝ) * h < (6 * L / h + 1) * h := by gcongr
    rw [add_mul, div_mul_cancel₀ _ h0.ne'] at h3
    linarith
  have hJ0 : (1 : ℝ) ≤ J := by
    by_contra hc
    nlinarith [not_le.1 hc]
  set ϑ : ℝ := 1 / (40 * J) with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  have hϑJ : ϑ * J = 1 / 40 := by rw [hϑ]; field_simp
  have hϑh : ϑ ≤ h := by
    have : ϑ * J ≤ h * J := by rw [hϑJ]; nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hϑ1 : ϑ ≤ 1 / 20 := hϑh.trans h1
  obtain ⟨p, hp0, hpK, hpg⟩ := hfac h h0 h1 ϑ hϑ0 (by nlinarith)
  rw [← e2_eq_sum] at hpK
  have hpc : ∀ n, 1 ≤ n → (p - 1).coeff n = p.coeff n := fun n hn => by
    rw [coeff_sub, coeff_one, ite_eq_right (by omega), sub_zero]
  have hpη : ∀ n, 1 ≤ n → ‖p.coeff n‖ ≤ η := fun n hn => by
    have := ((coeff_sq_le_e2 (p - 1) n).trans hpK).trans hKh
    rw [hpc n hn] at this
    exact le_of_sq_le_sq this hη0.le
  have hpe : e2 p ≤ 1 + K * h := by
    have s1 := summable_coeff (φ := fun z => ‖z‖ ^ 2) (by simp) p
    have s2 := summable_coeff (φ := fun z => ‖z‖ ^ 2) (by simp) (p - 1)
    have : e2 (p - 1) = ∑' n, ‖p.coeff (n + 1)‖ ^ 2 := by
      rw [e2, s2.tsum_eq_zero_add]
      simp [coeff_one, hp0]
    rw [e2, s1.tsum_eq_zero_add, ← this, hp0]
    simpa using hpK
  -- continuity near the centre and near the circle
  obtain ⟨α, hα0, hα⟩ := Metric.continuousAt_iff.1 (p.continuous.continuousAt (x := 0)) ϑ hϑ0
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_radial p hϑ0
  set α' := min (α / 2) 1 with hα'
  have hα'0 : 0 < α' := by positivity
  obtain ⟨D, hDd, hDα⟩ := ((eventually_gt_atTop p.natDegree).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).eventually_le_const hα'0)).exists
  set good : Circle → Prop := fun ζ => 2 * δ * h ≤ ‖1 - (ζ : ℂ)‖ with hgood
  set b : Circle → ℝ := fun ζ => δ * bump h ζ with hb
  have hbc : Continuous b := continuous_const.mul ((bump_cont h0).comp circle_coe_cont)
  have hD0 : ∀ j, 0 < D ^ j := fun j => Nat.pow_pos (by omega)
  have hrad := Psi_radius (p := p) (D := D) hDd (good := good) (b := b) (c := h / 3)
    (C := Real.exp 20) hϑ0.le (Real.one_le_exp (by norm_num)) (by positivity) (by linarith)
    (fun ζ => mul_nonneg hδ0.le (bump_nonneg _ _)) (min_le_right _ _)
    (fun w hw => by
      have a1 : ‖p.eval w - p.eval 0‖ < ϑ := by
        have := hα (x := w) (by
          rw [dist_zero_right]; exact (hw.trans (min_le_left _ _)).trans_lt (by linarith))
        rwa [dist_eq_norm] at this
      rw [← coeff_zero_eq_eval_zero, hp0] at a1
      have a2 := norm_add_le (p.eval w - 1) 1
      rw [sub_add_cancel, norm_one] at a2
      linarith [Real.add_one_le_exp ϑ])
    hDα
    hβ
    (fun ζ hζ => by
      have := (hpg ζ hζ).1
      rwa [neg_div] at this)
    (fun ζ hζ r hr0 hr1 => ((hpg ζ hζ).2 r hr0 hr1).trans (by
      have a1 := Real.add_one_le_exp 1
      have a2 : Real.exp 20 = Real.exp 19 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have a3 := Real.one_le_exp (show (0 : ℝ) ≤ 19 by norm_num)
      nlinarith)) J
  -- the exceptional set
  set s : Circle → ℝ := fun ζ => ∑ j ∈ Finset.range J, b (ζ ^ D ^ j) with hs
  have hsc : Continuous s := continuous_finsetSum _ fun j _ => hbc.comp (continuous_pow _)
  set E1 : Set Circle := {ζ | 1 / 4 ≤ s ζ} with hE1
  set N : Set Circle := {ζ | ‖1 - (ζ : ℂ)‖ < 2 * δ * h} with hN
  have hNo : IsOpen N := isOpen_lt (by fun_prop) continuous_const
  set E2 : Set Circle := ⋃ j ∈ Finset.range J, (fun ζ : Circle => ζ ^ D ^ j) ⁻¹' N with hE2
  have hE2m : MeasurableSet E2 := Finset.measurableSet_biUnion _ fun j _ =>
    (continuous_pow _).measurable hNo.measurableSet
  have hbi : ∀ j, ∫ ζ, b (ζ ^ D ^ j) ∂mT ≤ δ * h := fun j => by
    have hm := pow_preserving (hD0 j)
    have e : ∫ ζ, b (ζ ^ D ^ j) ∂mT = ∫ ζ, b ζ ∂mT := by
      rw [← integral_map (φ := fun ζ : Circle => ζ ^ D ^ j) hm.measurable.aemeasurable
        hbc.aestronglyMeasurable, hm.map_eq]
    rw [e, hb, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mean_bump_le h0 (by linarith)) hδ0.le
  have m1 : mT.real E1 ≤ κ / 2 := by
    have a1 := mul_meas_ge_le_integral_of_nonneg (μ := mT) (f := s)
      (Eventually.of_forall fun ζ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg hδ0.le (bump_nonneg _ _)) (integrable_mT hsc) (1 / 4)
    have a2 : ∫ ζ, s ζ ∂mT ≤ J * (δ * h) := by
      change ∫ ζ, ∑ j ∈ Finset.range J, b (ζ ^ D ^ j) ∂mT ≤ _
      have hint : ∀ j ∈ Finset.range J, Integrable (fun ζ : Circle => b (ζ ^ D ^ j)) mT :=
        fun j _ => integrable_mT (hbc.comp (continuous_pow _))
      rw [integral_finsetSum _ hint]
      refine (Finset.sum_le_sum fun j _ => hbi j).trans ?_
      simp
    have a3 : J * (δ * h) ≤ δ * (7 * L) := by nlinarith
    change 1 / 4 * mT.real E1 ≤ _ at a1
    linarith
  have m2 : mT.real E2 ≤ κ / 2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have a1 : ∀ j ∈ Finset.range J, mT.real ((fun ζ : Circle => ζ ^ D ^ j) ⁻¹' N) ≤
        2 * (2 * δ * h) := fun j _ => by
      rw [(pow_preserving (hD0 j)).measureReal_preimage hNo.measurableSet.nullMeasurableSet]
      exact measure_near_one (by positivity) (by nlinarith)
    refine (Finset.sum_le_sum a1).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith
  refine ⟨Psi p D J, E1 ∪ E2, (isClosed_le continuous_const hsc).measurableSet.union hE2m, ?_,
    Psi_coeff_zero hDd hp0 J, Psi_coeff_le hDd hp0 hη1.le hpη J, ?_, fun ζ hζ => ?_⟩
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans (by linarith))
  · rw [Psi_e2 hDd]
    calc e2 p ^ J ≤ (Real.exp (K * h)) ^ J := by
          refine pow_le_pow_left₀ (e2_nonneg p) (hpe.trans ?_) _
          linarith [Real.add_one_le_exp (K * h)]
      _ = Real.exp (J * (K * h)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by
          calc (J : ℝ) * (K * h) = K * (J * h) := by ring
            _ ≤ K * (7 * L) := by gcongr
            _ = 7 * L * K := by ring)
  · simp only [mem_union, not_or] at hζ
    have hs1 : s ζ ≤ 1 / 4 := (not_le.1 hζ.1).le
    have hg : ∀ j < J, good (ζ ^ D ^ j) := fun j hj => by
      by_contra hc
      exact hζ.2 (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) (not_le.1 hc))
    obtain ⟨r1, r2⟩ := hrad ζ hg
    have e1 : h / 3 * J = J * h / 3 := by ring
    have e2 : 4 * ϑ * J = 1 / 10 := by linear_combination 4 * hϑJ
    refine ⟨r1.trans (Real.exp_le_exp.2 ?_), fun r hr0 hr1 => (r2 r hr0 hr1).trans ?_⟩
    · change -(h / 3 * J) + s ζ + 4 * ϑ * J ≤ -L
      linarith
    · rw [← Real.exp_add, C1]
      refine Real.exp_le_exp.2 ?_
      change 20 + (s ζ + 4 * ϑ * J) ≤ 21
      linarith

end

end RadialLimitsSmallCoefficients
