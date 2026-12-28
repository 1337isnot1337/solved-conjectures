import Conjectures.RadialLimitsSmallCoefficients.Step
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Theorem 1

The blocks of `Step.lean` are added up, and conditions (A), (B) and (C) are proved for the sum.
-/

open MeasureTheory Set Filter Topology Polynomial
open scoped Real

namespace RadialLimitsSmallCoefficients

noncomputable section

/-- The state of the construction: the partial sum, a bound for its exponents, a bound for the
coefficient sums, and the last radius. -/
structure St where
  F : ℂ[X]
  D : ℕ
  V : ℝ
  r : ℝ
  deg : ∀ n, F.coeff n ≠ 0 → n < D
  hr : r < 1

/-- The tolerance of step `k`. -/
def ep (k : ℕ) : ℝ := (1 / 2) ^ (k + 2)

theorem ep_pos (k : ℕ) : 0 < ep k := by unfold ep; positivity

theorem ep_lt_one (k : ℕ) : ep k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

theorem ep_hasSum : HasSum ep (1 / 2) := by
  have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right
    ((1 / 2) ^ 2)
  have e : ep = fun k => (1 / 2 : ℝ) ^ k * (1 / 2) ^ 2 := by ext k; rw [ep, pow_add]
  rw [e]; convert this using 1; norm_num

theorem ep_tendsto : Tendsto ep atTop (𝓝 0) := ep_hasSum.summable.tendsto_atTop_zero

/-- The relation between consecutive states. -/
structure Next (ω M : ℝ → ℝ) (g : Circle → ℂ) (ε : ℝ) (s s' : St) (P : ℂ[X]) : Prop where
  F_eq : s'.F = s.F + P
  r_lt : s.r < s'.r
  r_near : 1 - ε < s'.r
  low : ∀ n, P.coeff n ≠ 0 → s.D ≤ n
  high : ∀ n, P.coeff n ≠ 0 → n < s'.D
  D_lt : s.D < s'.D
  gauge : ∑' n, ‖P.coeff n‖ ^ 2 * ω ‖P.coeff n‖ ≤ ε
  V_eq : s'.V = s.V + e1 P
  major : 2 * s'.V ≤ M s'.r
  small : ∑' n, ‖P.coeff n‖ * s'.r ^ n ≤ ε * M 0
  cont : ∀ ζ : Circle, ∀ t : ℝ, s'.r ≤ t → t ≤ 1 →
    ‖s.F.eval (t * (ζ : ℂ)) - s.F.eval (ζ : ℂ)‖ ≤ ε
  bad : mT {ζ : Circle | ¬ (‖s'.F.eval (ζ : ℂ) - g ζ‖ ≤ 2 * ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ‖P.eval (t * (ζ : ℂ))‖ ≤ (1 + C1) * (‖g ζ - s.F.eval (ζ : ℂ)‖ + ε) + ε)} ≤
      ENNReal.ofReal (2 * ε)

theorem exists_next {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : Circle → ℂ}
    (hg : AEMeasurable g mT) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (s : St) :
    ∃ s' P, Next ω M g ε s s' P := by
  obtain ⟨P, r, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_step hω hM hg hε0 hε1 s.F s.D s.V s.r s.hr
  refine ⟨⟨s.F + P, s.D + P.natDegree + 1, s.V + e1 P, r, fun n hn => ?_, h3⟩, P, ?_⟩
  · by_contra hc
    apply hn
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by omega), add_zero]
    by_contra h'
    have := s.deg n h'
    omega
  · refine ⟨rfl, h1, h2, h4, fun n hn => ?_, by dsimp only; omega, h5, rfl, h6, h7, h8, ?_⟩
    · have := le_natDegree_of_ne_zero hn
      dsimp only; omega
    · simpa only [eval_add] using h9

section

variable {ω M : ℝ → ℝ} {g : ℕ → Circle → ℂ} {s : ℕ → St} {P : ℕ → ℂ[X]}

theorem exists_sequence (hω : IsGauge ω) (hM : IsMajorant M) (hg : ∀ k, AEMeasurable (g k) mT) :
    ∃ (s : ℕ → St) (P : ℕ → ℂ[X]), (s 0).F = 0 ∧ (s 0).V = 0 ∧ (s 0).r = 0 ∧
      ∀ k, Next ω M (g (k + 1)) (ep k) (s k) (s (k + 1)) (P k) := by
  choose f Q hf using fun (k : ℕ) (s : St) =>
    exists_next hω hM (hg (k + 1)) (ep_pos k) (ep_lt_one k) s
  let s0 : St := ⟨0, 0, 0, 0, fun n h => absurd (coeff_zero n) h, zero_lt_one⟩
  let s : ℕ → St := fun k => Nat.rec s0 (fun k t => f k t) k
  exact ⟨s, fun k => Q k (s k), rfl, rfl, rfl, fun k => hf k (s k)⟩

/-- The radii `r₀ < r₁ < ⋯`. -/
def rad (s : ℕ → St) (k : ℕ) : ℝ := (s (k + 1)).r

/-- The coefficients of the sum of the blocks. -/
def coef (P : ℕ → ℂ[X]) (n : ℕ) : ℂ := ∑' k, (P k).coeff n

/-- The sum of the power series. -/
def fn (P : ℕ → ℂ[X]) (z : ℂ) : ℂ := ∑' n, coef P n * z ^ n

variable (hM : IsMajorant M) (hF0 : (s 0).F = 0) (hV0 : (s 0).V = 0) (hr0 : (s 0).r = 0)
  (hs : ∀ k, Next ω M (g (k + 1)) (ep k) (s k) (s (k + 1)) (P k))

include hs

theorem rad_mono : StrictMono (rad s) := strictMono_nat_of_lt_succ fun k => (hs (k + 1)).r_lt

theorem D_mono : StrictMono fun k => (s k).D := strictMono_nat_of_lt_succ fun k => (hs k).D_lt

theorem rad_tendsto : Tendsto (rad s) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k => 1 - ep k) (h := fun _ => 1) ?_
    tendsto_const_nhds (fun k => (hs k).r_near.le) (fun k => (s (k + 1)).hr.le)
  simpa using tendsto_const_nhds.sub ep_tendsto

include hr0 in
theorem rad_pos (k : ℕ) : 0 < rad s k := by
  refine lt_of_lt_of_le ?_ ((rad_mono hs).monotone (Nat.zero_le k))
  have := (hs 0).r_lt
  rwa [hr0] at this

/-- Every exponent occurs in at most one block. -/
theorem block_unique {n j k : ℕ} (hj : (P j).coeff n ≠ 0) (hk : (P k).coeff n ≠ 0) : j = k := by
  have key : ∀ a b, a < b → (P a).coeff n ≠ 0 → (P b).coeff n ≠ 0 → False := by
    intro a b hab ha hb
    have h1 := (hs a).high n ha
    have h2 := (hs b).low n hb
    have h3 := (D_mono hs).monotone (show a + 1 ≤ b from hab)
    omega
  rcases lt_trichotomy j k with h | h | h
  · exact (key j k h hj hk).elim
  · exact h
  · exact (key k j h hk hj).elim

theorem coef_eq {φ : ℂ → ℝ} (h0 : φ 0 = 0) (n : ℕ) :
    φ (coef P n) = ∑' k, φ ((P k).coeff n) ∧ Summable fun k => φ ((P k).coeff n) := by
  by_cases h : ∃ k, (P k).coeff n ≠ 0
  · obtain ⟨k, hk⟩ := h
    have hz : ∀ j, j ≠ k → (P j).coeff n = 0 := fun j hj => by
      by_contra hc; exact hj (block_unique hs hc hk)
    refine ⟨?_, summable_of_ne_finset_zero (s := {k}) fun j hj => ?_⟩
    · rw [coef, tsum_eq_single k hz, tsum_eq_single k fun j hj => by rw [hz j hj, h0]]
    · rw [hz j (by simpa using hj), h0]
  · push Not at h
    simp [coef, h, h0]

theorem coef_summable (n : ℕ) : Summable fun k => (P k).coeff n :=
  Summable.of_norm (coef_eq hs (φ := fun z => ‖z‖) (by simp) n).2

/-- Condition (A). -/
theorem cond_A (hω : IsGauge ω) : Summable fun n => ‖coef P n‖ ^ 2 * ω ‖coef P n‖ := by
  set φ : ℂ → ℝ := fun c => ‖c‖ ^ 2 * ω ‖c‖ with hφ
  have h0 : φ 0 = 0 := by simp [hφ]
  have hn : ∀ c, 0 ≤ φ c := fun c => by
    rcases (norm_nonneg c).eq_or_lt with h | h
    · simp [hφ, ← h]
    · exact mul_nonneg (sq_nonneg _) (hω.pos _ h).le
  have hsum : Summable fun x : ℕ × ℕ => φ ((P x.1).coeff x.2) := by
    refine (summable_prod_of_nonneg fun x => hn _).2 ⟨fun k => summable_coeff h0 (P k), ?_⟩
    exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun n => hn _) (fun k => (hs k).gauge)
      ep_hasSum.summable
  refine hsum.prod_symm.prod.congr fun n => ?_
  exact (coef_eq hs h0 n).1.symm

theorem row_le (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ rad s k) :
    ∑' n, ‖(P k).coeff n‖ * x ^ n ≤ ep k * M 0 := by
  refine le_trans ?_ (hs k).small
  have hsm : ∀ y : ℝ, Summable fun n => ‖(P k).coeff n‖ * y ^ n := fun y =>
    summable_of_ne_finset_zero (s := (P k).support) fun n hn => by
      rw [notMem_support_iff.1 hn]; simp
  exact (hsm x).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hx n)
    (norm_nonneg _)) (hsm _)

theorem double_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun x : ℕ × ℕ => (P x.1).coeff x.2 * z ^ x.2 := by
  refine Summable.of_norm ?_
  simp only [norm_mul, norm_pow]
  refine (summable_prod_of_nonneg fun x => by positivity).2 ⟨fun k => ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := (P k).support) fun n hn => by
      dsimp only; rw [notMem_support_iff.1 hn]; simp
  · refine Summable.of_norm_bounded_eventually_nat (ep_hasSum.summable.mul_right (M 0)) ?_
    filter_upwards [(rad_tendsto hs).eventually_const_le hz] with k hk
    rw [Real.norm_of_nonneg (tsum_nonneg fun n => by positivity)]
    exact row_le hs k (norm_nonneg z) hk

theorem fn_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => coef P n * z ^ n) (fn P z) := by
  refine Summable.hasSum ?_
  refine (double_summable hs hz).prod_symm.prod.congr fun n => ?_
  exact (tsum_mul_right (f := fun k => (P k).coeff n) (a := z ^ n))

theorem fn_eq {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun k => (P k).eval z) (fn P z) := by
  have h := (double_summable hs hz).hasSum
  have h1 : HasSum (fun k => (P k).eval z) _ := h.prod_fiberwise fun k => by
    rw [eval_eq_sum, Polynomial.sum]
    exact hasSum_sum_of_ne_finset_zero fun n hn => by
      dsimp only; rw [notMem_support_iff.1 hn, zero_mul]
  have h2 : HasSum (fun n => coef P n * z ^ n) _ := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 h).prod_fiberwise fun n =>
    ((coef_summable hs n).hasSum).mul_right (z ^ n)
  rwa [← h2.tsum_eq] at h1

theorem eval_small (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ rad s k) : ‖(P k).eval z‖ ≤ ep k * M 0 := by
  refine le_trans ?_ (row_le hs k (norm_nonneg z) hz)
  rw [eval_eq_sum, Polynomial.sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_pow]
  refine Summable.sum_le_tsum _ (fun _ _ => by positivity) ?_
  exact summable_of_ne_finset_zero (s := (P k).support) fun n hn => by
    rw [notMem_support_iff.1 hn]; simp

include hV0 in
theorem V_eq (k : ℕ) : (s k).V = ∑ j ∈ Finset.range k, e1 (P j) := by
  induction k with
  | zero => simp [hV0]
  | succ k ih => rw [(hs k).V_eq, ih, Finset.sum_range_succ]

include hF0 in
theorem F_eq (k : ℕ) : (s k).F = ∑ j ∈ Finset.range k, P j := by
  induction k with
  | zero => simp [hF0]
  | succ k ih => rw [(hs k).F_eq, ih, Finset.sum_range_succ]

/-- The tail of the series is small inside the disc of radius `rad s k`. -/
theorem tail_le (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ rad s k) :
    ‖fn P z - ∑ j ∈ Finset.range k, (P j).eval z‖ ≤ ep k * 2 * M 0 := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt (s (k + 1)).hr
  have h := (hasSum_nat_add_iff' k).2 (fn_eq hs hz1)
  have hb : HasSum (fun j => ep (j + k) * M 0) (ep k * 2 * M 0) := by
    have := ep_hasSum.mul_left ((1 / 2 : ℝ) ^ k * M 0)
    convert this using 1
    · ext j; unfold ep; ring
    · unfold ep; ring
  refine h.norm_le_of_bounded hb fun j => ?_
  exact eval_small hs _ (hz.trans ((rad_mono hs).monotone (by omega)))

include hM hV0 hr0 in
/-- Condition (B). -/
theorem cond_B {z : ℂ} (hz : ‖z‖ < 1) : ‖fn P z‖ ≤ M ‖z‖ := by
  have hM0 := hM.pos 0 (by simp)
  have hMz : M 0 ≤ M ‖z‖ := hM.mono (by simp) ⟨norm_nonneg z, hz⟩ (norm_nonneg z)
  have hex : ∃ k, ‖z‖ ≤ rad s k := ((rad_tendsto hs).eventually_const_le hz).exists
  classical
  have h1 := Nat.find_spec hex
  have h2 := tail_le hs _ h1
  rcases hk : Nat.find hex with _ | k
  · rw [hk] at h2
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h2
    refine h2.trans ?_
    have : ep 0 * 2 * M 0 = 1 / 2 * M 0 := by unfold ep; ring
    linarith
  · have h3 : rad s k < ‖z‖ := not_le.1 (Nat.find_min hex (show k < Nat.find hex by omega))
    rw [hk] at h2
    have h4 : ‖∑ j ∈ Finset.range (k + 1), (P j).eval z‖ ≤ (s (k + 1)).V := by
      rw [V_eq hV0 hs]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_eval_le_e1 _ hz.le)
    have h5 : M (rad s k) ≤ M ‖z‖ := by
      exact hM.mono ⟨(rad_pos hr0 hs k).le, (s (k + 1)).hr⟩ ⟨norm_nonneg z, hz⟩ h3.le
    have h7 := (hs k).major
    have h8 : ep (k + 1) * 2 * M 0 ≤ 1 / 2 * M 0 := by
      have : ep (k + 1) ≤ 1 / 4 := by
        have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
          (show 2 ≤ k + 1 + 2 by omega)
        unfold ep; linarith
      nlinarith
    have h9 := norm_add_le (fn P z - ∑ j ∈ Finset.range (k + 1), (P j).eval z)
      (∑ j ∈ Finset.range (k + 1), (P j).eval z)
    rw [sub_add_cancel] at h9
    change 2 * (s (k + 1)).V ≤ M (rad s k) at h7
    linarith

/-- Almost every point is good at all large steps. -/
theorem ae_good : ∀ᵐ ζ : Circle ∂mT, ∀ᶠ k in atTop, ‖(s (k + 1)).F.eval (ζ : ℂ) - g (k + 1) ζ‖ ≤ 2 * ep k ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖(P k).eval (t * (ζ : ℂ))‖ ≤
      (1 + C1) * (‖g (k + 1) ζ - (s k).F.eval (ζ : ℂ)‖ + ep k) + ep k := by
  have h : ∑' k, mT {ζ : Circle | ¬ (‖(s (k + 1)).F.eval (ζ : ℂ) - g (k + 1) ζ‖ ≤ 2 * ep k ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖(P k).eval (t * (ζ : ℂ))‖ ≤
        (1 + C1) * (‖g (k + 1) ζ - (s k).F.eval (ζ : ℂ)‖ + ep k) + ep k)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hs k).bad)
    exact (ep_hasSum.summable.mul_left 2).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h] with ζ hζ
  filter_upwards [hζ] with k hk
  exact not_not.1 hk

include hF0 in
/-- Condition (C), and convergence of the partial sums along the block ends. -/
theorem cond_C (hdiff : ∀ᵐ ζ : Circle ∂mT, Tendsto (fun k => g (k + 1) ζ - g k ζ) atTop (𝓝 0)) :
    ∀ᵐ ζ : Circle ∂mT, (∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ t : ℝ, rad s k ≤ t →
        t ≤ rad s (k + 1) → ‖fn P (t * (ζ : ℂ)) - g (k + 1) ζ‖ ≤ b k) ∧
      Tendsto (fun k => (s k).F.eval (ζ : ℂ) - g k ζ) atTop (𝓝 0) := by
  filter_upwards [ae_good hs, hdiff] with ζ hg hd
  have h1 : Tendsto (fun k => (s k).F.eval (ζ : ℂ) - g k ζ) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero_norm' (hg.mono fun k hk => hk.1) ?_
    simpa using ep_tendsto.const_mul 2
  refine ⟨?_, h1⟩
  set u : ℕ → ℝ := fun k => ‖g (k + 1) ζ - (s k).F.eval (ζ : ℂ)‖ with hu
  have h2 : Tendsto u atTop (𝓝 0) := by
    have := (hd.sub h1).norm
    simp only [sub_zero, norm_zero] at this
    refine this.congr fun k => ?_
    rw [hu]; congr 1; ring
  refine ⟨fun k => ep (k + 1) * 2 * M 0 + ((1 + C1) * (u k + ep k) + ep k) + ep k + u k, ?_, ?_⟩
  · have e1 := (tendsto_add_atTop_iff_nat 1).2 ep_tendsto
    have := ((((e1.mul_const 2).mul_const (M 0)).add
      (((h2.add ep_tendsto).const_mul (1 + C1)).add ep_tendsto)).add ep_tendsto).add h2
    simpa using this
  · filter_upwards [hg, (rad_tendsto hs).eventually_const_lt zero_lt_one] with k hk hk0 t ht1 ht2
    have ht0 : 0 ≤ t := hk0.le.trans ht1
    have ht1' : t ≤ 1 := ht2.trans (s (k + 2)).hr.le
    have hn : ‖(t : ℂ) * ζ‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, Circle.norm_coe, mul_one]
    have a1 := tail_le hs (k + 1) (z := t * (ζ : ℂ)) (by rw [hn]; exact ht2)
    have a2 := hk.2 t ht0 ht1'
    have a3 := (hs k).cont ζ t ht1 ht1'
    have a4 : ∑ j ∈ Finset.range (k + 1), (P j).eval (t * (ζ : ℂ)) =
        (s k).F.eval (t * (ζ : ℂ)) + (P k).eval (t * (ζ : ℂ)) := by
      rw [Finset.sum_range_succ, F_eq hF0 hs, eval_finsetSum]
    rw [a4] at a1
    set x := fn P (t * (ζ : ℂ))
    set y := (s k).F.eval (t * (ζ : ℂ))
    set w := (P k).eval (t * (ζ : ℂ))
    set v := (s k).F.eval (ζ : ℂ)
    have e : x - g (k + 1) ζ = (x - (y + w)) + w + (y - v) - (g (k + 1) ζ - v) := by ring
    rw [e]
    have b1 := norm_sub_le ((x - (y + w)) + w + (y - v)) (g (k + 1) ζ - v)
    have b2 := norm_add_le ((x - (y + w)) + w) (y - v)
    have b3 := norm_add_le (x - (y + w)) w
    change _ ≤ ep (k + 1) * 2 * M 0 + ((1 + C1) * (‖g (k + 1) ζ - v‖ + ep k) + ep k) + ep k +
      ‖g (k + 1) ζ - v‖
    linarith

include hF0 in
/-- The polynomial `(s k).F` is a partial sum of the power series. -/
theorem F_eval (k : ℕ) (z : ℂ) :
    (s k).F.eval z = ∑ n ∈ Finset.range (s k).D, coef P n * z ^ n := by
  have hdeg : ∀ n, (s k).D ≤ n → (s k).F.coeff n = 0 := fun n hn => by
    by_contra hc; exact absurd ((s k).deg n hc) (by omega)
  rw [eval_eq_sum, Polynomial.sum]
  have hsub : (s k).F.support ⊆ Finset.range (s k).D := fun n hn =>
    Finset.mem_range.2 ((s k).deg n (mem_support_iff.1 hn))
  rw [Finset.sum_subset hsub fun n _ hn => by rw [notMem_support_iff.1 hn, zero_mul]]
  refine Finset.sum_congr rfl fun n hn => ?_
  congr 1
  rw [F_eq hF0 hs, finsetSum_coeff, coef]
  symm
  refine tsum_eq_sum fun j hj => ?_
  by_contra hc
  have h1 := (hs j).low n hc
  have h2 := (D_mono hs).monotone (show k ≤ j by simpa using hj)
  rw [Finset.mem_range] at hn
  omega

end

end

end RadialLimitsSmallCoefficients
