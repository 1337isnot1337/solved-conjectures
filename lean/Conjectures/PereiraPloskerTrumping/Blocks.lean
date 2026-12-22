module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

/-! # Signed lacunary blocks -/

@[expose] public section

open Finset

namespace PereiraPloskerTrumping

/-- The block length. -/
def len (k : ℕ) : ℕ := 4 ^ (k + 1)

lemma len_pos (k : ℕ) : 0 < len k := by unfold len; positivity

lemma len_succ (k : ℕ) : len (k + 1) = 4 * len k := by unfold len; ring

/-! ### Alternating sums of functions with one natural scale -/

lemma alternating_bound (D : ℕ → ℝ) (h0 : ∀ k, 0 ≤ D k) (hD : Antitone D) (m : ℕ) :
    ∀ K, 0 ≤ ∑ i ∈ range m, (-1) ^ i * D (K + i) ∧ ∑ i ∈ range m, (-1) ^ i * D (K + i) ≤ D K := by
  induction m with
  | zero => intro K; simpa using h0 K
  | succ m ih =>
    intro K
    obtain ⟨h1, h2⟩ := ih (K + 1)
    have e : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * D (K + i) =
        D K - ∑ i ∈ range m, (-1) ^ i * D (K + 1 + i) := by
      rw [sum_range_succ', sub_eq_add_neg, add_comm, ← sum_neg_distrib]
      congr 1
      · simp
      · refine sum_congr rfl fun i _ => ?_
        rw [show K + (i + 1) = K + 1 + i by ring]; ring
    have h3 := hD (show K ≤ K + 1 by omega)
    rw [e]; constructor <;> linarith

lemma geom_head (K m : ℕ) : ∑ i ∈ range m, (len (K + i) : ℝ) ≤ len (K + m) / 3 := by
  induction m with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ m ih =>
    rw [sum_range_succ, show K + (m + 1) = K + m + 1 by ring, len_succ]
    push_cast; linarith

lemma geom_tail (K m : ℕ) : ∑ i ∈ range m, 1 / (len (K + i) : ℝ) ≤ 4 / 3 * (1 / len K) := by
  have h : ∑ i ∈ range m, 1 / (len (K + i) : ℝ) ≤ 4 / 3 * (1 / len K) - 4 / 3 * (1 / len (K + m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, show K + (m + 1) = K + m + 1 by ring, len_succ]
      have : (0 : ℝ) < len (K + m) := by exact_mod_cast len_pos _
      push_cast
      have e : 4 / 3 * (1 / (4 * (len (K + m) : ℝ))) = 4 / 3 * (1 / len (K + m)) - 1 / len (K + m) := by
        field_simp; ring
      rw [e]; linarith
  have : (0 : ℝ) < len (K + m) := by exact_mod_cast len_pos _
  have h2 : 0 ≤ 4 / 3 * (1 / (len (K + m) : ℝ)) := by positivity
  linarith

/-- Alternating sums stay uniformly small when each term is close to a constant below its scale
and decays above it. -/
lemma lacunary_bound (D : ℕ → ℝ) (h0 : ∀ k, 0 ≤ D k) (hD : Antitone D) (E : ℕ → ℂ) (e : ℂ)
    (he : ‖e‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (h1 : ∀ k, ‖E k - e‖ ≤ 18 * (len k * r))
    (h2 : ∀ k, ‖E k‖ * (len k * r) ≤ 10) (K m : ℕ) :
    ‖∑ i ∈ range m, (-1 : ℂ) ^ i * D (K + i) * E (K + i)‖ ≤ 40 * D K := by
  -- the initial part, below the scale
  have head : ∀ n, (∀ i < n, len (K + i) * r ≤ 1) →
      ‖∑ i ∈ range n, (-1 : ℂ) ^ i * D (K + i) * E (K + i)‖ ≤ 25 * D K := by
    intro n hn'
    rcases n with _ | n
    · simpa using h0 K
    have hn : len (K + (n + 1)) * r ≤ 4 := by
      have := hn' n (Nat.lt_succ_self _)
      rw [show K + (n + 1) = K + n + 1 by ring, len_succ]; push_cast; linarith
    generalize n + 1 = n at hn
    have e1 : ∑ i ∈ range n, (-1 : ℂ) ^ i * D (K + i) * E (K + i) =
        ((∑ i ∈ range n, (-1) ^ i * D (K + i) : ℝ) : ℂ) * e +
          ∑ i ∈ range n, (-1 : ℂ) ^ i * D (K + i) * (E (K + i) - e) := by
      push_cast; rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    obtain ⟨a1, a2⟩ := alternating_bound D h0 hD n K
    have e2 : ‖((∑ i ∈ range n, (-1) ^ i * D (K + i) : ℝ) : ℂ) * e‖ ≤ D K := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a1]
      calc _ ≤ D K * 1 := mul_le_mul a2 he (norm_nonneg _) (h0 K)
        _ = D K := mul_one _
    have e3 : ‖∑ i ∈ range n, (-1 : ℂ) ^ i * D (K + i) * (E (K + i) - e)‖ ≤ 24 * D K := by
      calc _ ≤ ∑ i ∈ range n, D K * (18 * (len (K + i) * r)) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (h0 _)]
            exact mul_le_mul (hD (by omega)) (h1 _) (norm_nonneg _) (h0 K)
        _ = D K * (18 * ((∑ i ∈ range n, (len (K + i) : ℝ)) * r)) := by
            rw [← mul_sum, ← mul_sum, sum_mul]
        _ ≤ D K * (18 * (len (K + n) / 3 * r)) := by
            have := geom_head K n
            have := h0 K
            gcongr
        _ ≤ _ := by nlinarith [h0 K]
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith)
  by_cases hall : ∀ n < m, len (K + n) * r ≤ 1
  · exact (head m hall).trans (by linarith [h0 K])
  · push Not at hall
    classical
    have hex : ∃ n, n < m ∧ 1 < len (K + n) * r := hall
    set n := Nat.find hex with hn
    obtain ⟨hnm, hnr⟩ := Nat.find_spec hex
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hnm.le
    have hhead := head n fun i hi => by
      by_contra hcon
      exact Nat.find_min hex hi ⟨hi.trans hnm, not_le.1 hcon⟩
    have hr0 : 0 < r := by
      rcases hr.eq_or_lt with h | h
      · exfalso
        have h3 : (len (K + n) : ℝ) * r = 0 := by simp [← h]
        have h4 : 1 < (len (K + n) : ℝ) * r := hnr
        linarith
      · exact h
    have htail : ‖∑ i ∈ range p, (-1 : ℂ) ^ (n + i) * D (K + (n + i)) * E (K + (n + i))‖ ≤
        15 * D K := by
      calc _ ≤ ∑ i ∈ range p, D K * (10 / r * (1 / len (K + n + i))) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (h0 _), ← add_assoc]
            refine mul_le_mul (hD (by omega)) ?_ (norm_nonneg _) (h0 K)
            have hl : (0 : ℝ) < len (K + n + i) := by exact_mod_cast len_pos _
            rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity), mul_comm r]
            exact h2 _
        _ = D K * (10 / r * ∑ i ∈ range p, 1 / (len (K + n + i) : ℝ)) := by
            rw [← mul_sum, ← mul_sum]
        _ ≤ D K * (10 / r * (4 / 3 * (1 / len (K + n)))) := by
            have := geom_tail (K + n) p
            have := h0 K
            gcongr
        _ ≤ _ := by
            have hl : (0 : ℝ) < len (K + n) := by exact_mod_cast len_pos _
            have : 10 / r * (4 / 3 * (1 / len (K + n))) ≤ 15 := by
              rw [show 10 / r * (4 / 3 * (1 / (len (K + n) : ℝ))) = 40 / (3 * (len (K + n) * r)) by
                field_simp; norm_num, div_le_iff₀ (by positivity)]
              linarith
            nlinarith [h0 K]
    rw [hp, sum_range_add]
    exact (norm_add_le _ _).trans (by linarith)

/-! ### Block estimates -/

/-- The weighted sum over a block, a positive run followed by a negative run. -/
noncomputable def blockD (L : ℕ) (w : ℂ) : ℂ :=
  (1 / (L : ℂ) ^ 2) * ∑ i ∈ range L,
    ((L + i + 1 : ℕ) * w ^ (L + i + 1) - (2 * L + i + 1 : ℕ) * w ^ (2 * L + i + 1))

lemma norm_pow_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) : ‖w ^ n - 1‖ ≤ n * ‖1 - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : w ^ (n + 1) - 1 = w * (w ^ n - 1) - (1 - w) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    push_cast
    nlinarith [norm_nonneg (w ^ n - 1), norm_nonneg w]

lemma blockD_near {L : ℕ} (hL : 0 < L) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖blockD L w - (-1)‖ ≤ 18 * (L * ‖1 - w‖) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have e : blockD L w - (-1) = (1 / (L : ℂ) ^ 2) * ∑ i ∈ range L,
      ((L + i + 1 : ℕ) * (w ^ (L + i + 1) - 1) - (2 * L + i + 1 : ℕ) * (w ^ (2 * L + i + 1) - 1)) := by
    have h1 : ∀ i ∈ range L, ((L + i + 1 : ℕ) * (w ^ (L + i + 1) - 1) -
        (2 * L + i + 1 : ℕ) * (w ^ (2 * L + i + 1) - 1) : ℂ) =
        ((L + i + 1 : ℕ) * w ^ (L + i + 1) - (2 * L + i + 1 : ℕ) * w ^ (2 * L + i + 1)) + L :=
      fun i _ => by push_cast; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add, blockD]
    field_simp
    ring
  rw [e, norm_mul]
  have h2 : ‖∑ i ∈ range L, (((L + i + 1 : ℕ) : ℂ) * (w ^ (L + i + 1) - 1) -
      ((2 * L + i + 1 : ℕ) : ℂ) * (w ^ (2 * L + i + 1) - 1))‖ ≤ L * (13 * L ^ 2 * ‖1 - w‖) := by
    have : ∑ i ∈ range L, (13 * (L : ℝ) ^ 2 * ‖1 - w‖) = L * (13 * L ^ 2 * ‖1 - w‖) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [← this]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    have hi : i + 1 ≤ L := mem_range.1 hi
    have b1 : ((L + i + 1 : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast (by omega : L + i + 1 ≤ 2 * L)
    have b2 : ((2 * L + i + 1 : ℕ) : ℝ) ≤ 3 * L := by
      exact_mod_cast (by omega : 2 * L + i + 1 ≤ 3 * L)
    have key : ∀ (n : ℕ) (c : ℝ), (n : ℝ) ≤ c → ‖(n : ℂ) * (w ^ n - 1)‖ ≤ c ^ 2 * ‖1 - w‖ := by
      intro n c hc
      have hn : (0 : ℝ) ≤ n := by positivity
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖w ^ n - 1‖ ≤ c * (c * ‖1 - w‖) :=
            mul_le_mul hc ((norm_pow_sub_one_le hw n).trans (by gcongr)) (norm_nonneg _)
              (hn.trans hc)
        _ = _ := by ring
    refine (norm_sub_le _ _).trans ((add_le_add (key _ _ b1) (key _ _ b2)).trans (le_of_eq ?_))
    ring
  have h3 : ‖1 / (L : ℂ) ^ 2‖ = 1 / (L : ℝ) ^ 2 := by simp
  rw [h3]
  calc 1 / (L : ℝ) ^ 2 * _ ≤ 1 / (L : ℝ) ^ 2 * (L * (13 * L ^ 2 * ‖1 - w‖)) := by gcongr
    _ = 13 * (L * ‖1 - w‖) := by field_simp
    _ ≤ _ := by nlinarith [mul_nonneg hL'.le (norm_nonneg (1 - w))]

lemma telescoped (w : ℂ) (a m : ℕ) :
    (1 - w) * ∑ i ∈ range m, ((a + i + 1 : ℕ) : ℂ) * w ^ (a + i + 1) =
      a * w ^ (a + 1) + ∑ i ∈ range m, w ^ (a + i + 1) - (a + m : ℕ) * w ^ (a + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    push_cast; ring

lemma telescoped_norm {w : ℂ} (hw : ‖w‖ ≤ 1) (a m : ℕ) :
    ‖(1 - w) * ∑ i ∈ range m, ((a + i + 1 : ℕ) : ℂ) * w ^ (a + i + 1)‖ ≤ 2 * a + 2 * m := by
  have hp : ∀ n : ℕ, ‖w ^ n‖ ≤ 1 := fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
  rw [telescoped]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(a : ℂ) * w ^ (a + 1)‖ ≤ a := by
    rw [norm_mul, Complex.norm_natCast]; exact mul_le_of_le_one_right (by positivity) (hp _)
  have h2 : ‖((a + m : ℕ) : ℂ) * w ^ (a + m + 1)‖ ≤ a + m := by
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_of_le_one_right (by positivity) (hp _)).trans (by push_cast; exact le_rfl)
  have h3 : ‖∑ i ∈ range m, w ^ (a + i + 1)‖ ≤ m := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hp _).trans (by simp))
  have := norm_add_le ((a : ℂ) * w ^ (a + 1)) (∑ i ∈ range m, w ^ (a + i + 1))
  linarith

lemma blockD_far {L : ℕ} (hL : 0 < L) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖blockD L w‖ * (L * ‖1 - w‖) ≤ 10 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := telescoped_norm hw L L
  have h2 := telescoped_norm hw (2 * L) L
  have h3 : ‖1 / (L : ℂ) ^ 2‖ = 1 / (L : ℝ) ^ 2 := by simp
  have h4 : ‖1 - w‖ * ‖∑ i ∈ range L, (((L + i + 1 : ℕ) : ℂ) * w ^ (L + i + 1) -
      ((2 * L + i + 1 : ℕ) : ℂ) * w ^ (2 * L + i + 1))‖ ≤ 10 * L := by
    rw [← norm_mul, sum_sub_distrib, mul_sub]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast; ring
  rw [blockD, norm_mul, h3]
  calc _ = (1 / (L : ℝ)) * (‖1 - w‖ * ‖∑ i ∈ range L, (((L + i + 1 : ℕ) : ℂ) * w ^ (L + i + 1) -
      ((2 * L + i + 1 : ℕ) : ℂ) * w ^ (2 * L + i + 1))‖) := by field_simp
    _ ≤ (1 / (L : ℝ)) * (10 * L) := by gcongr
    _ = 10 := by field_simp

/-- The normalized undifferentiated block, for real arguments. -/
noncomputable def blockS (L : ℕ) (w : ℝ) : ℝ := w ^ L * ((∑ i ∈ range L, w ^ i) / L) ^ 2

lemma blockS_eq {L : ℕ} (hL : 0 < L) (w : ℝ) :
    (1 / (L : ℝ) ^ 2) * ∑ i ∈ range L, (w ^ (L + i) - w ^ (2 * L + i)) = (1 - w) * blockS L w := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : (1 - w) * ∑ i ∈ range L, w ^ i = 1 - w ^ L := by
    have := geom_sum_mul w L; linear_combination -this
  have h2 : ∑ i ∈ range L, (w ^ (L + i) - w ^ (2 * L + i)) =
      w ^ L * (1 - w ^ L) * ∑ i ∈ range L, w ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h2, ← h1, blockS]; field_simp

lemma blockS_bounds {L : ℕ} (hL : 0 < L) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    |blockS L w - 1| ≤ 18 * (L * (1 - w)) ∧ |blockS L w| * (L * (1 - w)) ≤ 10 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set x := (L : ℝ) * (1 - w) with hx
  have hx0 : 0 ≤ x := mul_nonneg hL'.le (by linarith)
  set v := (∑ i ∈ range L, w ^ i) / L with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one hL']
    exact (sum_le_sum fun i _ => pow_le_one₀ h0 h1).trans (by simp)
  have hb : ∀ i ≤ L, 1 - x ≤ w ^ i := by
    intro i hi
    have h2 := one_add_mul_le_pow (a := w - 1) (by linarith) i
    rw [show 1 + (w - 1) = w by ring] at h2
    have h3 : (i : ℝ) ≤ L := by exact_mod_cast hi
    refine le_trans ?_ h2
    rw [hx]; nlinarith
  have hv2 : 1 - x ≤ v := by
    rw [hv, le_div_iff₀ hL']
    calc (1 - x) * L = ∑ i ∈ range L, (1 - x) := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => hb i (mem_range.1 hi).le
  have hw2 := hb L le_rfl
  have hw0 : 0 ≤ w ^ L := by positivity
  have hw1 : w ^ L ≤ 1 := pow_le_one₀ h0 h1
  have hvx : v * x ≤ 1 := by
    have : v * x = 1 - w ^ L := by
      have := geom_sum_mul w L
      rw [hv, hx]; field_simp; linear_combination -this
    linarith
  have hS0 : 0 ≤ blockS L w := by unfold blockS; positivity
  have hv22 : v ^ 2 ≤ v := by nlinarith
  have hSv : blockS L w ≤ v := by unfold blockS; nlinarith [mul_le_of_le_one_left (sq_nonneg v) hw1]
  constructor
  · rw [abs_le]
    refine ⟨?_, by linarith⟩
    have h3 : 1 - 2 * x ≤ v ^ 2 := by nlinarith
    have h4 : 1 - 3 * x ≤ blockS L w := by
      unfold blockS
      rw [← hv]
      nlinarith [mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 (hv22.trans hv1))]
    linarith
  · rw [abs_of_nonneg hS0]
    nlinarith

end PereiraPloskerTrumping
