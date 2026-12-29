import Mathlib.Analysis.Real.OfDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Folding without continued fractions

The written proof obtains badly approximable numbers by folding continued fractions. Here the
same rational numbers are treated through a divisibility invariant. If `P / Q` satisfies the
invariant `Fold K P Q`, then so does `P / Q ± 1 / (t Q²)` for `2 ≤ t`, `16 t ≤ K`, with the same `K`.
-/

namespace BugeaudDigitFrequencies

open Filter Topology

/-- `x` is badly approximable with constant `c`: `q |q x - a| ≥ c` for all integers `a` and `q ≥ 1`. -/
def Bad (c x : ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, c ≤ (q : ℝ) * |(q : ℝ) * x - a|

/-- The invariant carried through the folds. It says a little more than
`|q| |v| ≥ Q / K` for every residue `v` of `q P` modulo `Q`. -/
def Fold (K P Q : ℤ) : Prop :=
  ∀ q v : ℤ, q ≠ 0 → 2 * |q| ≤ Q → 2 * |v| ≤ Q → Q ∣ v - q * P →
    Q ^ 2 + K * (q ^ 2 + v ^ 2) ≤ K * |q| * |v| * Q

theorem fold_far {K N m M : ℤ} (hK : 32 ≤ K) (hN : 32 ≤ N) (hm : 1 ≤ m) (hmM : m ≤ M)
    (hM : 2 * M ≤ N) (h : N ≤ 4 * (m * M)) :
    N ^ 2 + K * (m ^ 2 + M ^ 2) ≤ K * m * M * N := by
  have hM1 : 1 ≤ M := hm.trans hmM
  have hX : 0 ≤ m * M := by positivity
  have h1 : 2 * M ^ 2 ≤ m * M * N := by nlinarith [mul_nonneg (sub_nonneg.2 hm) (by positivity : 0 ≤ M * N), mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ M)]
  have h2 : 32 * m ^ 2 ≤ m * M * N := by
    have := mul_le_mul_of_nonneg_left hmM (by positivity : 0 ≤ m)
    have := mul_le_mul_of_nonneg_left hN hX
    nlinarith
  have h3 : N ^ 2 ≤ 4 * (m * M * N) := by nlinarith
  have h4 : 0 ≤ m * M * N := by positivity
  have h5 : 32 * (m * M * N - (m ^ 2 + M ^ 2)) ≤ K * (m * M * N - (m ^ 2 + M ^ 2)) :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  nlinarith

theorem fold_near {K Q t m M v σ : ℤ} (hK : 32 ≤ K) (hQ : 4 ≤ Q) (ht : 2 ≤ t)
    (hm : 1 ≤ m) (hv : 0 ≤ v) (hvQ : 2 * v ≤ Q) (hσ : σ = 1 ∨ σ = -1)
    (hM : M = t * Q * v + σ * m)
    (h : Q ^ 2 + K * (m ^ 2 + v ^ 2) ≤ K * m * v * Q) :
    (t * Q ^ 2) ^ 2 + K * (m ^ 2 + M ^ 2) ≤ K * m * M * (t * Q ^ 2) := by
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t * Q) ^ 2)
  have hK0 : 0 ≤ K := by linarith
  have hQ2 : 16 ≤ Q ^ 2 := by nlinarith
  have ht2 : 2 ≤ t * (t - 1) := by nlinarith
  have hm2 : 0 ≤ m ^ 2 := by positivity
  suffices H : 0 ≤ K * ((t * Q) ^ 2 * (m ^ 2 + v ^ 2) + σ * (t * Q ^ 2 * m ^ 2) - m ^ 2 - M ^ 2) by
    subst hM
    nlinarith
  refine mul_nonneg hK0 ?_
  subst hM
  have e1 : 32 ≤ t * (t - 1) * Q ^ 2 := by nlinarith
  have e2 := mul_le_mul_of_nonneg_right e1 hm2
  have e3 : 0 ≤ t * Q * v * m := by positivity
  have e4 : 2 * (t * Q * v * m) ≤ t * Q ^ 2 * m ^ 2 := by
    have a1 : 2 * v * m ≤ Q * m ^ 2 := by
      have b1 := mul_le_mul_of_nonneg_right hvQ (by positivity : 0 ≤ m)
      have b2 : Q * m * 1 ≤ Q * m * m := mul_le_mul_of_nonneg_left hm (by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ t * Q)
    nlinarith
  rcases hσ with rfl | rfl <;> nlinarith

theorem Fold.step {K P Q t s : ℤ} (hK : 32 ≤ K) (hKt : 16 * t ≤ K) (hQ : 4 ≤ Q) (ht : 2 ≤ t)
    (hs : s = 1 ∨ s = -1) (h : Fold K P Q) : Fold K (t * P * Q + s) (t * Q ^ 2) := by
  intro q w hq hqN hwN hdvd
  obtain ⟨a, ha⟩ := hdvd
  set v : ℤ := q * P + a * Q with hv
  have hw : w = t * Q * v + s * q := by rw [hv]; linear_combination ha
  have hN : 32 ≤ t * Q ^ 2 := by nlinarith [mul_le_mul ht (by nlinarith : (16 : ℤ) ≤ Q ^ 2) (by norm_num) (by linarith)]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hq1 : 1 ≤ |q| := Int.one_le_abs hq
  by_cases hv0 : v = 0
  · have hQq : Q ∣ q := by
      -- `v = 0` gives `Q ∣ q P`; the invariant for the residue of `q` excludes `Q ∤ q`
      by_contra hnd
      let r := q.bmod Q.toNat
      have hQn : ((Q.toNat : ℕ) : ℤ) = Q := Int.toNat_of_nonneg (by linarith)
      have hr : Q ∣ q - r := by
        have := Int.dvd_self_sub_bmod (x := q) (m := Q.toNat)
        rwa [hQn] at this
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, sub_zero] at hr; exact hnd hr
      have hrle : 2 * |r| ≤ Q := by
        have h1 := Int.bmod_le (x := q) (m := Q.toNat) (by omega)
        have h2 := Int.le_bmod (x := q) (m := Q.toNat) (by omega)
        rw [hQn] at h1 h2
        have : |r| ≤ Q / 2 := abs_le.2 ⟨by change -(Q/2) ≤ q.bmod _; exact h2, by
          change q.bmod _ ≤ _; omega⟩
        omega
      have := h r 0 hr0 hrle (by simp; linarith) (by
        have e : (0 : ℤ) - r * P = (q - r) * P + a * Q := by linear_combination -hv0 + hv
        rw [e]; exact dvd_add (hr.mul_right _) (dvd_mul_left _ _))
      simp only [abs_zero, mul_zero, zero_mul] at this
      have : 0 < Q ^ 2 := by positivity
      have : 0 ≤ K * (r ^ 2 + 0 ^ 2) := by positivity
      linarith
    have hqQ : Q ≤ |q| := Int.le_of_dvd (by linarith) ((dvd_abs _ _).2 hQq)
    have hwq : |w| = |q| := by rw [hw, hv0, mul_zero, zero_add, abs_mul, hsa, one_mul]
    have hw2 : w ^ 2 = q ^ 2 := by rw [← sq_abs, hwq, sq_abs]
    rw [hwq, hw2, ← sq_abs q]
    have h1 : Q ^ 2 ≤ |q| ^ 2 := pow_le_pow_left₀ (by linarith) hqQ 2
    have h2 : t * Q ^ 2 ≤ 8 * |q| ^ 2 * t := by nlinarith
    have h3 : 16 * t * |q| ^ 2 ≤ K * |q| ^ 2 := mul_le_mul_of_nonneg_right hKt (by positivity)
    have h4 : 2 * (t * Q ^ 2) ≤ K * |q| ^ 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ t * Q ^ 2)
    have h6 : 32 * (K * |q| ^ 2) ≤ t * Q ^ 2 * (K * |q| ^ 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith
  have hv1 : 1 ≤ |v| := Int.one_le_abs hv0
  have hQv : Q ∣ v - q * P := ⟨a, by rw [hv]; ring⟩
  have hTv : |t * Q * v| = t * Q * |v| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum : t * Q * |v| ≤ |q| + |w| := by
    rw [← hTv, show t * Q * v = w - s * q by rw [hw]; ring]
    calc |w - s * q| ≤ |w| + |s * q| := abs_sub _ _
      _ = |q| + |w| := by rw [abs_mul, hsa]; ring
  have hTQ : 0 ≤ t * Q := by positivity
  -- the common argument, for the smaller number `m` and the larger number `M`
  have key : ∀ m M : ℤ, 1 ≤ m → m ≤ M → 2 * M ≤ t * Q ^ 2 → t * Q * |v| ≤ m + M →
      (2 * m ≤ Q → 2 * |v| ≤ Q → Q ^ 2 + K * (m ^ 2 + |v| ^ 2) ≤ K * m * |v| * Q) →
      (M = t * Q * |v| + 1 * m ∨ M = t * Q * |v| + (-1) * m) →
      (t * Q ^ 2) ^ 2 + K * (m ^ 2 + M ^ 2) ≤ K * m * M * (t * Q ^ 2) := by
    intro m M hm hmM hM hs' hfold hcase
    by_cases c1 : 2 * m ≤ Q
    · by_cases c2 : 2 * |v| ≤ Q
      · rcases hcase with hc | hc
        · exact fold_near hK hQ ht hm (abs_nonneg v) c2 (Or.inl rfl) hc (hfold c1 c2)
        · exact fold_near hK hQ ht hm (abs_nonneg v) c2 (Or.inr rfl) hc (hfold c1 c2)
      · refine fold_far hK hN hm hmM hM ?_
        have : t * Q * Q ≤ t * Q * (2 * |v|) := mul_le_mul_of_nonneg_left (by linarith) hTQ
        nlinarith
    · refine fold_far hK hN hm hmM hM ?_
      have a1 : t * Q ≤ 2 * M := by nlinarith
      have a2 : Q * (t * Q) ≤ (2 * m) * (2 * M) :=
        mul_le_mul (by linarith) a1 hTQ (by linarith)
      nlinarith
  have hcases : (|w| = t * Q * |v| + 1 * |q| ∨ |w| = t * Q * |v| + (-1) * |q|) ∨
      |q| = t * Q * |v| + 1 * |w| ∨ |q| = t * Q * |v| + (-1) * |w| := by
    have hsq : |s * q| = |q| := by rw [abs_mul, hsa, one_mul]
    rw [← hTv, ← hsq]
    generalize s * q = y at *
    generalize t * Q * v = z at *
    subst hw
    rcases abs_cases z with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases (z + y) with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rw [e1, e2, e3] <;> omega
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : |q| = t * Q * |v| := by
      rw [h0] at hcases; simp at hcases; rcases hcases with h | h <;> [skip; exact h]
      rcases h with h | h <;> nlinarith [mul_pos (by positivity : 0 < t * Q) (by linarith : 0 < |v|)]
    have hQq : Q ∣ q := (dvd_abs Q q).1 ⟨t * |v|, by rw [h1]; ring⟩
    have hQv' : Q ∣ v := by
      have := dvd_add hQv (hQq.mul_right P)
      simpa using this
    have : Q ≤ |v| := Int.le_of_dvd (by linarith) ((dvd_abs _ _).2 hQv')
    nlinarith [mul_le_mul_of_nonneg_left this hTQ]
  have hw1 : 1 ≤ |w| := Int.one_le_abs hw0
  rw [← sq_abs q, ← sq_abs w]
  have foldq : 2 * |q| ≤ Q → 2 * |v| ≤ Q →
      Q ^ 2 + K * (|q| ^ 2 + |v| ^ 2) ≤ K * |q| * |v| * Q := by
    intro c1 c2; rw [sq_abs, sq_abs]; exact h q v hq c1 c2 hQv
  have foldw : 2 * |w| ≤ Q → 2 * |v| ≤ Q →
      Q ^ 2 + K * (|w| ^ 2 + |v| ^ 2) ≤ K * |w| * |v| * Q := by
    intro c1 c2
    have hsv : |s * v| = |v| := by rw [abs_mul, hsa, one_mul]
    have := h w (s * v) hw0 c1 (by rwa [hsv]) ⟨s * a - t * v * P, by
      rw [hw, hv]; ring⟩
    rw [hsv, ← sq_abs (s * v), hsv, ← sq_abs w] at this
    exact this
  rcases le_total |q| |w| with hle | hle
  · refine key _ _ hq1 hle hwN hsum foldq ?_
    rcases hcases with h | h
    · exact h
    · rcases h with h | h <;> [left; right] <;> nlinarith
  · have := key _ _ hw1 hle hqN (by linarith) foldw ?_
    · nlinarith
    · rcases hcases with h | h
      · rcases h with h | h <;> [left; right] <;> nlinarith
      · exact h

theorem fold_base {Q s : ℤ} (hQ : 4 ≤ Q) (hs : s = 1 ∨ s = -1) : Fold (16 * Q) s Q := by
  intro q v hq hqQ hvQ hd
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hvq : |v| = |q| := by
    have hsq : |s * q| = |q| := by rw [abs_mul, hsa, one_mul]
    rw [← hsq] at hqQ ⊢
    rw [mul_comm q s] at hd
    generalize s * q = y at *
    obtain ⟨k, hk⟩ := hd
    have hk1 : |Q * k| ≤ Q := by rw [← hk]; have := abs_sub v y; linarith
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Q)] at hk1
    have hk2 : |k| ≤ 1 := by nlinarith
    have : k = -1 ∨ k = 0 ∨ k = 1 := by have := abs_le.1 hk2; omega
    rcases this with rfl | rfl | rfl <;>
    rcases abs_cases v with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rw [e1] at hvQ ⊢ <;> rw [e2] at hqQ ⊢ <;> omega
  have hq1 : 1 ≤ |q| := Int.one_le_abs hq
  rw [← sq_abs q, ← sq_abs v, hvq]
  have h1 : 1 ≤ |q| ^ 2 := by nlinarith
  have h2 : 4 * (Q * |q| ^ 2) ≤ Q * (Q * |q| ^ 2) := mul_le_mul_of_nonneg_right hQ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Q ^ 2)]

theorem Fold.rat {K P Q : ℤ} (hK : 2 ≤ K) (hQ : 0 < Q) (h : Fold K P Q) (q : ℕ) (hq : 1 ≤ q)
    (hqQ : 2 * (q : ℤ) ≤ Q) (a : ℤ) :
    1 / (K : ℝ) ≤ (q : ℝ) * |(q : ℝ) * ((P : ℝ) / Q) - a| := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hKR : (0 : ℝ) < K := by exact_mod_cast (by linarith : (0 : ℤ) < K)
  have hint : Q ≤ K * (q * |q * P - a * Q|) := by
    have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
    by_cases c : 2 * |(q : ℤ) * P - a * Q| ≤ Q
    · have := h q (q * P - a * Q) (by omega) (by simpa using hqQ) c ⟨-a, by ring⟩
      rw [Nat.abs_cast] at this
      have h0 : 0 ≤ K * ((q : ℤ) ^ 2 + (q * P - a * Q) ^ 2) := by positivity
      have : Q * Q ≤ (K * (q * |q * P - a * Q|)) * Q := by nlinarith
      exact le_of_mul_le_mul_right this hQ
    · push Not at c
      have h0 := abs_nonneg ((q : ℤ) * P - a * Q)
      have h1 : |(q : ℤ) * P - a * Q| ≤ q * |(q : ℤ) * P - a * Q| := by nlinarith
      nlinarith
  have e : |(q : ℝ) * ((P : ℝ) / Q) - a| = |((q * P - a * Q : ℤ) : ℝ)| / Q := by
    rw [← abs_of_pos hQR, ← abs_div, abs_of_pos hQR]; congr 1; push_cast; field_simp
  rw [e, div_le_iff₀ hKR]
  have : (Q : ℝ) ≤ K * (q * |((q * P - a * Q : ℤ) : ℝ)|) := by exact_mod_cast hint
  calc (1 : ℝ) = Q / Q := (div_self hQR.ne').symm
    _ ≤ (K * (q * |((q * P - a * Q : ℤ) : ℝ)|)) / Q := by gcongr
    _ = _ := by ring

/-- Limits of folded fractions with unbounded denominators are badly approximable. -/
theorem bad_of_fold {K : ℤ} (hK : 2 ≤ K) {P Q : ℕ → ℤ} {x : ℝ}
    (hQ : Tendsto Q atTop atTop) (h : ∀ j, Fold K (P j) (Q j))
    (hx : Tendsto (fun j => (P j : ℝ) / Q j) atTop (𝓝 x)) : Bad (1 / (K : ℝ)) x := by
  intro q hq a
  have ht : Tendsto (fun j => (q : ℝ) * |(q : ℝ) * ((P j : ℝ) / Q j) - a|) atTop
      (𝓝 ((q : ℝ) * |(q : ℝ) * x - a|)) :=
    (((hx.const_mul _).sub_const _).abs).const_mul _
  refine ge_of_tendsto ht ?_
  filter_upwards [hQ.eventually_ge_atTop (2 * (q : ℤ)), hQ.eventually_gt_atTop 0] with j h1 h2
  exact (h j).rat hK h2 q hq h1 a

end BugeaudDigitFrequencies
