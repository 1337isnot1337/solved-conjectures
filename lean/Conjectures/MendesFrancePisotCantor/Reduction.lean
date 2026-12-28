import Conjectures.MendesFrancePisotCantor.Coeff
import Conjectures.MendesFrancePisotCantor.Transfer
import Conjectures.MendesFrancePisotCantor.Cubic

/-!
# From the observable `G_n` to the powers `ξ α^n`

This file formalizes the deterministic part of the reduction in Section 1 of `STATE.md`:
for a two-sided sequence of letters `d_i = ± 1/2` and the point
`ξ = (α - 1) ∑_{i ≥ 1} (d_i + 1/2) α^{-i}` of the two-digit Cantor set,
the distance from `ξ α^n` to `G_n` modulo one tends to zero, where
`G_n = w Z_n + ∑_{i ≥ 1} s_i d_{n+i}` with `w Z_n = ∑_{i ≥ 0} (w B^i e) d_{n-i}`.
Consequently, if `(G_n)_{n ≥ 1}` is uniformly distributed modulo one then so is
`(ξ α^n)_{n ≥ 1}`.
-/

namespace MendesFrancePisotCantor

open Filter Topology Finset

noncomputable section

/-- The future coefficients `s_i = (α - 1) α^{-i} - 1_{i = 1}` of (3) in `STATE.md`. -/
def futureCoeff (α : ℝ) (i : ℕ) : ℝ := (α - 1) / α ^ i - if i = 1 then 1 else 0

/-- The observable `G_n = w Z_n + ∑_{i ≥ 1} s_i d_{n+i}`, where
`w Z_n = ∑_{i ≥ 0} (w B^i e) d_{n-i}` for the bounded state `Z_n = ∑_{i ≥ 0} B^i e d_{n-i}`. -/
def Gobs (α t r : ℝ) (d : ℤ → ℝ) (n : ℤ) : ℝ :=
  (∑' i : ℕ, pastCoeff t r i * d (n - i)) +
    ∑' i : ℕ, futureCoeff α (i + 1) * d (n + ((i + 1 : ℕ) : ℤ))

/-- A two-sided sequence of letters `d_i ∈ {1/2, -1/2}`. -/
def IsLetters (d : ℤ → ℝ) : Prop := ∀ i, d i = 1 / 2 ∨ d i = -(1 / 2)

/-- The point `ξ = (α - 1) ∑_{i ≥ 1} ε_i α^{-i}` with digits `ε_i = d_i + 1/2`. -/
def xiOf (α : ℝ) (d : ℤ → ℝ) : ℝ := (α - 1) * ∑' i : ℕ, (d ((i : ℤ) + 1) + 1 / 2) / α ^ (i + 1)

/-- The algebraic data of a cubic Pisot base used by the reduction: `α > 1` is a root of
`X^3 - a X^2 + b X - p` whose other two roots have sum `t` and product `0 < r < 1`, and are
nonreal (`t^2 < 4 r`). -/
structure Base (α t r : ℝ) (a b p : ℤ) : Prop where
  one_lt : 1 < α
  sum_eq : α + t = a
  prod_eq : α * r = p
  pair_eq : r + α * t = b
  r_lt_one : r < 1
  disc : t ^ 2 < 4 * r

variable {α t r : ℝ} {a b p : ℤ} {d : ℤ → ℝ}

/-- The binary digit `d_i + 1/2 ∈ {0, 1}` as an integer. -/
def digit (d : ℤ → ℝ) (i : ℤ) : ℤ := if d i = 1 / 2 then 1 else 0

lemma digit_eq (hd : IsLetters d) (i : ℤ) : d i + 1 / 2 = digit d i := by
  unfold digit; rcases hd i with h | h <;> simp [h] <;> norm_num

lemma digit_mem (hd : IsLetters d) (i : ℤ) : d i + 1 / 2 = 0 ∨ d i + 1 / 2 = 1 := by
  rcases hd i with h | h <;> rw [h] <;> norm_num

lemma abs_letter (hd : IsLetters d) (i : ℤ) : |d i| ≤ 1 / 2 := by
  rcases hd i with h | h <;> rw [h] <;> norm_num [abs_neg]

lemma summable_div_pow (hα : 1 < α) {g : ℕ → ℝ} {C : ℝ} (hg : ∀ k, |g k| ≤ C) :
    Summable fun k => g k / α ^ (k + 1) := by
  have hα0 : 0 < α := by linarith
  have hq : 0 ≤ 1 / α := by positivity
  have hq1 : 1 / α < 1 := by rw [div_lt_one hα0]; exact hα
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq1).mul_left C) fun k => ?_
  have hp1 : 0 < α ^ (k + 1) := pow_pos (by linarith) _
  have hp0 : 0 < α ^ k := pow_pos (by linarith) _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp1]
  have e : C * (1 / α) ^ k = C / α ^ k := by rw [div_pow, one_pow, mul_one_div]
  rw [e, div_le_div_iff₀ hp1 hp0]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hg 0)
  calc |g k| * α ^ k ≤ C * α ^ k := by gcongr; exact hg k
    _ ≤ C * α ^ (k + 1) := by gcongr; exacts [hα.le, Nat.le_succ k]

lemma summable_past (h : Base α t r a b p) (hd : IsLetters d) (f : ℕ → ℤ) :
    Summable fun i => pastCoeff t r i * d (f i) :=
  Summable.of_norm_bounded (summable_abs_pastCoeff h.disc h.r_lt_one) fun i => by
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_letter hd (f i)
    nlinarith [abs_nonneg (pastCoeff t r i)]

lemma tsum_inv_pow (hα : 1 < α) : ∑' k : ℕ, 1 / α ^ (k + 1) = 1 / (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hq : 0 ≤ 1 / α := by positivity
  have hq1 : 1 / α < 1 := by rw [div_lt_one hα0]; exact hα
  have : (fun k : ℕ => 1 / α ^ (k + 1)) = fun k => (1 / α) * (1 / α) ^ k := by
    funext k; rw [div_pow, one_pow, pow_succ]; field_simp
  rw [this, tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
  have : α - 1 ≠ 0 := by linarith
  field_simp

/-- The future sum `F_n = ∑_{k ≥ 0} d_{n+k+1} α^{-(k+1)}`. -/
def futSum (α : ℝ) (d : ℤ → ℝ) (n : ℕ) : ℝ := ∑' k : ℕ, d ((n : ℤ) + k + 1) / α ^ (k + 1)

lemma xi_mul_pow (h : Base α t r a b p) (hd : IsLetters d) (n : ℕ) :
    xiOf α d * α ^ n = (∑ i ∈ range n, (α - 1) * α ^ (n - 1 - i) * (d ((i : ℤ) + 1) + 1 / 2)) +
      (α - 1) * futSum α d n + 1 / 2 := by
  have hα := h.one_lt
  have hα0 : α ≠ 0 := by linarith
  set f : ℕ → ℝ := fun i => (d ((i : ℤ) + 1) + 1 / 2) / α ^ (i + 1) with hf
  have hsf : Summable f := summable_div_pow hα (C := 1) fun k => by
    rcases digit_mem hd ((k : ℤ) + 1) with h0 | h0 <;> rw [h0] <;> norm_num
  have hsplit := hsf.sum_add_tsum_nat_add n
  unfold xiOf
  rw [← hsplit]
  have h1 : ∀ i ∈ range n, (α - 1) * f i * α ^ n =
      (α - 1) * α ^ (n - 1 - i) * (d ((i : ℤ) + 1) + 1 / 2) := by
    intro i hi
    have hi' := mem_range.mp hi
    have : α ^ n = α ^ (n - 1 - i) * α ^ (i + 1) := by rw [← pow_add]; congr 1; omega
    simp only [hf]; rw [this]; field_simp
  have h2 : ∀ k : ℕ, f (k + n) * α ^ n =
      d ((n : ℤ) + k + 1) / α ^ (k + 1) + 1 / 2 * (1 / α ^ (k + 1)) := by
    intro k
    simp only [hf]
    have : α ^ (k + n + 1) = α ^ (k + 1) * α ^ n := by rw [← pow_add]; congr 1; omega
    rw [this]
    have hk : ((k + n : ℕ) : ℤ) + 1 = (n : ℤ) + k + 1 := by push_cast; ring
    rw [hk]; field_simp
  have hs1 : Summable fun k : ℕ => d ((n : ℤ) + k + 1) / α ^ (k + 1) :=
    summable_div_pow hα (C := 1) fun k => (abs_letter hd _).trans (by norm_num)
  have hs2 : Summable fun k : ℕ => 1 / 2 * (1 / α ^ (k + 1)) :=
    (summable_div_pow hα (C := 1) (g := fun _ => 1) fun k => by norm_num).mul_left _
  have htail : (∑' k, f (k + n)) * α ^ n = futSum α d n + 1 / 2 * (1 / (α - 1)) := by
    rw [← tsum_mul_right]
    simp_rw [h2]
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_inv_pow hα]; rfl
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl h1, mul_assoc,
    htail]
  have : α - 1 ≠ 0 := by linarith
  have e : (α - 1) * (1 / 2 * (1 / (α - 1))) = 1 / 2 := by field_simp
  rw [mul_add, e]; ring

lemma G_eq (h : Base α t r a b p) (hd : IsLetters d) (n : ℕ) :
    Gobs α t r d n = (∑ j ∈ range n, pastCoeff t r j * d ((n : ℤ) - j)) +
      (∑' k : ℕ, pastCoeff t r (k + n) * d (-(k : ℤ))) + (α - 1) * futSum α d n -
        d ((n : ℤ) + 1) := by
  have hα := h.one_lt
  unfold Gobs
  have hsp := summable_past h hd (fun i => (n : ℤ) - i)
  rw [← hsp.sum_add_tsum_nat_add n]
  have e1 : ∀ k : ℕ, pastCoeff t r (k + n) * d ((n : ℤ) - ((k + n : ℕ) : ℤ)) =
      pastCoeff t r (k + n) * d (-(k : ℤ)) := by
    intro k; congr 2; push_cast; ring
  simp_rw [e1]
  have e2 : ∀ i : ℕ, futureCoeff α (i + 1) * d ((n : ℤ) + ((i + 1 : ℕ) : ℤ)) =
      (α - 1) * (d ((n : ℤ) + i + 1) / α ^ (i + 1)) -
        if i = 0 then d ((n : ℤ) + 1) else 0 := by
    intro i
    have hi : (n : ℤ) + ((i + 1 : ℕ) : ℤ) = (n : ℤ) + i + 1 := by push_cast; ring
    rw [hi]
    unfold futureCoeff
    by_cases h0 : i = 0
    · subst h0; simp; ring
    · simp [h0]; ring
  simp_rw [e2]
  have hs1 : Summable fun k : ℕ => (α - 1) * (d ((n : ℤ) + k + 1) / α ^ (k + 1)) :=
    (summable_div_pow hα (C := 1) fun k => (abs_letter hd _).trans (by norm_num)).mul_left _
  have hs2 : Summable fun i : ℕ => if i = 0 then d ((n : ℤ) + 1) else 0 :=
    summable_of_ne_finset_zero (s := {0}) (by intro i hi; simp at hi; simp [hi])
  rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_ite_eq]
  unfold futSum; ring

lemma past_part (h : Base α t r a b p) (hd : IsLetters d) (n : ℕ) :
    ∃ M : ℤ, (∑ i ∈ range n, (α - 1) * α ^ (n - 1 - i) * (d ((i : ℤ) + 1) + 1 / 2)) =
      M + (∑ j ∈ range n, pastCoeff t r j * d ((n : ℤ) - j)) + 1 - vseq t r n / 2 := by
  refine ⟨∑ i ∈ range n, (Sseq a b p (n - 1 - i + 1) - Sseq a b p (n - 1 - i)) *
    digit d ((i : ℤ) + 1), ?_⟩
  have hc := coeff_int (j := 0) h.sum_eq h.prod_eq h.pair_eq
  have e1 : ∀ i ∈ range n, (α - 1) * α ^ (n - 1 - i) * (d ((i : ℤ) + 1) + 1 / 2) =
      pastCoeff t r (n - 1 - i) * (d ((i : ℤ) + 1) + 1 / 2) +
        (((Sseq a b p (n - 1 - i + 1) - Sseq a b p (n - 1 - i)) * digit d ((i : ℤ) + 1) : ℤ) :
          ℝ) := by
    intro i _
    rw [coeff_int h.sum_eq h.prod_eq h.pair_eq, Int.cast_mul, ← digit_eq hd]; ring
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
  have e2 : ∑ i ∈ range n, pastCoeff t r (n - 1 - i) * (d ((i : ℤ) + 1) + 1 / 2) =
      ∑ j ∈ range n, pastCoeff t r j * (d ((n : ℤ) - j) + 1 / 2) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have h1 : n - 1 - (n - 1 - j) = j := by omega
    have h2 : (((n - 1 - j : ℕ) : ℤ) + 1) = (n : ℤ) - j := by omega
    rw [h1, h2]
  rw [e2]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pastCoeff]
  push_cast
  ring

/-- The main estimate: `ξ α^n - G_n` is within `|v_n|/2 + (1/2) ∑_{k ≥ n} |w B^k e|` of an
integer. -/
theorem dist_int_le (h : Base α t r a b p) (hd : IsLetters d) (n : ℕ) :
    ∃ m : ℤ, |xiOf α d * α ^ n - Gobs α t r d n - m| ≤
      |vseq t r n| / 2 + (∑' k : ℕ, |pastCoeff t r (k + n)|) / 2 := by
  obtain ⟨M, hM⟩ := past_part h hd n
  refine ⟨M + 1 + digit d ((n : ℤ) + 1), ?_⟩
  rw [xi_mul_pow h hd, G_eq h hd, hM]
  have hdig := digit_eq hd ((n : ℤ) + 1)
  push_cast
  rw [← hdig]
  have hsa : Summable fun k : ℕ => |pastCoeff t r (k + n)| :=
    (summable_nat_add_iff n).mpr (summable_abs_pastCoeff h.disc h.r_lt_one)
  have hsp : Summable fun k : ℕ => pastCoeff t r (k + n) * d (-(k : ℤ)) :=
    Summable.of_norm_bounded hsa fun k => by
      rw [Real.norm_eq_abs, abs_mul]
      have := abs_letter hd (-(k : ℤ))
      nlinarith [abs_nonneg (pastCoeff t r (k + n))]
  have hbound : |∑' k : ℕ, pastCoeff t r (k + n) * d (-(k : ℤ))| ≤
      (∑' k : ℕ, |pastCoeff t r (k + n)|) / 2 := by
    have h1 := norm_tsum_le_tsum_norm (f := fun k : ℕ => pastCoeff t r (k + n) * d (-(k : ℤ)))
      (by simpa [Real.norm_eq_abs] using hsp.abs)
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [← tsum_div_const]
    refine hsp.abs.tsum_le_tsum (fun k => ?_) (hsa.div_const 2)
    rw [abs_mul]
    have := abs_letter hd (-(k : ℤ))
    nlinarith [abs_nonneg (pastCoeff t r (k + n))]
  set T := ∑' k : ℕ, pastCoeff t r (k + n) * d (-(k : ℤ))
  have key : (M : ℝ) + (∑ j ∈ range n, pastCoeff t r j * d ((n : ℤ) - j)) + 1 - vseq t r n / 2 +
      (α - 1) * futSum α d n + 1 / 2 -
      ((∑ j ∈ range n, pastCoeff t r j * d ((n : ℤ) - j)) + T + (α - 1) * futSum α d n -
        d ((n : ℤ) + 1)) - ((M : ℝ) + 1 + (d ((n : ℤ) + 1) + 1 / 2)) =
      -(vseq t r n / 2) - T := by ring
  rw [key]
  calc |-(vseq t r n / 2) - T| ≤ |-(vseq t r n / 2)| + |T| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_neg, abs_div, abs_two]; linarith

/-- `(x a^n)_{n ≥ 1}` is uniformly distributed modulo one: every `[l, u) ⊆ [0, 1]` with `l < u`
receives the limiting proportion `u - l` of the fractional parts of `x a^1, …, x a^n`.
(Same definition as `Prove2MePisotCantor.UniformPowers`.) -/
def UniformPowers (a x : ℝ) : Prop :=
  ∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i =>
      Int.fract (x * a ^ (i + 1)) ∈ Set.Ico l u).card : ℝ) / n) atTop (nhds (u - l))

lemma uniformPowers_iff (a x : ℝ) : UniformPowers a x ↔ UD fun i => x * a ^ (i + 1) := Iff.rfl

lemma twoDigit_xiOf (hd : IsLetters d) : TwoDigit α (xiOf α d) :=
  ⟨fun i => d ((i : ℤ) + 1) + 1 / 2, fun _ => digit_mem hd _, rfl⟩

/-- **The deterministic reduction** (sufficiency direction of Section 1 of `STATE.md`, for a
single two-sided letter sequence): if `(G_n)_{n ≥ 1}` is uniformly distributed modulo one, then
the point `ξ` of the two-digit Cantor set built from the letters `d_1, d_2, …` has
`(ξ α^n)_{n ≥ 1}` uniformly distributed modulo one. -/
theorem uniformPowers_of_ud_G (h : Base α t r a b p) (hd : IsLetters d)
    (hG : UD fun i : ℕ => Gobs α t r d ((i : ℤ) + 1)) :
    TwoDigit α (xiOf α d) ∧ UniformPowers α (xiOf α d) := by
  refine ⟨twoDigit_xiOf hd, ?_⟩
  rw [uniformPowers_iff]
  choose m hm using fun i : ℕ => dist_int_le h hd (i + 1)
  refine UD.of_tendsto (m := m) hG ?_
  have herr : Tendsto (fun n : ℕ => |vseq t r n| / 2 + (∑' k : ℕ, |pastCoeff t r (k + n)|) / 2)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_vseq h.disc h.r_lt_one).abs).div_const 2
    have h2 := (tendsto_sum_nat_add fun k => |pastCoeff t r k|).div_const 2
    simpa using h1.add h2
  refine squeeze_zero_norm (fun i => ?_) (herr.comp (tendsto_add_atTop_nat 1))
  rw [Real.norm_eq_abs]
  have := hm i
  push_cast at this
  exact this

end

end MendesFrancePisotCantor
