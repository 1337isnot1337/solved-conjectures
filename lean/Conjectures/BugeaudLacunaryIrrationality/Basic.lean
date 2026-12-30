import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Lacunary binary sums: definitions and the elementary lower bounds

This file fixes the objects of Bugeaud's Problem 10.40 and proves the elementary facts
used throughout the written proof:

* `GoodApprox x t`: there are infinitely many reduced fractions `p / q`, `q > 0`, with
  `|x - p / q| < q ^ (-t)`;
* `irrationalityExponent x`: the supremum in `EReal` of the real `t` with `GoodApprox x t`;
* `IsLacunary n`: `n` is strictly increasing, `0 < n 0`, and `c * n j ≤ n (j + 1)` for some
  real `c > 1` and all large `j` (equivalent to `liminf n (j + 1) / n j > 1`, see
  `isLacunary_iff_liminf`);
* `binarySum n = ∑' j, 2⁻¹ ^ n j`.

Main results: `binarySum_irrational`, `two_le_irrationalityExponent` (Dirichlet),
`limsup_ratio_le_irrationalityExponent` (truncation).
-/

namespace BugeaudLacunaryIrrationality

open Filter Finset

/-- Infinitely many reduced fractions `p / q` (with `q > 0`) satisfy `|x - p/q| < q ^ (-t)`. -/
def GoodApprox (x t : ℝ) : Prop :=
  {p : ℤ × ℕ | 0 < p.2 ∧ Nat.Coprime p.1.natAbs p.2 ∧
      |x - (p.1 : ℝ) / p.2| < (p.2 : ℝ) ^ (-t)}.Infinite

/-- The irrationality exponent: the supremum of all real `t` with `GoodApprox x t`
(an element of `EReal`, so that the value `⊤` is allowed). -/
noncomputable def irrationalityExponent (x : ℝ) : EReal :=
  ⨆ (t : ℝ) (_ : GoodApprox x t), (t : EReal)

/-- Lacunary positions: strictly increasing positive integers with
`c * n j ≤ n (j + 1)` eventually, for some real `c > 1`. -/
def IsLacunary (n : ℕ → ℕ) : Prop :=
  StrictMono n ∧ 0 < n 0 ∧ ∃ c : ℝ, 1 < c ∧ ∃ J : ℕ, ∀ j, J ≤ j → c * n j ≤ n (j + 1)

/-- The lacunary binary sum `∑ 2^(-n_j)`. -/
noncomputable def binarySum (n : ℕ → ℕ) : ℝ := ∑' j, (2 : ℝ)⁻¹ ^ n j

/-! ### Elementary properties of `GoodApprox` and the exponent -/

theorem goodApprox_anti {x t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (hg : GoodApprox x t₂) :
    GoodApprox x t₁ := by
  refine Set.Infinite.mono ?_ hg
  rintro ⟨p, q⟩ ⟨hq, hc, hlt⟩
  refine ⟨hq, hc, lt_of_lt_of_le hlt ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)

theorem le_irrationalityExponent {x t : ℝ} (h : GoodApprox x t) :
    (t : EReal) ≤ irrationalityExponent x :=
  le_iSup₂ (f := fun (t : ℝ) (_ : GoodApprox x t) => (t : EReal)) t h

/-- Threshold form: `a < μ(x)` iff `GoodApprox x t` for some `t > a`. -/
theorem lt_irrationalityExponent_iff {x a : ℝ} :
    (a : EReal) < irrationalityExponent x ↔ ∃ t : ℝ, a < t ∧ GoodApprox x t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := lt_iSup_iff.1 h
    obtain ⟨hg, ht'⟩ := lt_iSup_iff.1 ht
    exact ⟨t, by exact_mod_cast ht', hg⟩
  · rintro ⟨t, hat, hg⟩
    exact lt_of_lt_of_le (by exact_mod_cast hat) (le_irrationalityExponent hg)

theorem le_irrationalityExponent_of_forall {x y : ℝ}
    (h : ∀ t : ℝ, t < y → GoodApprox x t) : (y : EReal) ≤ irrationalityExponent x := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have := le_irrationalityExponent (h r (by exact_mod_cast hr2))
  exact absurd hr1 (not_lt.2 this)

/-- If arbitrarily good approximations from a set exist and `x` is irrational, the set is
infinite. -/
theorem infinite_of_arbitrarily_close {x : ℝ} (hx : Irrational x) (P : ℤ × ℕ → Prop)
    (h : ∀ ε > (0 : ℝ), ∃ p : ℤ × ℕ, P p ∧ 0 < p.2 ∧ |x - (p.1 : ℝ) / p.2| < ε) :
    {p : ℤ × ℕ | P p}.Infinite := by
  intro hfin
  have hpos : ∀ p : ℤ × ℕ, 0 < |x - (p.1 : ℝ) / p.2| := by
    intro p
    have : x ≠ (p.1 : ℝ) / p.2 := by
      intro he
      apply hx
      exact ⟨(p.1 : ℚ) / p.2, by push_cast; exact he.symm⟩
    exact abs_pos.2 (sub_ne_zero.2 this)
  set T := hfin.toFinset
  by_cases hT : T.Nonempty
  · set δ := T.inf' hT (fun p => |x - (p.1 : ℝ) / p.2|)
    have hδ : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro p _; exact hpos p
    obtain ⟨p, hp, -, hlt⟩ := h δ hδ
    have hmem : p ∈ T := by simp [T, hp]
    have := Finset.inf'_le (fun p : ℤ × ℕ => |x - (p.1 : ℝ) / p.2|) hmem
    linarith
  · obtain ⟨p, hp, -, -⟩ := h 1 one_pos
    exact hT ⟨p, by simp [T, hp]⟩

/-! ### Dyadic arithmetic and tails -/

theorem two_pow_mul_inv_pow {N k : ℕ} (h : k ≤ N) :
    (2 : ℝ) ^ N * (2⁻¹) ^ k = ((2 ^ (N - k) : ℕ) : ℝ) := by
  have : N = (N - k) + k := by omega
  rw [this, pow_add]
  simp

theorem strictMono_add_le {n : ℕ → ℕ} (hn : StrictMono n) (K j : ℕ) :
    n K + j ≤ n (j + K) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : n (j + K) < n (j + 1 + K) := hn (by omega)
    omega

theorem summable_binary {n : ℕ → ℕ} (hn : StrictMono n) :
    Summable fun j => (2 : ℝ)⁻¹ ^ n j := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn.id_le j)

theorem tail_le {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    ∑' j, (2 : ℝ)⁻¹ ^ n (j + K) ≤ 2 * (2⁻¹) ^ n K := by
  have hs : Summable fun j : ℕ => (2 : ℝ)⁻¹ ^ (n K) * (2⁻¹) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _
  calc ∑' j, (2 : ℝ)⁻¹ ^ n (j + K) ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (n K) * (2⁻¹) ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_) ?_ hs
        · rw [← pow_add]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (strictMono_add_le hn K j)
        · exact (summable_nat_add_iff K).2 (summable_binary hn)
    _ = 2 * (2⁻¹) ^ n K := by rw [tsum_mul_left, tsum_geometric_inv_two]; ring

theorem tail_pos {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    0 < ∑' j, (2 : ℝ)⁻¹ ^ n (j + K) := by
  have hs := (summable_nat_add_iff K).2 (summable_binary hn)
  exact hs.tsum_pos (fun j => by positivity) 0 (by positivity)

theorem binarySum_split {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    binarySum n = ∑ j ∈ range K, (2 : ℝ)⁻¹ ^ n j + ∑' j, (2 : ℝ)⁻¹ ^ n (j + K) :=
  ((summable_binary hn).sum_add_tsum_nat_add K).symm

/-- The prefix sum times `2 ^ n (K - 1)` (or any larger power) is an integer. -/
theorem prefix_int (n : ℕ → ℕ) (K N : ℕ) (hN : ∀ j < K, n j ≤ N) :
    ∃ z : ℤ, (2 : ℝ) ^ N * ∑ j ∈ range K, (2 : ℝ)⁻¹ ^ n j = z := by
  refine ⟨∑ j ∈ range K, ((2 ^ (N - n j) : ℕ) : ℤ), ?_⟩
  rw [Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [two_pow_mul_inv_pow (hN j (Finset.mem_range.1 hj))]; push_cast; rfl

/-! ### Irrationality -/

/-- Lacunary gaps are unbounded. -/
theorem exists_big_gap {n : ℕ → ℕ} (hn : IsLacunary n) (G : ℕ) :
    ∃ j, G + n j < n (j + 1) := by
  obtain ⟨hmono, -, c, hc, J, hJ⟩ := hn
  obtain ⟨k, hk⟩ := exists_nat_gt ((G + 1 : ℝ) / (c - 1))
  refine ⟨max J k, ?_⟩
  have h1 := hJ (max J k) (le_max_left _ _)
  have h2 : (k : ℝ) ≤ n (max J k) := by
    exact_mod_cast (le_max_right J k).trans (hmono.id_le _)
  have hc1 : 0 < c - 1 := by linarith
  have h3 : (G + 1 : ℝ) < (c - 1) * n (max J k) := by
    rw [div_lt_iff₀ hc1] at hk; nlinarith
  have : (G : ℝ) + n (max J k) < n (max J k + 1) := by nlinarith
  exact_mod_cast this

theorem binarySum_irrational {n : ℕ → ℕ} (hn : IsLacunary n) : Irrational (binarySum n) := by
  have hmono := hn.1
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  obtain ⟨j, hj⟩ := exists_big_gap hn (b.natAbs + 1)
  set N := n j
  obtain ⟨z, hz⟩ := prefix_int n (j + 1) N (fun i hi => hmono.monotone (by omega))
  have hsplit := binarySum_split hmono (j + 1)
  set T := ∑' i, (2 : ℝ)⁻¹ ^ n (i + (j + 1))
  have hT0 := tail_pos hmono (j + 1)
  have hT1 := tail_le hmono (j + 1)
  -- `b * 2^N * T` is an integer
  have hint : (b : ℝ) * 2 ^ N * T = a * 2 ^ N - b * z := by
    have : (b : ℝ) * binarySum n = a := by rw [hab]; field_simp
    rw [← hz]
    have e : T = binarySum n - ∑ i ∈ range (j + 1), (2 : ℝ)⁻¹ ^ n i := by linarith
    rw [e]; linear_combination (2 : ℝ) ^ N * this
  set w : ℤ := a * 2 ^ N - b * z
  have hw : ((w : ℤ) : ℝ) = b * 2 ^ N * T := by rw [hint]; push_cast [w]; ring
  have hw0 : w ≠ 0 := by
    intro h0
    have : (b : ℝ) * 2 ^ N * T = 0 := by rw [← hw, h0]; simp
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hb (by exact_mod_cast h)
      · exact absurd h (by positivity)
    · exact hT0.ne' h
  have habs : |(w : ℝ)| < 1 := by
    rw [hw, abs_mul, abs_mul, abs_of_pos hT0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N)]
    have hb1 : |(b : ℝ)| = (b.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hb1]
    -- `2 ^ N * T ≤ 2 * 2^N * 2⁻¹^(n (j+1)) = 2 * 2⁻¹ ^ (n (j+1) - N)`
    have hle : (2 : ℝ) ^ N * T ≤ 2 * (2⁻¹) ^ (n (j + 1) - N) := by
      have e : (2 : ℝ)⁻¹ ^ n (j + 1) = 2⁻¹ ^ (n (j + 1) - N) * 2⁻¹ ^ N := by
        rw [← pow_add]; congr 1; omega
      calc (2 : ℝ) ^ N * T ≤ 2 ^ N * (2 * 2⁻¹ ^ n (j + 1)) :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
        _ = 2 * (2⁻¹) ^ (n (j + 1) - N) * (2 ^ N * 2⁻¹ ^ N) := by rw [e]; ring
        _ = 2 * (2⁻¹) ^ (n (j + 1) - N) := by rw [← mul_pow]; norm_num
    have hpow : (2 : ℝ)⁻¹ ^ (n (j + 1) - N) ≤ (2⁻¹) ^ (b.natAbs + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hlin : ((b.natAbs : ℕ) : ℝ) * (2 * (2⁻¹) ^ (b.natAbs + 2)) < 1 := by
      have h2 : ((b.natAbs : ℕ) : ℝ) < 2 ^ b.natAbs := by
        exact_mod_cast Nat.lt_two_pow_self
      have : (2 : ℝ) * (2⁻¹) ^ (b.natAbs + 2) = (2⁻¹) ^ b.natAbs / 2 := by
        rw [pow_add]; ring
      rw [this]
      have hp : (2 : ℝ)⁻¹ ^ b.natAbs * 2 ^ b.natAbs = 1 := by rw [← mul_pow]; norm_num
      have hq : (0 : ℝ) < (2⁻¹) ^ b.natAbs := by positivity
      nlinarith
    rw [mul_assoc]
    calc ((b.natAbs : ℕ) : ℝ) * (2 ^ N * T)
        ≤ (b.natAbs : ℝ) * (2 * (2⁻¹) ^ (b.natAbs + 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hle.trans (by linarith)
      _ < 1 := hlin
  have : (1 : ℝ) ≤ |(w : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw0
  linarith

/-! ### Dirichlet: the exponent is at least two -/

theorem goodApprox_two {x : ℝ} (hx : Irrational x) : GoodApprox x 2 := by
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
  have hinj : Set.InjOn (fun q : ℚ => (q.num, q.den)) {q : ℚ | |x - q| < 1 / q.den ^ 2} := by
    intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Rat.ext h.1 h.2
  refine Set.Infinite.mono ?_ (hinf.image hinj)
  rintro ⟨p, d⟩ ⟨q, hq, hpd⟩
  simp only [Prod.mk.injEq] at hpd
  obtain ⟨rfl, rfl⟩ := hpd
  refine ⟨q.den_pos, q.reduced, ?_⟩
  have hq' : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  simp only [Set.mem_ofPred_eq] at hq
  rw [← hq', Real.rpow_neg (by positivity), Real.rpow_two]
  simpa [one_div] using hq

theorem two_le_irrationalityExponent {x : ℝ} (hx : Irrational x) :
    (2 : EReal) ≤ irrationalityExponent x := by
  have := le_irrationalityExponent (goodApprox_two hx)
  exact_mod_cast this

/-! ### Truncation: the exponent is at least the upper limit of successive ratios -/

/-- If `t * n j < n (j + 1)` for infinitely many `j`, then `GoodApprox ξ s` for every `s < t`. -/
theorem goodApprox_of_frequently_ratio {n : ℕ → ℕ} (hn : IsLacunary n) {t s : ℝ} (hst : s < t)
    (hfr : ∃ᶠ j in atTop, t * n j < n (j + 1)) : GoodApprox (binarySum n) s := by
  have hmono := hn.1
  -- the truncation fractions
  let num : ℕ → ℤ := fun j => ∑ i ∈ range (j + 1), ((2 ^ (n j - n i) : ℕ) : ℤ)
  have hnum : ∀ j, ((num j : ℤ) : ℝ) / ((2 ^ n j : ℕ) : ℝ)
      = ∑ i ∈ range (j + 1), (2 : ℝ)⁻¹ ^ n i := by
    intro j
    rw [div_eq_iff (by positivity)]
    simp only [num]; push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hle : n i ≤ n j := hmono.monotone (by simpa [Nat.lt_succ_iff] using hi)
    have := two_pow_mul_inv_pow (N := n j) hle
    push_cast at this
    rw [← this]; ring
  have hodd : ∀ j, Odd (num j) := by
    intro j
    simp only [num]
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.cast_one]
    refine Even.add_one (Finset.even_sum _ (fun i hi => ?_))
    have hlt : n i < n j := hmono (Finset.mem_range.1 hi)
    refine ⟨(2 ^ (n j - n i - 1) : ℕ), ?_⟩
    have : n j - n i = (n j - n i - 1) + 1 := by omega
    rw [this, pow_succ]; push_cast; ring
  have hcop : ∀ j, Nat.Coprime (num j).natAbs (2 ^ n j) := by
    intro j
    apply Nat.Coprime.pow_right
    exact Nat.coprime_two_right.2 (Int.natAbs_odd.2 (hodd j))
  have hev : ∀ᶠ j in atTop, 1 < (t - s) * n j := by
    have hts : 0 < t - s := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t - s))
    filter_upwards [eventually_ge_atTop k] with j hj
    have : (k : ℝ) ≤ n j := by exact_mod_cast hj.trans (hmono.id_le j)
    rw [div_lt_iff₀ hts] at hk; nlinarith
  have hA : {j : ℕ | t * n j < n (j + 1) ∧ 1 < (t - s) * n j}.Infinite :=
    Nat.frequently_atTop_iff_infinite.1 (hfr.and_eventually hev)
  have hinj : Set.InjOn (fun j : ℕ => (num j, 2 ^ n j))
      {j : ℕ | t * n j < n (j + 1) ∧ 1 < (t - s) * n j} := by
    intro j₁ _ j₂ _ h
    simp only [Prod.mk.injEq] at h
    exact hmono.injective (Nat.pow_right_injective le_rfl h.2)
  refine Set.Infinite.mono ?_ (hA.image hinj)
  rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩
  refine ⟨by positivity, hcop j, ?_⟩
  simp only
  rw [hnum j, binarySum_split hmono (j + 1)]
  simp only [add_sub_cancel_left]
  rw [abs_of_pos (tail_pos hmono _)]
  refine lt_of_le_of_lt (tail_le hmono (j + 1)) ?_
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  have h2 : (2 : ℝ) = 2 ^ (1 : ℝ) := by simp
  conv_lhs => rw [h2]
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have : (t * n j : ℝ) < n (j + 1) := hj1
  nlinarith

/-- The successive ratio `n (j + 1) / n j` as an element of `EReal`. -/
noncomputable def ratio (n : ℕ → ℕ) (j : ℕ) : EReal := (((n (j + 1) : ℝ) / n j : ℝ) : EReal)

/-- The hypothesis of Bugeaud's problem in its literal form. -/
theorem isLacunary_iff_liminf (n : ℕ → ℕ) :
    IsLacunary n ↔ StrictMono n ∧ 0 < n 0 ∧ 1 < Filter.liminf (ratio n) atTop := by
  constructor
  · rintro ⟨hm, h0, c, hc, J, hJ⟩
    refine ⟨hm, h0, lt_of_lt_of_le (by exact_mod_cast hc : (1 : EReal) < c) ?_⟩
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop J] with j hj
    have hpos : (0 : ℝ) < n j := by exact_mod_cast (h0.trans_le (hm.monotone (Nat.zero_le j)))
    have : c ≤ (n (j + 1) : ℝ) / n j := by rw [le_div_iff₀ hpos]; exact hJ j hj
    simp only [ratio]; exact_mod_cast this
  · rintro ⟨hm, h0, hl⟩
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hl
    have hev := Filter.eventually_lt_of_lt_liminf hc2 (by isBoundedDefault)
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hev
    refine ⟨hm, h0, c, by exact_mod_cast hc1, J, fun j hj => ?_⟩
    have hpos : (0 : ℝ) < n j := by exact_mod_cast (h0.trans_le (hm.monotone (Nat.zero_le j)))
    have h := hJ j hj
    simp only [ratio] at h
    have : c < (n (j + 1) : ℝ) / n j := by exact_mod_cast h
    rw [lt_div_iff₀ hpos] at this; linarith

/-- Truncation: `limsup n (j+1) / n j ≤ μ(ξ)` (lower half of Theorem A in `EXAMPLES.md`). -/
theorem limsup_ratio_le_irrationalityExponent {n : ℕ → ℕ} (hn : IsLacunary n) :
    Filter.limsup (ratio n) atTop ≤ irrationalityExponent (binarySum n) := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hfr := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hr2
  have hfr' : ∃ᶠ j in atTop, r * n j < n (j + 1) := by
    refine hfr.mono fun j hj => ?_
    have hpos : (0 : ℝ) < n j := by
      exact_mod_cast (hn.2.1.trans_le (hn.1.monotone (Nat.zero_le j)))
    simp only [ratio] at hj
    have : r < (n (j + 1) : ℝ) / n j := by exact_mod_cast hj
    rwa [lt_div_iff₀ hpos] at this
  have := le_irrationalityExponent_of_forall
    (fun s hs => goodApprox_of_frequently_ratio hn hs hfr')
  exact absurd hr1 (not_lt.2 this)

/-- `max(2, limsup n (j+1) / n j) ≤ μ(ξ)`: the lower bound in equation (2) of `EXAMPLES.md`,
valid for every lacunary sequence. -/
theorem max_two_limsup_le_irrationalityExponent {n : ℕ → ℕ} (hn : IsLacunary n) :
    max 2 (Filter.limsup (ratio n) atTop) ≤ irrationalityExponent (binarySum n) :=
  max_le (two_le_irrationalityExponent (binarySum_irrational hn))
    (limsup_ratio_le_irrationalityExponent hn)

end BugeaudLacunaryIrrationality
