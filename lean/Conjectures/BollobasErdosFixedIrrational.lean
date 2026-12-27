import Mathlib.Tactic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Dist
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Common neighbors in the Bollobás–Erdős graph for a fixed irrational parameter

Join distinct `i, j ∈ {1, …, p}` when `{α (i - j)²} < d`.  This file formalizes
`results/bollobas-erdos-fixed-irrational/PROOF.md`:

* `overlap_eq`, `integral_g` — the overlap formula (3);
* `simultaneous_estimate`, `degree_estimate`, `codegree_estimate`, `edge_count` — Proposition 2,
  for parameters `α_p → α` irrational;
* `table_same_differences`, `two_orders`, `theorem_one`, `halfPeriodBias_pos`, `ncard_simultaneous_eq`, `ncard_paths` —
  Section 3, Theorem 1 and the relations between the three counts;
* `corollary`, `dense_threshold` — Section 4;
* `overlap_hasSum`, `formula_eight`, `norm_sum_e_le`, `fixed_difference`,
  `exceptional_differences`, `jumbled` — Section 5;
* `varying_parameters`, `varying_parameters_paths` — Section 6;
* `not_upper_bound`, `not_two_sided_bound` — the two printed bounds of Section 7;
* `codegree_deviations_and_short_paths` — Theorem 1 and the Corollary in "arbitrarily large `k`"
  form.
-/

namespace BollobasErdosFixedIrrational

open Filter Topology Real
open scoped Nat

/-! ## Definitions -/

/-- The edge test `{α (i - j)²} < d`. -/
def BelowThreshold (α d : ℝ) (i j : ℕ) : Prop :=
  Int.fract (α * ((i : ℝ) - (j : ℝ)) ^ 2) < d

/-- The vertices `t ∈ {1, …, p}` passing the test with `i` and with `j`
(the count of Remark 2, endpoints included). -/
def simultaneous (α d : ℝ) (p i j : ℕ) : Set ℕ :=
  {t ∈ Set.Icc 1 p | BelowThreshold α d t i ∧ BelowThreshold α d t j}

/-- The number `C_p(i,j)` of common neighbors. -/
noncomputable def codegree (α d : ℝ) (p i j : ℕ) : ℕ :=
  (simultaneous α d p i j \ {i, j}).ncard

open scoped Classical in
/-- Common neighbors plus the direct edge. -/
noncomputable def shortPaths (α d : ℝ) (p i j : ℕ) : ℕ :=
  codegree α d p i j + (if i ≠ j ∧ BelowThreshold α d i j then 1 else 0)

/-- The property `P` holds for the three counts divided by `p`. -/
def AllThreeRatesSatisfy (α d : ℝ) (p i j : ℕ) (P : ℝ → Prop) : Prop :=
  P (((simultaneous α d p i j).ncard : ℝ) / (p : ℝ)) ∧
  P ((codegree α d p i j : ℝ) / (p : ℝ)) ∧
  P ((shortPaths α d p i j : ℝ) / (p : ℝ))

/-- The constant `A(d)`. -/
noncomputable def halfPeriodBias (d : ℝ) : ℝ :=
  let r := min d (1 - d)
  if r ≤ 1 / 4 then r ^ 2 / 2 else r / 2 - 1 / 16 - r ^ 2 / 2

/-- There are arbitrarily large `k` with a pair `i < j` at order `p = ⌊ck⌋ > k` satisfying `P`. -/
def HasArbitrarilyLargePairs (c : ℝ) (P : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ K : ℕ, ∃ k p i j : ℕ,
    K < k ∧ p = ⌊c * (k : ℝ)⌋₊ ∧ k < p ∧
    1 ≤ i ∧ i < j ∧ j ≤ p ∧ P k p i j

/-! ## The circle -/

/-- `E(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  rw [show (((2 * π * (n : ℝ) : ℝ)) : ℂ) * Complex.I = (n : ℂ) * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma e_zero : e 0 = 1 := by simpa using e_int 0

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofNat]

lemma fourier_coe (n : ℤ) (x : ℝ) : fourier n (x : AddCircle (1 : ℝ)) = e (n * x) := by
  rw [fourier_coe_apply]; unfold e; congr 1; push_cast; ring

/-- Distance to the nearest integer. -/
noncomputable def circ (x : ℝ) : ℝ := |x - round x|

lemma circ_nonneg (x : ℝ) : 0 ≤ circ x := abs_nonneg _

lemma circ_le (x : ℝ) (n : ℤ) : circ x ≤ |x - n| := round_le x n

lemma circ_le_half (x : ℝ) : circ x ≤ 1 / 2 := abs_sub_round x

lemma circ_add_int (x : ℝ) (n : ℤ) : circ (x + n) = circ x := by
  unfold circ; rw [round_add_intCast]; push_cast; ring_nf

lemma circ_lipschitz (x y : ℝ) : |circ x - circ y| ≤ |x - y| := by
  have key : ∀ a b : ℝ, circ a - circ b ≤ |a - b| := by
    intro a b
    have h1 := circ_le a (round b)
    have h2 := abs_sub_le a b (round b : ℝ)
    unfold circ at h1 ⊢; linarith
  rw [abs_le]
  refine ⟨?_, key x y⟩
  have := key y x
  rw [abs_sub_comm] at this; linarith

lemma continuous_circ : Continuous circ :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using circ_lipschitz x y).continuous

lemma circ_neg (x : ℝ) : circ (-x) = circ x := by
  have key : ∀ a : ℝ, circ (-a) ≤ circ a := by
    intro a
    have := circ_le (-a) (-round a)
    have h : |-a - ((-round a : ℤ) : ℝ)| = |a - round a| := by
      rw [← abs_neg]; push_cast; ring_nf
    rw [h] at this; exact this
  refine le_antisymm (key x) ?_
  have := key (-x); rwa [neg_neg] at this

lemma circ_eq_abs {x : ℝ} (h : |x| ≤ 1 / 2) : circ x = |x| := by
  refine le_antisymm (by simpa using circ_le x 0) ?_
  by_cases h0 : round x = 0
  · simp [circ, h0]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 := abs_sub_abs_le_abs_sub (round x : ℝ) x
    rw [abs_sub_comm] at h2
    unfold circ; linarith

lemma circ_of_mem {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : circ z = min z (1 - z) := by
  rcases le_or_gt z (1 / 2) with h | h
  · rw [circ_eq_abs (by rw [abs_of_nonneg h0]; exact h), abs_of_nonneg h0,
      min_eq_left (by linarith)]
  · have hc : circ z = circ (z - 1) := by
      have := circ_add_int (z - 1) 1; simpa using this
    rw [hc, circ_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    ring

lemma circ_pos_of_irrational {α : ℝ} (hα : Irrational α) {n : ℤ} (hn : n ≠ 0) :
    0 < circ (n * α) := by
  refine abs_pos.mpr (sub_ne_zero.mpr ?_)
  exact (hα.intCast_mul hn).ne_int _

lemma four_circ_le (x : ℝ) : 4 * circ x ≤ ‖e x - 1‖ := by
  have h1 : ‖e x - 1‖ = 2 * |sin (π * x)| := by
    unfold e
    rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_two]
    congr 3; ring
  have h2 : |sin (π * x)| = |sin (π * (x - round x))| := by
    rw [mul_sub, mul_comm π (round x : ℝ), Real.sin_sub_int_mul_pi, abs_mul]
    simp
  have h3 : 2 * circ x ≤ |sin (π * (x - round x))| := by
    have hc := circ_le_half x
    have hc0 := circ_nonneg x
    have hj := Real.mul_le_sin (x := π * circ x) (mul_nonneg pi_pos.le hc0)
      (by nlinarith [pi_pos])
    have : 2 / π * (π * circ x) = 2 * circ x := by field_simp
    rw [this] at hj
    have : |sin (π * (x - round x))| = |sin (π * circ x)| := by
      rcases le_or_gt 0 (x - round x) with h | h
      · rw [circ, abs_of_nonneg h]
      · rw [circ, abs_of_neg h, mul_neg, sin_neg, abs_neg]
    rw [this]
    exact hj.trans (le_abs_self _)
  rw [h1, h2]; linarith

/-- The geometric sum bound `|Σ_{t<p} E(tx)| ≤ 1/(2‖x‖)`. -/
lemma norm_geom_le (x : ℝ) (hx : 0 < circ x) (p : ℕ) :
    ‖∑ t ∈ Finset.range p, e (t * x)‖ ≤ 1 / (2 * circ x) := by
  have h4 := four_circ_le x
  have hne : e x ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at h4; linarith
  simp_rw [e_nat_mul]
  rw [geom_sum_eq hne, norm_div, div_le_div_iff₀ (by linarith) (by positivity)]
  have h2 : ‖e x ^ p - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_e]; norm_num
  nlinarith

lemma sum_Icc_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p : ℕ) :
    ∑ t ∈ Finset.Icc 1 p, f t = ∑ s ∈ Finset.range p, f (s + 1) := by
  induction p with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- `|D_p(x)| ≤ min(1, 1/(2p‖x‖))`, stated for the unnormalized sum. -/
theorem norm_sum_e_le (x : ℝ) (p : ℕ) :
    ‖∑ t ∈ Finset.Icc 1 p, e (t * x)‖ ≤ p ∧
      (0 < circ x → ‖∑ t ∈ Finset.Icc 1 p, e (t * x)‖ ≤ 1 / (2 * circ x)) := by
  constructor
  · refine (norm_sum_le _ _).trans ?_
    simp [norm_e]
  · intro hx
    have : ∑ t ∈ Finset.Icc 1 p, e (t * x) = e x * ∑ s ∈ Finset.range p, e (s * x) := by
      rw [sum_Icc_eq_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← e_add]; congr 1; push_cast; ring
    rw [this, norm_mul, norm_e, one_mul]
    exact norm_geom_le x hx p

/-! ## Weyl differencing -/

/-- Estimate (5): quadratic exponential sums with leading coefficient tending to an irrational
number are `o(p)`, uniformly in the linear coefficient. -/
theorem weyl {γ : ℕ → ℝ} {γ₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (hirr : Irrational γ₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ θ : ℝ,
      ‖∑ t ∈ Finset.range p, e (γ p * (t : ℝ) ^ 2 + θ * t)‖ ≤ ε * p := by
  obtain ⟨H, hH⟩ := exists_nat_gt (8 / ε ^ 2)
  have hH0 : (0 : ℝ) < H := lt_trans (by positivity) hH
  have hfreq : ∀ᶠ p : ℕ in atTop, ∀ h ∈ Finset.range H, ∀ h' ∈ Finset.range H, h ≠ h' →
      circ ((((2 * ((h : ℤ) - h') : ℤ)) : ℝ) * γ₀) / 2 ≤
        circ ((((2 * ((h : ℤ) - h') : ℤ)) : ℝ) * γ p) := by
    rw [eventually_all_finset]; intro h _
    rw [eventually_all_finset]; intro h' _
    by_cases hh : h = h'
    · exact Eventually.of_forall fun _ hne => absurd hh hne
    have hn : (2 * ((h : ℤ) - h') : ℤ) ≠ 0 := by omega
    have hpos := circ_pos_of_irrational hirr hn
    have ht := (continuous_circ.tendsto _).comp
      (hγ.const_mul (((2 * ((h : ℤ) - h') : ℤ)) : ℝ))
    filter_upwards [ht.eventually (eventually_ge_nhds (half_lt_self hpos))] with p hp _ using hp
  set K : ℝ := ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
    1 / circ ((((2 * ((h : ℤ) - h') : ℤ)) : ℝ) * γ₀) with hK
  have hK0 : 0 ≤ K :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      div_nonneg zero_le_one (circ_nonneg _)
  filter_upwards [hfreq,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8 * K / ε ^ 2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * H / ε)]
    with p hp hp1 hp2 θ
  set z : ℕ → ℂ := fun t => e (γ p * (t : ℝ) ^ 2 + θ * t) with hz
  set S := ∑ t ∈ Finset.range p, z t with hS
  set W := ∑ t ∈ Finset.range p, ∑ h ∈ Finset.range H, z (t + h) with hW
  have hshift : ∀ h : ℕ, ‖S - ∑ t ∈ Finset.range p, z (t + h)‖ ≤ 2 * h := by
    intro h
    have h1 := Finset.sum_range_add z p h
    have h2 := Finset.sum_range_add z h p
    rw [add_comm h p] at h2
    have h3 : S - ∑ t ∈ Finset.range p, z (t + h)
        = ∑ t ∈ Finset.range h, z t - ∑ t ∈ Finset.range h, z (p + t) := by
      have : ∑ t ∈ Finset.range p, z (t + h) = ∑ t ∈ Finset.range p, z (h + t) := by
        simp_rw [add_comm]
      rw [this, hS]; linear_combination h2 - h1
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    have hb : ∀ f : ℕ → ℝ, ‖∑ t ∈ Finset.range h, e (f t)‖ ≤ h := fun f =>
      (norm_sum_le _ _).trans (by simp [norm_e])
    have ha := hb (fun t => γ p * (t : ℝ) ^ 2 + θ * t)
    have hb' := hb (fun t => γ p * ((p + t : ℕ) : ℝ) ^ 2 + θ * ((p + t : ℕ) : ℝ))
    simp only [hz]; linarith
  have hmain : (H : ℝ) * ‖S‖ ≤ ‖W‖ + 2 * H ^ 2 := by
    have h1 : (H : ℂ) * S - W = ∑ h ∈ Finset.range H, (S - ∑ t ∈ Finset.range p, z (t + h)) := by
      rw [Finset.sum_sub_distrib, hW, Finset.sum_comm]
      simp
    have h2 : ‖(H : ℂ) * S - W‖ ≤ 2 * H ^ 2 := by
      rw [h1]
      refine (norm_sum_le _ _).trans ?_
      have : ∀ h ∈ Finset.range H, ‖S - ∑ t ∈ Finset.range p, z (t + h)‖ ≤ 2 * (H : ℝ) := by
        intro h hh
        refine (hshift h).trans ?_
        have : (h : ℝ) ≤ H := by exact_mod_cast (Finset.mem_range.mp hh).le
        linarith
      refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
      simp; ring
    have h3 := norm_le_norm_add_norm_sub' ((H : ℂ) * S) W
    rw [norm_mul, Complex.norm_natCast] at h3
    linarith
  have hsq : ‖W‖ ^ 2 ≤ p * (H * p + K * H ^ 2) := by
    have h1 : ‖W‖ ^ 2 ≤ p * ∑ t ∈ Finset.range p, ‖∑ h ∈ Finset.range H, z (t + h)‖ ^ 2 := by
      have h2 : ‖W‖ ≤ ∑ t ∈ Finset.range p, ‖∑ h ∈ Finset.range H, z (t + h)‖ := norm_sum_le _ _
      have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range p)
        (f := fun t => ‖∑ h ∈ Finset.range H, z (t + h)‖)
      rw [Finset.card_range] at h3
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h4 : ((∑ t ∈ Finset.range p, ‖∑ h ∈ Finset.range H, z (t + h)‖ ^ 2 : ℝ) : ℂ)
        = ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
          ∑ t ∈ Finset.range p, z (t + h) * (starRingEnd ℂ) (z (t + h')) := by
      push_cast
      simp_rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ => Finset.sum_comm
    have h5 : ∑ t ∈ Finset.range p, ‖∑ h ∈ Finset.range H, z (t + h)‖ ^ 2
        ≤ ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
          ‖∑ t ∈ Finset.range p, z (t + h) * (starRingEnd ℂ) (z (t + h'))‖ := by
      have h6 := congrArg Complex.re h4
      rw [Complex.ofReal_re] at h6
      rw [h6]
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      exact Finset.sum_le_sum fun h _ => norm_sum_le _ _
    refine h5.trans ?_
    have h7 : ∀ h ∈ Finset.range H, ∀ h' ∈ Finset.range H,
        ‖∑ t ∈ Finset.range p, z (t + h) * (starRingEnd ℂ) (z (t + h'))‖
          ≤ (if h = h' then (p : ℝ) else 0)
            + 1 / circ ((((2 * ((h : ℤ) - h') : ℤ)) : ℝ) * γ₀) := by
      intro h hh h' hh'
      split_ifs with heq
      · refine le_add_of_le_of_nonneg ((norm_sum_le _ _).trans ?_)
          (div_nonneg zero_le_one (circ_nonneg _))
        simp [hz, norm_e, conj_e]
      · set x := (((2 * ((h : ℤ) - h') : ℤ)) : ℝ) * γ p with hx
        set C : ℝ := γ p * ((h : ℝ) ^ 2 - (h' : ℝ) ^ 2) + θ * (h - h') with hC
        have hterm : ∀ t : ℕ, z (t + h) * (starRingEnd ℂ) (z (t + h')) = e C * e (t * x) := by
          intro t
          simp only [hz, conj_e, ← e_add]
          congr 1; rw [hC, hx]; push_cast; ring
        have hn : (2 * ((h : ℤ) - h') : ℤ) ≠ 0 := by omega
        have h0 := circ_pos_of_irrational hirr hn
        have h8 := hp h hh h' hh' heq
        rw [← hx] at h8
        have h9 : 0 < circ x := lt_of_lt_of_le (half_pos h0) h8
        simp_rw [hterm, ← Finset.mul_sum]
        rw [norm_mul, norm_e, one_mul, zero_add]
        refine (norm_geom_le x h9 p).trans ?_
        exact one_div_le_one_div_of_le h0 (by linarith)
    refine (Finset.sum_le_sum fun h hh => Finset.sum_le_sum (h7 h hh)).trans ?_
    simp_rw [Finset.sum_add_distrib]
    rw [← hK]
    have hd : ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H, (if h = h' then (p : ℝ) else 0)
        = H * p := by
      rw [Finset.sum_congr rfl fun h hh => by rw [Finset.sum_ite_eq, ite_eq_left hh]]
      simp
    rw [hd]
    have hH1 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by
      have : 1 ≤ H := by exact_mod_cast hH0
      have : (1 : ℝ) ≤ H := by exact_mod_cast this
      nlinarith
    linarith [le_mul_of_one_le_right hK0 hH1]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have h8H : 8 ≤ (H : ℝ) * ε ^ 2 := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hH; linarith
  have h8K : 8 * K ≤ (p : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).mp hp1
  have h4H : 4 * (H : ℝ) ≤ p * ε := (div_le_iff₀ hε).mp hp2
  have hW' : ‖W‖ ≤ H * (ε * p) / 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
      (hsq.trans ?_)
    have a : (p : ℝ) ^ 2 * H * 8 ≤ (p : ℝ) ^ 2 * H * (H * ε ^ 2) :=
      mul_le_mul_of_nonneg_left h8H (by positivity)
    have b : (p : ℝ) * H ^ 2 * (8 * K) ≤ (p : ℝ) * H ^ 2 * (p * ε ^ 2) :=
      mul_le_mul_of_nonneg_left h8K (by positivity)
    nlinarith
  have h9 : (H : ℝ) * (2 * H * 2) ≤ H * (p * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hH0.le
  have : (H : ℝ) * ‖S‖ ≤ H * (ε * p) := by nlinarith
  exact le_of_mul_le_mul_left this hH0

/-! ## The pair of quadratic phases -/

/-- The phase `α (t - i)²` on the circle. -/
def phase (α : ℝ) (t i : ℕ) : ℝ := α * ((t : ℝ) - (i : ℝ)) ^ 2

/-- Sum over `t` of the difference between the value of `f ⊗ g` at the pair of phases and its
average over a common shift of both coordinates. -/
noncomputable def defect (α : ℝ) (p i j : ℕ) (f g : C(AddCircle (1 : ℝ), ℂ)) : ℂ :=
  ∑ t ∈ Finset.Icc 1 p,
    (f (phase α t i : ℝ) * g (phase α t j : ℝ)
      - ∫ u in (0 : ℝ)..1, f ((phase α t i + u : ℝ)) * g ((phase α t j + u : ℝ)))

def Negligible (α : ℕ → ℝ) (f g : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, ∀ i j : ℕ, ‖defect (α p) p i j f g‖ ≤ ε * p

lemma continuous_shift (f : C(AddCircle (1 : ℝ), ℂ)) (x : ℝ) :
    Continuous fun u : ℝ => f ((x + u : ℝ)) :=
  f.continuous.comp ((AddCircle.continuous_mk' 1).comp (continuous_const.add continuous_id))

lemma defect_add_left (α : ℝ) (p i j : ℕ) (f f' g : C(AddCircle (1 : ℝ), ℂ)) :
    defect α p i j (f + f') g = defect α p i j f g + defect α p i j f' g := by
  unfold defect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [ContinuousMap.add_apply, add_mul]
  rw [intervalIntegral.integral_add]
  · ring
  · exact ((continuous_shift f _).mul (continuous_shift g _)).intervalIntegrable _ _
  · exact ((continuous_shift f' _).mul (continuous_shift g _)).intervalIntegrable _ _

lemma defect_smul_left (α : ℝ) (p i j : ℕ) (a : ℂ) (f g : C(AddCircle (1 : ℝ), ℂ)) :
    defect α p i j (a • f) g = a * defect α p i j f g := by
  unfold defect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
  ring

lemma defect_comm (α : ℝ) (p i j : ℕ) (f g : C(AddCircle (1 : ℝ), ℂ)) :
    defect α p i j f g = defect α p j i g f := by
  unfold defect
  simp_rw [mul_comm]

lemma norm_defect_le (α : ℝ) (p i j : ℕ) (f g : C(AddCircle (1 : ℝ), ℂ)) :
    ‖defect α p i j f g‖ ≤ p * (2 * (‖f‖ * ‖g‖)) := by
  unfold defect
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ x y : AddCircle (1 : ℝ), ‖f x * g y‖ ≤ ‖f‖ * ‖g‖ := fun x y => by
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm y) (norm_nonneg _) (norm_nonneg _)
  have : ∀ t ∈ Finset.Icc 1 p,
      ‖f (phase α t i : ℝ) * g (phase α t j : ℝ)
        - ∫ u in (0 : ℝ)..1, f ((phase α t i + u : ℝ)) * g ((phase α t j + u : ℝ))‖
        ≤ 2 * (‖f‖ * ‖g‖) := by
    intro t _
    refine (norm_sub_le _ _).trans ?_
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ‖f‖ * ‖g‖)
      (f := fun u => f ((phase α t i + u : ℝ)) * g ((phase α t j + u : ℝ))) fun u _ => h _ _
    rw [sub_zero, abs_one, mul_one] at h2
    linarith [h (phase α t i : ℝ) (phase α t j : ℝ)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp

/-- The functions `f` for which `f ⊗ g` is negligible form a subspace. -/
noncomputable def goodLeft (α : ℕ → ℝ) (g : C(AddCircle (1 : ℝ), ℂ)) :
    Submodule ℂ C(AddCircle (1 : ℝ), ℂ) where
  carrier := {f | Negligible α f g}
  zero_mem' := by
    intro ε hε
    refine Eventually.of_forall fun p i j => ?_
    have : defect (α p) p i j 0 g = 0 := by
      unfold defect; simp
    rw [this, norm_zero]; positivity
  add_mem' := by
    intro f f' hf hf' ε hε
    filter_upwards [hf (ε / 2) (half_pos hε), hf' (ε / 2) (half_pos hε)] with p h h' i j
    rw [defect_add_left]
    refine (norm_add_le _ _).trans ?_
    linarith [h i j, h' i j]
  smul_mem' := by
    intro a f hf ε hε
    filter_upwards [hf (ε / (‖a‖ + 1)) (by positivity)] with p h i j
    rw [defect_smul_left, norm_mul]
    refine (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg a]

lemma isClosed_goodLeft (α : ℕ → ℝ) (g : C(AddCircle (1 : ℝ), ℂ)) :
    IsClosed (goodLeft α g : Set C(AddCircle (1 : ℝ), ℂ)) := by
  refine isClosed_of_closure_subset fun f hf ε hε => ?_
  obtain ⟨f', hf', hd⟩ := Metric.mem_closure_iff.mp hf (ε / (4 * (‖g‖ + 1))) (by positivity)
  filter_upwards [hf' (ε / 2) (half_pos hε)] with p h i j
  have h1 : f = (f - f') + f' := by abel
  rw [h1, defect_add_left]
  refine (norm_add_le _ _).trans ?_
  have h2 := norm_defect_le (α p) p i j (f - f') g
  have h3 : 2 * (‖f - f'‖ * ‖g‖) ≤ ε / 2 := by
    rw [← dist_eq_norm]
    have h4 : dist f f' * (4 * (‖g‖ + 1)) ≤ ε := ((lt_div_iff₀ (by positivity)).mp hd).le
    nlinarith [norm_nonneg g, dist_nonneg (x := f) (y := f')]
  have h5 := h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg p))
  linarith [h i j]

lemma integral_e_int (n : ℤ) : ∫ u in (0 : ℝ)..1, e (n * u) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [e_zero]
  · have hc : ((2 * π * n : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (Int.cast_ne_zero.mpr h)
    have h1 : ∀ u : ℝ, e (n * u) = Complex.exp (((2 * π * n : ℝ) : ℂ) * Complex.I * u) := by
      intro u; unfold e; congr 1; push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (((2 * π * n : ℝ) : ℂ) * Complex.I * (1 : ℝ)) = 1 := by
      rw [← h1, mul_one, e_int]
    rw [h2]; simp

lemma negligible_fourier {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) (h l : ℤ) : Negligible α (fourier h) (fourier l) := by
  intro ε hε
  have hsplit : ∀ (a : ℝ) (p i j : ℕ),
      defect a p i j (fourier h) (fourier l)
        = if h + l = 0 then 0
          else ∑ t ∈ Finset.Icc 1 p, e (h * phase a t i + l * phase a t j) := by
    intro a p i j
    have hprod : ∀ x y : ℝ, fourier h (x : AddCircle (1 : ℝ)) * fourier l (y : AddCircle (1 : ℝ))
        = e (h * x + l * y) := fun x y => by rw [fourier_coe, fourier_coe, ← e_add]
    have hint : ∀ x y : ℝ,
        ∫ u in (0 : ℝ)..1, fourier h ((x + u : ℝ) : AddCircle (1 : ℝ))
            * fourier l ((y + u : ℝ) : AddCircle (1 : ℝ))
          = if h + l = 0 then e (h * x + l * y) else 0 := by
      intro x y
      have : ∀ u : ℝ, fourier h ((x + u : ℝ) : AddCircle (1 : ℝ))
            * fourier l ((y + u : ℝ) : AddCircle (1 : ℝ))
          = e (h * x + l * y) * e (((h + l : ℤ) : ℝ) * u) := by
        intro u
        rw [hprod, ← e_add]; congr 1; push_cast; ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, integral_e_int]
      split_ifs <;> simp
    unfold defect
    simp_rw [hint, hprod]
    split_ifs <;> simp
  by_cases h0 : h + l = 0
  · refine Eventually.of_forall fun p i j => ?_
    rw [hsplit, ite_eq_left h0, norm_zero]; positivity
  have hw := weyl (γ := fun p => ((h + l : ℤ) : ℝ) * α p) (hα.const_mul _)
    (hirr.intCast_mul h0) hε
  filter_upwards [hw] with p hp i j
  rw [hsplit, ite_eq_right h0, sum_Icc_eq_range]
  set θ : ℝ := 2 * α p * (h * (1 - i) + l * (1 - j)) with hθ
  set C : ℝ := α p * (h * (1 - (i : ℝ)) ^ 2 + l * (1 - (j : ℝ)) ^ 2) with hC
  have : ∀ s : ℕ, e (h * phase (α p) (s + 1) i + l * phase (α p) (s + 1) j)
      = e C * e ((((h + l : ℤ) : ℝ) * α p) * (s : ℝ) ^ 2 + θ * s) := by
    intro s
    rw [← e_add]; congr 1; rw [hC, hθ]; unfold phase; push_cast; ring
  simp_rw [this, ← Finset.mul_sum]
  rw [norm_mul, norm_e, one_mul]
  exact hp θ

/-- Equidistribution of the pair of phases, uniformly in the vertices. -/
theorem negligible_all {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) (f g : C(AddCircle (1 : ℝ), ℂ)) : Negligible α f g := by
  have key : ∀ g' : C(AddCircle (1 : ℝ), ℂ),
      (∀ h : ℤ, Negligible α (fourier h) g') → ∀ f' : C(AddCircle (1 : ℝ), ℂ),
        Negligible α f' g' := by
    intro g' hg f'
    have h1 : (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure
        ≤ goodLeft α g' := by
      refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_goodLeft α g')
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact hg n
    rw [span_fourier_closure_eq_top] at h1
    exact h1 (Submodule.mem_top (x := f'))
  have swap : ∀ a b : C(AddCircle (1 : ℝ), ℂ), Negligible α a b → Negligible α b a := by
    intro a b hab ε hε
    filter_upwards [hab ε hε] with p hp i j
    rw [defect_comm]; exact hp j i
  refine key g (fun h => swap _ _ ?_) f
  exact key (fourier h) (fun l => negligible_fourier hα hirr l h) g

/-! ## The overlap function -/

/-- `g_d(y) = (r - ‖y‖)_+ - r²` with `r = min(d, 1 - d)`. -/
noncomputable def g (d y : ℝ) : ℝ := max (min d (1 - d) - circ y) 0 - min d (1 - d) ^ 2

/-- `F_d(y)`, the length of the overlap of `[0,d)` with its translate by `y`
(see `overlap_eq`). -/
noncomputable def F (d y : ℝ) : ℝ := g d y + d ^ 2

/-- The indicator of `[0,d)` on the circle. -/
noncomputable def ind (d x : ℝ) : ℝ := if Int.fract x < d then 1 else 0

lemma ind_nonneg (d x : ℝ) : 0 ≤ ind d x := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (d x : ℝ) : ind d x ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_add_int (d x : ℝ) (n : ℤ) : ind d (x + n) = ind d x := by
  unfold ind; rw [Int.fract_add_intCast]
lemma ind_periodic (d : ℝ) : Function.Periodic (ind d) 1 := fun x => by
  simpa using ind_add_int d x 1
lemma measurable_ind (d : ℝ) : Measurable (ind d) :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const) measurable_const
    measurable_const

lemma g_add_int (d y : ℝ) (n : ℤ) : g d (y + n) = g d y := by unfold g; rw [circ_add_int]
lemma g_periodic (d : ℝ) : Function.Periodic (g d) 1 := fun x => by
  simpa using g_add_int d x 1
lemma continuous_g (d : ℝ) : Continuous (g d) := by
  unfold g
  exact ((continuous_const.sub continuous_circ).max continuous_const).sub continuous_const
lemma g_lipschitz (d x y : ℝ) : |g d x - g d y| ≤ |x - y| := by
  unfold g
  rw [sub_sub_sub_cancel_right]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact circ_lipschitz x y

lemma F_zero_arg {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : F d 0 = d := by
  have hc : circ 0 = 0 := by simp [circ]
  unfold F g
  rw [hc, sub_zero, max_eq_left (le_min h0 (by linarith))]
  rcases le_total d (1 - d) with h | h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h]; ring

lemma integrable_ind_mul (d x y a b : ℝ) :
    IntervalIntegrable (fun u => ind d (u + x) * ind d (u + y)) MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact (((measurable_ind d).comp (measurable_id.add_const x)).mul
      ((measurable_ind d).comp (measurable_id.add_const y))).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    simp only []
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _))]
    exact (mul_le_mul (ind_le_one _ _) (ind_le_one _ _) (ind_nonneg _ _) zero_le_one).trans_eq
      (one_mul 1)

lemma overlap_value {d z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    max (d - z) 0 + max (z + d - 1) 0 = F d z := by
  unfold F g
  rw [circ_of_mem hz0 hz1]
  rcases le_total d (1 - d) with h | h
  · rw [min_eq_left h]
    have e : max (d - min z (1 - z)) 0 - d ^ 2 + d ^ 2 = max (d - min z (1 - z)) 0 := by ring
    rw [e]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · rw [min_eq_right h]
    have e : max (1 - d - min z (1 - z)) 0 - (1 - d) ^ 2 + d ^ 2
        = max (1 - d - min z (1 - z)) 0 + 2 * d - 1 := by ring
    rw [e]
    simp only [max_def, min_def]
    split_ifs <;> linarith

/-- The overlap formula: the measure `∫₀¹ 1_{[0,d)}(u+x) 1_{[0,d)}(u+y) du` of the intersection of
two shifted arcs of length `d` is `F_d(x - y)`. -/
theorem overlap_eq {d : ℝ} (_hd0 : 0 < d) (hd1 : d < 1) (x y : ℝ) :
    ∫ u in (0 : ℝ)..1, ind d (u + x) * ind d (u + y) = F d (x - y) := by
  set z := Int.fract (x - y) with hz
  have hz0 : 0 ≤ z := Int.fract_nonneg _
  have hz1 : z < 1 := Int.fract_lt_one _
  have hxy : x - y = z + ⌊x - y⌋ := (Int.fract_add_floor _).symm
  -- shift the variable
  have h1 : ∫ u in (0 : ℝ)..1, ind d (u + x) * ind d (u + y)
      = ∫ v in (0 : ℝ)..1, ind d v * ind d (v - z) := by
    have hper : Function.Periodic (fun v => ind d v * ind d (v - z)) 1 := by
      intro v
      simp only []
      rw [ind_periodic d v, show v + 1 - z = v - z + 1 by ring, ind_periodic d]
    have h2 : ∀ u : ℝ, ind d (u + x) * ind d (u + y)
        = (fun v => ind d v * ind d (v - z)) (u + x) := by
      intro u
      have : u + x - z = u + y + ⌊x - y⌋ := by linear_combination hxy
      simp only [this, ind_add_int]
    simp_rw [h2]
    rw [intervalIntegral.integral_comp_add_right (fun v => ind d v * ind d (v - z)), zero_add,
      add_comm 1 x]
    have h3 := hper.intervalIntegral_add_eq x 0
    rwa [zero_add] at h3
  have h4 : ∫ v in (0 : ℝ)..1, ind d v * ind d (v - z)
      = ∫ v in Set.Ico (0 : ℝ) 1,
          ((Set.Ico z (z + d)).indicator 1 v + (Set.Iio (z + d - 1)).indicator 1 v)
            * (Set.Iio d).indicator (1 : ℝ → ℝ) v := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun v hv => ?_
    obtain ⟨hv0, hv1⟩ := hv
    have hfv : Int.fract v = v := Int.fract_eq_self.mpr ⟨hv0, hv1⟩
    have h5 : ind d v = (Set.Iio d).indicator (1 : ℝ → ℝ) v := by
      simp [ind, hfv, Set.indicator_apply]
    have h6 : ind d (v - z)
        = (Set.Ico z (z + d)).indicator 1 v + (Set.Iio (z + d - 1)).indicator 1 v := by
      rcases le_or_gt z v with h | h
      · have hf : Int.fract (v - z) = v - z :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        have hn : ¬ v < z + d - 1 := by linarith
        have hiff : v - z < d ↔ v < z + d := by constructor <;> intro <;> linarith
        simp [ind, hf, Set.indicator_apply, h, hn, hiff]
      · have hf : Int.fract (v - z) = v - z + 1 := by
          rw [← Int.fract_add_one]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        have hn : ¬ z ≤ v := by linarith
        have hiff : v - z + 1 < d ↔ v < z + d - 1 := by constructor <;> intro <;> linarith
        simp [ind, hf, Set.indicator_apply, hn, hiff]
    simp only [h5, h6, mul_comm]
  have h7 : ∫ v in Set.Ico (0 : ℝ) 1,
      ((Set.Ico z (z + d)).indicator 1 v + (Set.Iio (z + d - 1)).indicator 1 v)
        * (Set.Iio d).indicator (1 : ℝ → ℝ) v
      = max (d - z) 0 + max (z + d - 1) 0 := by
    have hrw : ∀ v : ℝ,
        ((Set.Ico z (z + d)).indicator 1 v + (Set.Iio (z + d - 1)).indicator 1 v)
          * (Set.Iio d).indicator (1 : ℝ → ℝ) v
        = (Set.Ico z (z + d) ∩ Set.Iio d).indicator 1 v
          + (Set.Iio (z + d - 1) ∩ Set.Iio d).indicator (1 : ℝ → ℝ) v := by
      intro v
      rw [add_mul, Set.inter_indicator_one, Set.inter_indicator_one]; rfl
    simp_rw [hrw]
    have e1 : Set.Ico z (z + d) ∩ Set.Iio d = Set.Ico z d := by
      rw [Set.Ico_inter_Iio, min_eq_right (by linarith)]
    have e2 : Set.Iio (z + d - 1) ∩ Set.Iio d = Set.Iio (z + d - 1) := by
      rw [Set.Iio_inter_Iio, min_eq_left (by linarith)]
    rw [e1, e2]
    have hint : ∀ s : Set ℝ, MeasurableSet s → MeasureTheory.Integrable (s.indicator (1 : ℝ → ℝ))
        (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) := fun s hs =>
      (MeasureTheory.integrable_const (1 : ℝ)).indicator hs
    rw [MeasureTheory.integral_add (hint _ measurableSet_Ico) (hint _ measurableSet_Iio),
      MeasureTheory.integral_indicator_one measurableSet_Ico,
      MeasureTheory.integral_indicator_one measurableSet_Iio,
      MeasureTheory.measureReal_restrict_apply measurableSet_Ico,
      MeasureTheory.measureReal_restrict_apply measurableSet_Iio]
    have e3 : Set.Ico z d ∩ Set.Ico 0 1 = Set.Ico z d := by
      rw [Set.inter_eq_left]
      exact Set.Ico_subset_Ico hz0 hd1.le
    have e4 : Set.Iio (z + d - 1) ∩ Set.Ico 0 1 = Set.Ico 0 (z + d - 1) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
    rw [e3, e4, Real.volume_real_Ico, Real.volume_real_Ico, sub_zero]
  rw [h1, h4, h7]
  have hF : F d (x - y) = F d z := by
    unfold F; rw [hxy, g_add_int]
  rw [hF]
  exact overlap_value hz0 hz1

/-! ## Continuous bounds for the indicator -/

/-- A continuous function on the circle below (`s = 0`) or above (`s = 1`) the indicator of
`[0,d)`. -/
noncomputable def trap (d η s : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 (s + (d / 2 - circ (x - d / 2)) / η))

noncomputable def trapC (d η s : ℝ) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun x => ((max 0 (min 1 (s + (d / 2 - ‖x - ((d / 2 : ℝ) : AddCircle (1 : ℝ))‖) / η)) : ℝ) : ℂ),
    by fun_prop⟩

lemma trapC_coe (d η s x : ℝ) : trapC d η s (x : AddCircle (1 : ℝ)) = (trap d η s x : ℂ) := by
  have h : ‖(x : AddCircle (1 : ℝ)) - ((d / 2 : ℝ) : AddCircle (1 : ℝ))‖ = circ (x - d / 2) := by
    rw [← AddCircle.coe_sub, AddCircle.norm_eq]; simp [circ]
  simp only [trapC, ContinuousMap.coe_mk, h, trap]

lemma continuous_trap (d η s : ℝ) : Continuous (trap d η s) := by
  unfold trap
  have := continuous_circ
  fun_prop

lemma trap_periodic (d η s : ℝ) : Function.Periodic (trap d η s) 1 := fun x => by
  unfold trap
  have := circ_add_int (x - d / 2) 1
  rw [show x + 1 - d / 2 = x - d / 2 + ((1 : ℤ) : ℝ) by push_cast; ring, this]

lemma trap_nonneg (d η s x : ℝ) : 0 ≤ trap d η s x := le_max_left _ _
lemma trap_le_one (d η s x : ℝ) : trap d η s x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma circ_sandwich {d : ℝ} (hd0 : 0 < d) (_hd1 : d < 1) (x : ℝ) :
    (Int.fract x < d → circ (x - d / 2) ≤ d / 2) ∧
      (¬ Int.fract x < d → d / 2 ≤ circ (x - d / 2)) := by
  have hc : circ (x - d / 2) = circ (Int.fract x - d / 2) := by
    have := circ_add_int (Int.fract x - d / 2) ⌊x⌋
    rw [← this]; congr 1; linarith [Int.fract_add_floor x]
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [hc]
  constructor
  · intro h
    refine (circ_le _ 0).trans ?_
    rw [Int.cast_zero, sub_zero, abs_le]; constructor <;> linarith
  · intro h
    push Not at h
    set w := Int.fract x - d / 2 with hw
    rcases le_or_gt w (1 / 2) with h2 | h2
    · rw [circ_eq_abs (by rw [abs_of_nonneg (by linarith)]; exact h2),
        abs_of_nonneg (by linarith)]
      linarith
    · have h3 : circ w = circ (w - 1) := by
        have := circ_add_int (w - 1) 1; simpa using this
      rw [h3, circ_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith),
        abs_of_nonpos (by linarith)]
      linarith

lemma trap_low {d η : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hη : 0 < η) (x : ℝ) :
    trap d η 0 x ≤ ind d x := by
  unfold ind
  split_ifs with h
  · exact trap_le_one _ _ _ _
  · refine max_le le_rfl (le_trans (min_le_right _ _) ?_)
    rw [zero_add]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [(circ_sandwich hd0 hd1 x).2 h]) hη.le

lemma trap_high {d η : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hη : 0 < η) (x : ℝ) :
    ind d x ≤ trap d η 1 x := by
  unfold ind
  split_ifs with h
  · refine le_trans ?_ (le_max_right _ _)
    refine le_min le_rfl (le_add_of_nonneg_right ?_)
    exact div_nonneg (by linarith [(circ_sandwich hd0 hd1 x).1 h]) hη.le
  · exact trap_nonneg _ _ _ _

lemma integral_trap_gap {d η : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hη : 0 < η) (x : ℝ) :
    ∫ u in (0 : ℝ)..1, (trap d η 1 (u + x) - trap d η 0 (u + x)) ≤ 4 * η := by
  set w : ℝ → ℝ := fun v => trap d η 1 v - trap d η 0 v with hw
  have hwc : Continuous w := (continuous_trap _ _ _).sub (continuous_trap _ _ _)
  have hper : Function.Periodic w 1 := fun v => by
    simp only [hw, trap_periodic d η 1 v, trap_periodic d η 0 v]
  have h1 : ∫ u in (0 : ℝ)..1, w (u + x) = ∫ v in (d / 2 - 1 / 2)..(d / 2 + 1 / 2), w v := by
    rw [intervalIntegral.integral_comp_add_right w, zero_add, add_comm 1 x]
    have := hper.intervalIntegral_add_eq x (d / 2 - 1 / 2)
    rwa [show d / 2 - 1 / 2 + 1 = d / 2 + 1 / 2 by ring] at this
  change ∫ u in (0 : ℝ)..1, w (u + x) ≤ 4 * η
  rw [h1, intervalIntegral.integral_of_le (by linarith)]
  set μ := MeasureTheory.volume.restrict (Set.Ioc (d / 2 - 1 / 2) (d / 2 + 1 / 2)) with hμ
  set s := Set.Icc (-η) η with hs
  set s' := Set.Icc (d - η) (d + η) with hs'
  have hint : ∀ t : Set ℝ, MeasurableSet t →
      MeasureTheory.Integrable (t.indicator (1 : ℝ → ℝ)) μ := fun t ht =>
    (MeasureTheory.integrable_const (1 : ℝ)).indicator ht
  have hpt : ∀ v ∈ Set.Ioc (d / 2 - 1 / 2) (d / 2 + 1 / 2),
      w v ≤ s.indicator 1 v + s'.indicator 1 v := by
    intro v hv
    have hc : circ (v - d / 2) = |v - d / 2| :=
      circ_eq_abs (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    have h01 : w v ≤ 1 := by
      simp only [hw]; linarith [trap_le_one d η 1 v, trap_nonneg d η 0 v]
    have hi : ∀ t : Set ℝ, 0 ≤ t.indicator (1 : ℝ → ℝ) v := fun t =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hb : η ≤ |(|v - d / 2|) - d / 2|
    · have hz : w v ≤ 0 := by
        rcases le_abs.mp hb with h | h
        · have : (d / 2 - |v - d / 2|) / η ≤ -1 := by
            rw [div_le_iff₀ hη]; linarith
          have h2 : trap d η 1 v = 0 := by
            unfold trap; rw [hc]
            exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
          simp only [hw, h2]; linarith [trap_nonneg d η 0 v]
        · have : 1 ≤ (d / 2 - |v - d / 2|) / η := by
            rw [le_div_iff₀ hη]; linarith
          have h2 : trap d η 0 v = 1 := by
            unfold trap; rw [hc, zero_add, min_eq_left this, max_eq_right zero_le_one]
          simp only [hw, h2]; linarith [trap_le_one d η 1 v]
      linarith [hi s, hi s']
    · push Not at hb
      rw [abs_lt] at hb
      rcases le_or_gt 0 (v - d / 2) with h | h
      · rw [abs_of_nonneg h] at hb
        have : v ∈ s' := ⟨by linarith [hb.1], by linarith [hb.2]⟩
        rw [Set.indicator_of_mem this (1 : ℝ → ℝ)]; simp only [Pi.one_apply]; linarith [hi s]
      · rw [abs_of_neg h] at hb
        have : v ∈ s := ⟨by linarith [hb.2], by linarith [hb.1]⟩
        rw [Set.indicator_of_mem this (1 : ℝ → ℝ)]; simp only [Pi.one_apply]; linarith [hi s']
  have hvol : ∀ a b : ℝ, b - a = 2 * η → ∫ v, (Set.Icc a b).indicator (1 : ℝ → ℝ) v ∂μ ≤ 2 * η := by
    intro a b hab
    rw [MeasureTheory.integral_indicator_one measurableSet_Icc, hμ,
      MeasureTheory.measureReal_restrict_apply measurableSet_Icc]
    refine (MeasureTheory.measureReal_mono Set.inter_subset_left (by simp)).trans ?_
    rw [Real.volume_real_Icc, hab, max_eq_left (by linarith)]
  have h2 : ∫ v, w v ∂μ ≤ ∫ v, (s.indicator 1 v + s'.indicator (1 : ℝ → ℝ) v) ∂μ := by
    refine MeasureTheory.integral_mono_ae hwc.integrableOn_Ioc
      ((hint s measurableSet_Icc).add (hint s' measurableSet_Icc)) ?_
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc hpt
  rw [MeasureTheory.integral_add (hint s measurableSet_Icc) (hint s' measurableSet_Icc)] at h2
  have v1 : ∫ v, s.indicator (1 : ℝ → ℝ) v ∂μ ≤ 2 * η := hvol (-η) η (by ring)
  have v2 : ∫ v, s'.indicator (1 : ℝ → ℝ) v ∂μ ≤ 2 * η := hvol (d - η) (d + η) (by ring)
  linarith

/-! ## Proposition 2 -/

lemma defect_trap (α : ℝ) (p i j : ℕ) (d η s : ℝ) :
    defect α p i j (trapC d η s) (trapC d η s)
      = ((∑ t ∈ Finset.Icc 1 p,
          (trap d η s (phase α t i) * trap d η s (phase α t j)
            - ∫ u in (0 : ℝ)..1,
              trap d η s (u + phase α t i) * trap d η s (u + phase α t j)) : ℝ) : ℂ) := by
  unfold defect
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [trapC_coe]
  rw [Complex.ofReal_sub, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul, add_comm]

lemma estimate_fixed {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ i j : ℕ,
      |∑ t ∈ Finset.Icc 1 p, ind d (phase (α p) t i) * ind d (phase (α p) t j)
        - ∑ t ∈ Finset.Icc 1 p, F d (phase (α p) t i - phase (α p) t j)| ≤ ε * p := by
  set η := ε / 10 with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [negligible_all hα hirr (trapC d η 0) (trapC d η 0) η hη0,
    negligible_all hα hirr (trapC d η 1) (trapC d η 1) η hη0] with p h0 h1 i j
  have h0' := h0 i j
  have h1' := h1 i j
  rw [defect_trap, Complex.norm_real, Real.norm_eq_abs, abs_le, Finset.sum_sub_distrib] at h0' h1'
  set a := fun t => phase (α p) t i with ha
  set b := fun t => phase (α p) t j with hb
  have hgap : ∀ x : ℝ, IntervalIntegrable (fun u => trap d η 1 (u + x) - trap d η 0 (u + x))
      MeasureTheory.volume 0 1 := fun x =>
    (((continuous_trap _ _ _).comp (continuous_id.add continuous_const)).sub
      ((continuous_trap _ _ _).comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  have htt : ∀ s x y : ℝ, IntervalIntegrable (fun u => trap d η s (u + x) * trap d η s (u + y))
      MeasureTheory.volume 0 1 := fun s x y =>
    (((continuous_trap _ _ _).comp (continuous_id.add continuous_const)).mul
      ((continuous_trap _ _ _).comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  have hdiff : ∀ h l m n h' l' : ℝ, 0 ≤ l → l ≤ m → m ≤ h → h ≤ 1 → 0 ≤ l' → l' ≤ n → n ≤ h' →
      h' ≤ 1 → h * h' ≤ m * n + ((h - l) + (h' - l')) ∧
        m * n ≤ l * l' + ((h - l) + (h' - l')) := by
    intro h l m n h' l' a1 a2 a3 a4 a5 a6 a7 a8
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a8 (sub_nonneg.mpr a3),
        mul_le_mul_of_nonneg_left (show m ≤ 1 by linarith) (sub_nonneg.mpr a7)]
    · nlinarith [mul_le_mul_of_nonneg_right (show m - l ≤ h - l by linarith)
          (show 0 ≤ n by linarith),
        mul_le_mul_of_nonneg_left (show n - l' ≤ h' - l' by linarith) a1,
        mul_le_mul_of_nonneg_left (show n ≤ 1 by linarith) (show 0 ≤ h - l by linarith),
        mul_le_mul_of_nonneg_right (show l ≤ 1 by linarith) (show 0 ≤ h' - l' by linarith)]
  have hint : ∀ t : ℕ,
      (∫ u in (0 : ℝ)..1, trap d η 1 (u + a t) * trap d η 1 (u + b t))
          ≤ F d (a t - b t) + 8 * η ∧
      F d (a t - b t) - 8 * η
          ≤ ∫ u in (0 : ℝ)..1, trap d η 0 (u + a t) * trap d η 0 (u + b t) := by
    intro t
    have hg1 := integral_trap_gap hd0 hd1 hη0 (a t)
    have hg2 := integral_trap_gap hd0 hd1 hη0 (b t)
    have hF := overlap_eq hd0 hd1 (a t) (b t)
    have hi := integrable_ind_mul d (a t) (b t) 0 1
    have hsum := (hgap (a t)).add (hgap (b t))
    have hpt : ∀ u : ℝ,
        trap d η 1 (u + a t) * trap d η 1 (u + b t)
          ≤ ind d (u + a t) * ind d (u + b t)
            + ((trap d η 1 (u + a t) - trap d η 0 (u + a t))
              + (trap d η 1 (u + b t) - trap d η 0 (u + b t))) ∧
        ind d (u + a t) * ind d (u + b t)
          ≤ trap d η 0 (u + a t) * trap d η 0 (u + b t)
            + ((trap d η 1 (u + a t) - trap d η 0 (u + a t))
              + (trap d η 1 (u + b t) - trap d η 0 (u + b t))) := fun u =>
      hdiff _ _ _ _ _ _ (trap_nonneg _ _ _ _) (trap_low hd0 hd1 hη0 _) (trap_high hd0 hd1 hη0 _)
        (trap_le_one _ _ _ _) (trap_nonneg _ _ _ _) (trap_low hd0 hd1 hη0 _)
        (trap_high hd0 hd1 hη0 _) (trap_le_one _ _ _ _)
    have m1 := intervalIntegral.integral_mono_on zero_le_one (htt 1 (a t) (b t)) (hi.add hsum)
      fun u _ => (hpt u).1
    have m2 := intervalIntegral.integral_mono_on zero_le_one hi ((htt 0 (a t) (b t)).add hsum)
      fun u _ => (hpt u).2
    rw [intervalIntegral.integral_add hi hsum,
      intervalIntegral.integral_add (hgap _) (hgap _)] at m1
    rw [intervalIntegral.integral_add (htt 0 _ _) hsum,
      intervalIntegral.integral_add (hgap _) (hgap _)] at m2
    constructor <;> linarith
  have hsand : ∑ t ∈ Finset.Icc 1 p, trap d η 0 (a t) * trap d η 0 (b t)
        ≤ ∑ t ∈ Finset.Icc 1 p, ind d (a t) * ind d (b t) ∧
      ∑ t ∈ Finset.Icc 1 p, ind d (a t) * ind d (b t)
        ≤ ∑ t ∈ Finset.Icc 1 p, trap d η 1 (a t) * trap d η 1 (b t) := by
    constructor <;> refine Finset.sum_le_sum fun t _ => ?_
    · exact mul_le_mul (trap_low hd0 hd1 hη0 _) (trap_low hd0 hd1 hη0 _) (trap_nonneg _ _ _ _)
        (ind_nonneg _ _)
    · exact mul_le_mul (trap_high hd0 hd1 hη0 _) (trap_high hd0 hd1 hη0 _) (ind_nonneg _ _)
        (trap_nonneg _ _ _ _)
  have U := Finset.sum_le_sum (s := Finset.Icc 1 p) fun t _ => (hint t).1
  have L := Finset.sum_le_sum (s := Finset.Icc 1 p) fun t _ => (hint t).2
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul] at U
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul] at L
  have he : ε * (p : ℝ) = 10 * (η * p) := by rw [hη]; ring
  have hp0 : 0 ≤ η * (p : ℝ) := by positivity
  change |∑ t ∈ Finset.Icc 1 p, ind d (a t) * ind d (b t)
    - ∑ t ∈ Finset.Icc 1 p, F d (a t - b t)| ≤ ε * p
  rw [abs_le]
  constructor <;> nlinarith [hsand.1, hsand.2, h0'.1, h1'.2]

lemma F_mono_lip {d d' : ℝ} (h : d ≤ d') (y : ℝ) :
    F d y ≤ F d' y ∧ F d' y ≤ F d y + 2 * (d' - d) := by
  have hc := circ_nonneg y
  have low : ∀ x : ℝ, x ≤ 1 / 2 → F x y = max (x - circ y) 0 := by
    intro x hx
    unfold F g; rw [min_eq_left (by linarith)]; ring
  have high : ∀ x : ℝ, 1 / 2 ≤ x → F x y = max (1 - x - circ y) 0 + 2 * x - 1 := by
    intro x hx
    unfold F g; rw [min_eq_right (by linarith)]; ring
  have A : ∀ a b : ℝ, a ≤ b → b ≤ 1 / 2 → F a y ≤ F b y ∧ F b y ≤ F a y + 2 * (b - a) := by
    intro a b hab hb
    rw [low a (by linarith), low b hb]
    refine ⟨max_le_max (by linarith) le_rfl, ?_⟩
    refine max_le ?_ (add_nonneg (le_max_right _ _) (by linarith))
    linarith [le_max_left (a - circ y) 0]
  have B : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → F a y ≤ F b y ∧ F b y ≤ F a y + 2 * (b - a) := by
    intro a b ha hab
    rw [high a ha, high b (by linarith)]
    have h1 : max (1 - a - circ y) 0 ≤ max (1 - b - circ y) 0 + (b - a) :=
      max_le (by linarith [le_max_left (1 - b - circ y) 0])
        (add_nonneg (le_max_right _ _) (by linarith))
    have h2 : max (1 - b - circ y) 0 ≤ max (1 - a - circ y) 0 :=
      max_le_max (by linarith) le_rfl
    constructor <;> linarith
  rcases le_total d' (1 / 2) with h1 | h1
  · exact A d d' h h1
  rcases le_total (1 / 2) d with h2 | h2
  · exact B d d' h2 h
  have a := A d (1 / 2) h2 le_rfl
  have b := B (1 / 2) d' le_rfl h1
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The simultaneous count as a sum of indicators. -/
lemma ncard_simultaneous (α d : ℝ) (p i j : ℕ) :
    ((simultaneous α d p i j).ncard : ℝ)
      = ∑ t ∈ Finset.Icc 1 p, ind d (phase α t i) * ind d (phase α t j) := by
  classical
  have h : simultaneous α d p i j
      = ((Finset.Icc 1 p).filter
          fun t => BelowThreshold α d t i ∧ BelowThreshold α d t j : Set ℕ) := by
    ext t; simp [simultaneous]
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold ind phase BelowThreshold
  split_ifs with h1 h2 h3 <;> simp_all

lemma phase_sub (α : ℝ) (t i j : ℕ) :
    phase α t i - phase α t j = 2 * α * ((j : ℝ) - i) * ((t : ℝ) - ((i : ℝ) + j) / 2) := by
  unfold phase; ring

/-- **Proposition 2**, formula (4): uniformly in the vertices and in the threshold,
the simultaneous count is `∑ t, F_d(2 α_p (j - i) (t - (i+j)/2)) + o(p)`. -/
theorem simultaneous_estimate {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ℕ,
      |((simultaneous (α p) d p i j).ncard : ℝ)
        - ∑ t ∈ Finset.Icc 1 p,
          F d (2 * α p * ((j : ℝ) - i) * ((t : ℝ) - ((i : ℝ) + j) / 2))| ≤ ε * p := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hgrid : ∀ᶠ p : ℕ in atTop, ∀ k ∈ Finset.range (M + 1), ∀ i j : ℕ,
      |∑ t ∈ Finset.Icc 1 p, ind (k / M) (phase (α p) t i) * ind (k / M) (phase (α p) t j)
        - ∑ t ∈ Finset.Icc 1 p, F (k / M) (phase (α p) t i - phase (α p) t j)|
        ≤ ε / 2 * p := by
    rw [eventually_all_finset]
    intro k hk
    rw [Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · refine Eventually.of_forall fun p i j => ?_
      have hi : ∀ x, ind 0 x = 0 := fun x => by
        unfold ind; rw [ite_eq_right (not_lt.mpr (Int.fract_nonneg x))]
      have hF : ∀ y, F 0 y = 0 := fun y => by
        unfold F g
        rw [min_eq_left (by norm_num), max_eq_right (by linarith [circ_nonneg y])]; ring
      simp [h0, hi, hF]; positivity
    rcases lt_or_eq_of_le (show k ≤ M by omega) with h1 | h1
    · refine estimate_fixed hα hirr (div_pos (by exact_mod_cast h0) hM0) ?_ (half_pos hε)
      rw [div_lt_one hM0]; exact_mod_cast h1
    · refine Eventually.of_forall fun p i j => ?_
      have hk1 : (k : ℝ) / M = 1 := by rw [h1]; exact div_self hM0.ne'
      have hi : ∀ x, ind 1 x = 1 := fun x => by unfold ind; rw [ite_eq_left (Int.fract_lt_one x)]
      have hF : ∀ y, F 1 y = 1 := fun y => by
        unfold F g
        rw [min_eq_right (by norm_num), max_eq_right (by linarith [circ_nonneg y])]; ring
      simp [hk1, hi, hF]; positivity
  filter_upwards [hgrid] with p hp d hd i j
  simp_rw [← phase_sub]
  rw [ncard_simultaneous]
  obtain ⟨hd0, hd1⟩ := hd
  set k := ⌊d * M⌋₊ with hk
  set k' := ⌈d * M⌉₊ with hk'
  have hkd : (k : ℝ) / M ≤ d := by
    rw [div_le_iff₀ hM0]; exact Nat.floor_le (by positivity)
  have hdk : d ≤ (k' : ℝ) / M := by
    rw [le_div_iff₀ hM0]; exact Nat.le_ceil _
  have hk'M : k' ≤ M := Nat.ceil_le.mpr (by nlinarith)
  have hkM : k ≤ M := (Nat.floor_le_ceil _).trans hk'M
  have hgap : (k' : ℝ) / M - k / M ≤ 1 / M := by
    rw [div_sub_div_same, div_le_div_iff_of_pos_right hM0]
    have : k' ≤ k + 1 := Nat.ceil_le_floor_add_one _
    have : (k' : ℝ) ≤ k + 1 := by exact_mod_cast this
    linarith
  have h1 := hp k (Finset.mem_range.mpr (by omega)) i j
  have h2 := hp k' (Finset.mem_range.mpr (by omega)) i j
  rw [abs_le] at h1 h2
  have mono : ∀ a b : ℝ, a ≤ b → ∀ x, ind a x ≤ ind b x := by
    intro a b hab x
    unfold ind
    split_ifs with c1 c2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le c1 hab) c2
    · exact zero_le_one
    · exact le_rfl
  have S1 : ∀ a b : ℝ, a ≤ b →
      ∑ t ∈ Finset.Icc 1 p, ind a (phase (α p) t i) * ind a (phase (α p) t j)
        ≤ ∑ t ∈ Finset.Icc 1 p, ind b (phase (α p) t i) * ind b (phase (α p) t j) :=
    fun a b hab => Finset.sum_le_sum fun t _ =>
      mul_le_mul (mono a b hab _) (mono a b hab _) (ind_nonneg _ _) (ind_nonneg _ _)
  have S2 : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 / M →
      ∑ t ∈ Finset.Icc 1 p, F b (phase (α p) t i - phase (α p) t j)
        ≤ ∑ t ∈ Finset.Icc 1 p, F a (phase (α p) t i - phase (α p) t j) + ε / 2 * p := by
    intro a b hab hb
    have : ∀ t ∈ Finset.Icc 1 p, F b (phase (α p) t i - phase (α p) t j)
        ≤ F a (phase (α p) t i - phase (α p) t j) + ε / 2 := by
      intro t _
      refine (F_mono_lip hab _).2.trans ?_
      have h4 : 1 / (M : ℝ) ≤ ε / 4 := by
        rw [div_le_iff₀ hM0]
        rw [div_lt_iff₀ hε] at hM
        linarith
      linarith
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    simp [mul_comm]
  have F1 : ∀ a b : ℝ, a ≤ b →
      ∑ t ∈ Finset.Icc 1 p, F a (phase (α p) t i - phase (α p) t j)
        ≤ ∑ t ∈ Finset.Icc 1 p, F b (phase (α p) t i - phase (α p) t j) :=
    fun a b hab => Finset.sum_le_sum fun t _ => (F_mono_lip hab _).1
  have gap1 : d - k / M ≤ 1 / M := by linarith
  have gap2 : (k' : ℝ) / M - d ≤ 1 / M := by linarith
  have a1 := S1 _ _ hkd
  have a2 := S1 _ _ hdk
  have b1 := S2 _ _ hkd gap1
  have b2 := S2 _ _ hdk gap2
  have c1 := F1 _ _ hkd
  have c2 := F1 _ _ hdk
  rw [abs_le]
  constructor <;> linarith [h1.1, h2.2]

/-! ## The three counts -/

lemma codegree_bounds (α d : ℝ) (p i j : ℕ) :
    codegree α d p i j ≤ (simultaneous α d p i j).ncard ∧
      (simultaneous α d p i j).ncard ≤ codegree α d p i j + 2 ∧
      codegree α d p i j ≤ shortPaths α d p i j ∧
      shortPaths α d p i j ≤ codegree α d p i j + 1 := by
  have hfin : (simultaneous α d p i j).Finite :=
    (Set.finite_Icc 1 p).subset fun t ht => ht.1
  refine ⟨Set.ncard_le_ncard Set.sdiff_subset hfin, ?_, Nat.le_add_right _ _, ?_⟩
  · have h := Set.ncard_le_ncard_sdiff_add_ncard (simultaneous α d p i j) {i, j}
      (Set.toFinite _)
    have h2 : ({i, j} : Set ℕ).ncard ≤ 2 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      simp
    exact h.trans (Nat.add_le_add_left h2 _)
  · unfold shortPaths; split_ifs <;> omega

lemma abs_counts (α d : ℝ) (p i j : ℕ) :
    |(codegree α d p i j : ℝ) - (simultaneous α d p i j).ncard| ≤ 2 ∧
      |(shortPaths α d p i j : ℝ) - (simultaneous α d p i j).ncard| ≤ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := codegree_bounds α d p i j
  have h1' : (codegree α d p i j : ℝ) ≤ (simultaneous α d p i j).ncard := by exact_mod_cast h1
  have h2' : ((simultaneous α d p i j).ncard : ℝ) ≤ codegree α d p i j + 2 := by
    exact_mod_cast h2
  have h3' : (codegree α d p i j : ℝ) ≤ shortPaths α d p i j := by exact_mod_cast h3
  have h4' : (shortPaths α d p i j : ℝ) ≤ codegree α d p i j + 1 := by exact_mod_cast h4
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma eventually_two_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ in atTop, 2 ≤ ε * p := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / ε)] with p hp
  rw [div_le_iff₀ hε] at hp; linarith

/-- Proposition 2 for the common neighbor count. -/
theorem codegree_estimate {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ℕ,
      |(codegree (α p) d p i j : ℝ)
        - ∑ t ∈ Finset.Icc 1 p,
          F d (2 * α p * ((j : ℝ) - i) * ((t : ℝ) - ((i : ℝ) + j) / 2))| ≤ ε * p := by
  filter_upwards [simultaneous_estimate hα hirr (half_pos hε), eventually_two_le (half_pos hε)]
    with p hp h2 d hd i j
  have h := abs_sub_le (codegree (α p) d p i j : ℝ) ((simultaneous (α p) d p i j).ncard : ℝ)
    (∑ t ∈ Finset.Icc 1 p, F d (2 * α p * ((j : ℝ) - i) * ((t : ℝ) - ((i : ℝ) + j) / 2)))
  linarith [(abs_counts (α p) d p i j).1, hp d hd i j]

open scoped Classical in
/-- The count of Remark 2 is `C_p(i,j) + 2 a_ij`: it includes both endpoints of an edge and neither
endpoint of a non-edge. -/
theorem ncard_simultaneous_eq {α d : ℝ} (hd : 0 < d) {p i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ p) :
    (simultaneous α d p i j).ncard
      = codegree α d p i j + if BelowThreshold α d i j then 2 else 0 := by
  have hself : ∀ a, BelowThreshold α d a a := fun a => by
    unfold BelowThreshold; simpa using hd
  have hsymm : BelowThreshold α d j i ↔ BelowThreshold α d i j := by
    unfold BelowThreshold
    rw [show ((j : ℝ) - i) ^ 2 = ((i : ℝ) - j) ^ 2 by ring]
  have hfin : (simultaneous α d p i j).Finite :=
    (Set.finite_Icc 1 p).subset fun t ht => ht.1
  unfold codegree
  split_ifs with h
  · have hsub : ({i, j} : Set ℕ) ⊆ simultaneous α d p i j := by
      rintro t (rfl | rfl)
      · exact ⟨⟨hi, by omega⟩, hself _, h⟩
      · exact ⟨⟨by omega, hj⟩, hsymm.mpr h, hself _⟩
    have := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
    rw [Set.ncard_pair hij.ne] at this
    omega
  · have : simultaneous α d p i j \ {i, j} = simultaneous α d p i j := by
      refine sdiff_eq_left.mpr (Set.disjoint_right.mpr ?_)
      rintro t (rfl | rfl) ht
      · exact h ht.2.2
      · exact h (hsymm.mp ht.2.1)
    rw [this, add_zero]

/-- The degree of the vertex `i` in the graph of order `p` (see `ncard_neighborSet`). -/
noncomputable def degree (α d : ℝ) (p i : ℕ) : ℕ := (simultaneous α d p i i \ {i}).ncard

/-- Proposition 2 for the degrees: `deg(i) = dp + o(p)`. -/
theorem degree_estimate {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ,
      |(degree (α p) d p i : ℝ) - d * p| ≤ ε * p := by
  filter_upwards [simultaneous_estimate hα hirr (half_pos hε), eventually_two_le (half_pos hε)]
    with p hp h2 d hd i
  have h := hp d hd i i
  simp only [sub_self, mul_zero, zero_mul, F_zero_arg hd.1 hd.2, Finset.sum_const, Nat.card_Icc,
    add_tsub_cancel_right, nsmul_eq_mul] at h
  have hfin : (simultaneous (α p) d p i i).Finite :=
    (Set.finite_Icc 1 p).subset fun t ht => ht.1
  have h3 : degree (α p) d p i ≤ (simultaneous (α p) d p i i).ncard :=
    Set.ncard_le_ncard Set.sdiff_subset hfin
  have h4 : (simultaneous (α p) d p i i).ncard ≤ degree (α p) d p i + 1 := by
    have := Set.ncard_le_ncard_sdiff_add_ncard (simultaneous (α p) d p i i) {i} (Set.toFinite _)
    simpa [degree] using this
  have h3' : (degree (α p) d p i : ℝ) ≤ (simultaneous (α p) d p i i).ncard := by exact_mod_cast h3
  have h4' : ((simultaneous (α p) d p i i).ncard : ℝ) ≤ degree (α p) d p i + 1 := by
    exact_mod_cast h4
  rw [abs_le] at h ⊢
  rw [mul_comm d]
  constructor <;> linarith [h.1, h.2]

/-! ## The integrals of `g_d` -/

lemma integral_max_sub {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) :
    ∫ y in (0 : ℝ)..b, max (r - y) 0 = r * min r b - min r b ^ 2 / 2 := by
  have hc : Continuous fun y : ℝ => max (r - y) 0 := by fun_prop
  have h1 : ∫ y in (0 : ℝ)..(min r b), max (r - y) 0 = r * min r b - min r b ^ 2 / 2 := by
    have : Set.EqOn (fun y : ℝ => max (r - y) 0) (fun y => r - y) (Set.uIcc 0 (min r b)) := by
      intro y hy
      rw [Set.uIcc_of_le (le_min hr hb)] at hy
      exact max_eq_left (by linarith [hy.2, min_le_left r b])
    rw [intervalIntegral.integral_congr this,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
    simp
    ring
  have h2 : ∫ y in (min r b)..b, max (r - y) 0 = 0 := by
    rcases le_or_gt b r with hbr | hbr
    · rw [min_eq_right hbr, intervalIntegral.integral_same]
    have : Set.EqOn (fun y : ℝ => max (r - y) 0) (fun _ => 0) (Set.uIcc (min r b) b) := by
      intro y hy
      rw [Set.uIcc_of_le (min_le_right r b)] at hy
      refine max_eq_right ?_
      rw [min_eq_left hbr.le] at hy; linarith [hy.1]
    rw [intervalIntegral.integral_congr this]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (min r b))
    (hc.intervalIntegrable _ b), h1, h2, add_zero]

lemma integral_g_symm (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    ∫ y in (-b)..b, g d y =
      2 * (min d (1 - d) * min (min d (1 - d)) b - min (min d (1 - d)) b ^ 2 / 2)
        - 2 * b * min d (1 - d) ^ 2 := by
  set r := min d (1 - d) with hr
  have hr0 : 0 ≤ r := le_min hd0 (by linarith)
  have hc := continuous_g d
  have h1 : ∫ y in (-b)..0, g d y = ∫ y in (0 : ℝ)..b, g d y := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := b) (g d)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun y _ => by simp only [g, circ_neg]
  have h2 : ∫ y in (0 : ℝ)..b, g d y
      = ∫ y in (0 : ℝ)..b, (max (r - y) 0 - r ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hb] at hy
    have : circ y = y := by
      rw [circ_eq_abs (by rw [abs_of_nonneg hy.1]; linarith [hy.2]), abs_of_nonneg hy.1]
    simp only [g, this, ← hr]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-b) 0)
    (hc.intervalIntegrable 0 b), h1, h2,
    intervalIntegral.integral_sub
      ((show Continuous fun y : ℝ => max (r - y) 0 by fun_prop).intervalIntegrable _ _)
      intervalIntegrable_const, integral_max_sub hr0 hb]
  simp; ring

/-- `∫_𝕋 g_d = 0`: every full period of `g_d` integrates to zero. -/
theorem integral_g {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (a : ℝ) :
    ∫ y in a..a + 1, g d y = 0 := by
  rw [(g_periodic d).intervalIntegral_add_eq a (-(1 / 2)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    integral_g_symm d hd0 hd1 (by norm_num) le_rfl]
  have : min (min d (1 - d)) (1 / 2) = min d (1 - d) := by
    refine min_eq_left ?_
    rcases le_total d (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  rw [this]; ring

lemma integral_g_quarter {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∫ y in (-(1 / 4 : ℝ))..(1 / 4), g d y = halfPeriodBias d := by
  rw [integral_g_symm d hd0 hd1 (by norm_num) (by norm_num)]
  unfold halfPeriodBias
  simp only []
  split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (le_of_lt (not_le.mp h))]; ring

/-- `A(d) ≥ r²/4`. -/
lemma halfPeriodBias_ge {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    min d (1 - d) ^ 2 / 4 ≤ halfPeriodBias d := by
  unfold halfPeriodBias
  simp only []
  have h0 : 0 ≤ min d (1 - d) := le_min hd0 (by linarith)
  have h1 : min d (1 - d) ≤ 1 / 2 := by
    rcases le_total d (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  split_ifs with h
  · nlinarith
  · push Not at h
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 6 * min d (1 - d) - 1 by linarith)
      (show (0 : ℝ) ≤ 1 - 2 * min d (1 - d) by linarith)]

theorem halfPeriodBias_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) : 0 < halfPeriodBias d := by
  have h : 0 < min d (1 - d) := lt_min hd0 (by linarith)
  exact lt_of_lt_of_le (by positivity) (halfPeriodBias_ge hd0.le hd1.le)

/-- The four limiting integrals of the table in Section 3. -/
lemma integral_table {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (∫ y in (0 - (3 / 2 : ℝ) / 2)..(0 + (3 / 2) / 2), g d y) = -halfPeriodBias d ∧
    (∫ y in (0 - (5 / 2 : ℝ) / 2)..(0 + (5 / 2) / 2), g d y) = halfPeriodBias d ∧
    (∫ y in (1 / 2 - (3 / 2 : ℝ) / 2)..(1 / 2 + (3 / 2) / 2), g d y) = halfPeriodBias d ∧
    (∫ y in (1 / 2 - (5 / 2 : ℝ) / 2)..(1 / 2 + (5 / 2) / 2), g d y) = -halfPeriodBias d := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (g d) MeasureTheory.volume a b :=
    fun a b => (continuous_g d).intervalIntegrable a b
  have split : ∀ a b c : ℝ, ∫ y in a..c, g d y = (∫ y in a..b, g d y) + ∫ y in b..c, g d y :=
    fun a b c => (intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)).symm
  have per : ∀ a b : ℝ, b = a + 1 → ∫ y in a..b, g d y = 0 := by
    intro a b h; rw [h]; exact integral_g hd0 hd1 a
  have shift : ∀ (n : ℤ) (a b : ℝ),
      ∫ y in (a + n)..(b + n), g d y = ∫ y in a..b, g d y := by
    intro n a b
    rw [← intervalIntegral.integral_comp_add_right (g d)]
    exact intervalIntegral.integral_congr fun y _ => g_add_int d y n
  have hq := integral_g_quarter hd0 hd1
  have hneg : ∫ y in (1 / 4 : ℝ)..(3 / 4), g d y = -halfPeriodBias d := by
    have h := per (-(1 / 4)) (3 / 4) (by norm_num)
    rw [split _ (1 / 4), hq] at h
    linarith
  have hpos : ∫ y in (3 / 4 : ℝ)..(5 / 4), g d y = halfPeriodBias d := by
    have h := shift 1 (-(1 / 4)) (1 / 4)
    rw [hq] at h
    rw [← h]; congr 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [split _ (1 / 4), per _ (1 / 4) (by norm_num), zero_add, ← hneg]
    congr 1; norm_num
  · rw [split _ (-(1 / 4)), per _ (-(1 / 4)) (by norm_num), zero_add, split _ (1 / 4), hq,
      per (1 / 4) _ (by norm_num), add_zero]
  · rw [split _ (3 / 4), per _ (3 / 4) (by norm_num), zero_add, ← hpos]
    congr 1; norm_num
  · rw [split _ (5 / 4), split (1 / 2 - (5 / 2) / 2) (1 / 4), per (1 / 2 - (5 / 2) / 2) (1 / 4)
      (by norm_num), per (1 / 4) (5 / 4) (by norm_num), zero_add, zero_add]
    have h := shift 1 (1 / 4) (3 / 4)
    rw [hneg] at h
    rw [← h]; congr 1 <;> norm_num

/-! ## Riemann sums -/

lemma riemann_bound {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x - y|) {p : ℕ} (hp : 0 < p) :
    |(∑ t ∈ Finset.Icc 1 p, f (t / p)) / p - ∫ x in (0 : ℝ)..1, f x| ≤ L / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set a : ℕ → ℝ := fun k => (k : ℝ) / p with ha
  have hsum : ∑ k ∈ Finset.range p, ∫ x in (a k)..(a (k + 1)), f x = ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      fun k _ => hf.intervalIntegrable _ _]
    simp [ha, div_self hp'.ne']
  have hstep : ∀ k : ℕ, a (k + 1) - a k = 1 / p := fun k => by
    simp only [ha]; push_cast; ring
  have hone : ∀ k ∈ Finset.range p,
      |f (a (k + 1)) / p - ∫ x in (a k)..(a (k + 1)), f x| ≤ L / p / p := by
    intro k _
    have hle : a k ≤ a (k + 1) := by
      have := hstep k; have : (0 : ℝ) < 1 / p := by positivity
      linarith
    have h1 : f (a (k + 1)) / p = ∫ _ in (a k)..(a (k + 1)), f (a (k + 1)) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul]; ring
    rw [h1, ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L / p) fun x hx => ?_).trans ?_
    · rw [Set.uIoc_of_le hle] at hx
      rw [Real.norm_eq_abs]
      refine (hlip _ _).trans ?_
      have h2 : |a (k + 1) - x| ≤ 1 / p := by
        rw [abs_of_nonneg (by linarith [hx.2])]
        have := hstep k; linarith [hx.1]
      exact (mul_le_mul_of_nonneg_left h2 hL).trans (le_of_eq (by ring))
    · rw [hstep, abs_of_pos (by positivity)]
      exact le_of_eq (by ring)
  have h3 : (∑ t ∈ Finset.Icc 1 p, f (t / p)) / p = ∑ k ∈ Finset.range p, f (a (k + 1)) / p := by
    rw [sum_Icc_eq_range, Finset.sum_div]
  rw [h3, ← hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hone).trans (le_of_eq ?_))
  simp; field_simp

/-! ## Section 3: two orders for the same vertex difference -/

/-- Infinitely many `q` admit `a` with `0 < |2αq - a| < 1/q`. -/
lemma good_q {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ q ≥ N, ∃ a : ℤ, 2 * α * q - a ≠ 0 ∧ |2 * α * q - a| * q < 1 := by
  have h2 : Irrational (2 * α) := by simpa using hα.natCast_mul two_ne_zero
  have hpos : ∀ q : ℕ, q ≠ 0 → 0 < circ (q * (2 * α)) := fun q hq => by
    have := circ_pos_of_irrational h2 (n := (q : ℤ)) (by exact_mod_cast hq)
    simpa using this
  have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ q < N, q ≠ 0 → δ ≤ circ (q * (2 * α)) := by
    have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Finset.range N, q ≠ 0 → δ ≤ circ (q * (2 * α)) := by
      rw [eventually_all_finset]
      intro q _
      by_cases hq : q = 0
      · exact Eventually.of_forall fun _ h => absurd hq h
      filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (hpos q hq))] with δ hδ _ using hδ
    obtain ⟨δ, h, h0⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, h0, fun q hq => h q (Finset.mem_range.mpr hq)⟩
  obtain ⟨δ, hδ, hδ'⟩ := hmin
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / δ)
  have hQ0 : 0 < Q := by
    have : (0 : ℝ) < Q := lt_trans (by positivity) hQ
    exact_mod_cast this
  obtain ⟨q, hq0, hqQ, hq⟩ := Real.exists_nat_abs_mul_sub_round_le (2 * α) hQ0
  have hsmall : circ (q * (2 * α)) ≤ 1 / (Q + 1) := hq
  have hqN : N ≤ q := by
    by_contra h
    have h1 := (hδ' q (by omega) (by omega)).trans hsmall
    rw [div_lt_iff₀ hδ] at hQ
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have heq : 2 * α * q - (round (q * (2 * α)) : ℝ) = q * (2 * α) - round (q * (2 * α)) := by ring
  refine ⟨q, hqN, round (q * (2 * α)), ?_, ?_⟩
  · rw [heq]
    exact abs_pos.mp (hpos q (by omega))
  · rw [heq]
    have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
    have hqQ' : (q : ℝ) < Q + 1 := by exact_mod_cast Nat.lt_succ_of_le hqQ
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq hq0'.le) ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    exact hqQ'

/-- A subsequence on which the sign of `2αq - a` and the parity of `aq` are constant. -/
lemma good_sequence {α : ℝ} (hα : Irrational α) :
    ∃ σ b : ℝ, (σ = 1 ∨ σ = -1) ∧ (b = 0 ∨ b = 1 / 2) ∧
      ∃ (q : ℕ → ℕ) (a : ℕ → ℤ), StrictMono q ∧ (∀ n, 1 ≤ q n) ∧
        (∀ n, 0 < |2 * α * q n - a n|) ∧ (∀ n, |2 * α * q n - a n| * q n < 1) ∧
        (∀ n, 2 * α * q n - a n = σ * |2 * α * q n - a n|) ∧
        (∀ n, ∃ z : ℤ, -((a n : ℝ) * q n) / 2 = b + z) := by
  let P : Bool → Bool → ℕ → Prop := fun s r q =>
    1 ≤ q ∧ ∃ a : ℤ, 2 * α * q - a ≠ 0 ∧ |2 * α * q - a| * q < 1 ∧
      (s = true ↔ 0 < 2 * α * q - a) ∧ (r = true ↔ Even (a * q))
  have hfreq : ∃ᶠ q in atTop, ∃ s r, P s r q := by
    rw [frequently_atTop]
    intro N
    obtain ⟨q, hq, a, h1, h2⟩ := good_q hα (max N 1)
    classical
    exact ⟨q, le_trans (le_max_left _ _) hq, decide (0 < 2 * α * q - a), decide (Even (a * q)),
      le_trans (le_max_right _ _) hq, a, h1, h2, decide_eq_true_iff, decide_eq_true_iff⟩
  have : ∃ s r, ∃ᶠ q in atTop, P s r q := by
    by_contra h
    push Not at h
    have : ∀ᶠ q in atTop, ∀ s r, ¬ P s r q := by
      rw [eventually_all]; intro s
      rw [eventually_all]; intro r
      exact h s r
    obtain ⟨q, ⟨s, r, h1⟩, h2⟩ := (hfreq.and_eventually this).exists
    exact h2 s r h1
  obtain ⟨s, r, h⟩ := this
  obtain ⟨q, hmono, hq⟩ := extraction_of_frequently_atTop h
  choose hq1 a ha1 ha2 hs hr using hq
  refine ⟨if s then 1 else -1, if r then 0 else 1 / 2, by cases s <;> simp,
    by cases r <;> simp, q, a, hmono, hq1, fun n => abs_pos.mpr (ha1 n), ha2, ?_, ?_⟩
  · intro n
    cases s
    · have : ¬ 0 < 2 * α * q n - a n := fun h => by simpa using (hs n).mpr h
      rw [abs_of_nonpos (not_lt.mp this)]; simp
    · have := (hs n).mp rfl
      rw [abs_of_pos this]; simp
  · intro n
    cases r
    · have : Odd (a n * q n) := by
        rw [← Int.not_even_iff_odd]
        exact fun h => by simpa using (hr n).mpr h
      obtain ⟨m, hm⟩ := this
      refine ⟨-m - 1, ?_⟩
      have : (a n : ℝ) * q n = 2 * m + 1 := by exact_mod_cast hm
      simp [this]; ring
    · obtain ⟨m, hm⟩ := (hr n).mp rfl
      refine ⟨-m, ?_⟩
      have : (a n : ℝ) * q n = m + m := by exact_mod_cast hm
      simp [this]

/-- A sequence of admissible pairs along which the three counts divided by `p` tend to `L`. -/
def Witness (α d c L : ℝ) : Prop :=
  ∃ k i j : ℕ → ℕ, Tendsto k atTop atTop ∧
    (∀ n, k n < ⌊c * k n⌋₊ ∧ 1 ≤ i n ∧ i n < j n ∧ j n ≤ ⌊c * k n⌋₊) ∧
    Tendsto (fun n => ((simultaneous α d ⌊c * k n⌋₊ (i n) (j n)).ncard : ℝ) / ⌊c * k n⌋₊)
      atTop (𝓝 L) ∧
    Tendsto (fun n => (codegree α d ⌊c * k n⌋₊ (i n) (j n) : ℝ) / ⌊c * k n⌋₊) atTop (𝓝 L) ∧
    Tendsto (fun n => (shortPaths α d ⌊c * k n⌋₊ (i n) (j n) : ℝ) / ⌊c * k n⌋₊) atTop (𝓝 L)

lemma witness_of_sequence {α d c σ b S : ℝ} (hα : Irrational α) (hd0 : 0 < d) (hd1 : d < 1)
    (hc : 1 < c) (hσ : σ = 1 ∨ σ = -1) (hS : 1 < S)
    {q : ℕ → ℕ} {a : ℕ → ℤ} (hmono : StrictMono q) (hq1 : ∀ n, 1 ≤ q n)
    (he0 : ∀ n, 0 < |2 * α * q n - a n|) (heq : ∀ n, |2 * α * q n - a n| * q n < 1)
    (hsign : ∀ n, 2 * α * q n - a n = σ * |2 * α * q n - a n|)
    (hpar : ∀ n, ∃ z : ℤ, -((a n : ℝ) * q n) / 2 = b + z) :
    Witness α d c (d ^ 2 + (∫ y in (b - S / 2)..(b + S / 2), g d y) / S) := by
  set ee : ℕ → ℝ := fun n => 2 * α * q n - a n with hee
  have hS0 : 0 < S := by linarith
  have hc0 : 0 < c := by linarith
  have hqinf : Tendsto (fun n => (q n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have habs : Tendsto (fun n => |ee n|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hqinf.inv_tendsto_atTop
    have hq : (0 : ℝ) < q n := by exact_mod_cast hq1 n
    change |ee n| ≤ (q n : ℝ)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ hq]
    exact (heq n).le
  have hinv : Tendsto (fun n => |ee n|⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨habs, Eventually.of_forall he0⟩).inv_tendsto_nhdsGT_zero
  set k : ℕ → ℕ := fun n => ⌊S / (c * |ee n|)⌋₊ with hk
  set p : ℕ → ℕ := fun n => ⌊c * k n⌋₊ with hp
  set i : ℕ → ℕ := fun n => (p n + 1 - q n) / 2 with hi
  set j : ℕ → ℕ := fun n => i n + q n with hj
  have hkinf : Tendsto k atTop atTop := by
    have h1 : Tendsto (fun n => S / (c * |ee n|)) atTop atTop := by
      have := hinv.const_mul_atTop (show 0 < S / c by positivity)
      refine this.congr fun n => ?_
      rw [div_mul_eq_div_div, div_eq_mul_inv (S / c)]
    exact tendsto_nat_floor_atTop.comp h1
  have hpbounds : ∀ n, (p n : ℝ) ≤ S / |ee n| ∧ S / |ee n| - (c + 1) < p n := by
    intro n
    have h0 : 0 < |ee n| := he0 n
    have hk1 : (k n : ℝ) ≤ S / (c * |ee n|) := Nat.floor_le (div_nonneg hS0.le (by positivity))
    have hk2 : S / (c * |ee n|) < k n + 1 := Nat.lt_floor_add_one _
    have hp1 : (p n : ℝ) ≤ c * k n := Nat.floor_le (by positivity)
    have hp2 : c * k n < p n + 1 := Nat.lt_floor_add_one _
    have hid : c * (S / (c * |ee n|)) = S / |ee n| := by
      rw [div_mul_eq_div_div_swap]; exact mul_div_cancel₀ _ hc0.ne'
    have m1 := mul_le_mul_of_nonneg_left hk1 hc0.le
    have m2 := mul_lt_mul_of_pos_left hk2 hc0
    rw [hid] at m1 m2
    constructor <;> linarith
  have hpq : Tendsto (fun n => (p n : ℝ) - q n) atTop atTop := by
    have h1 : Tendsto (fun n => (S - 1) * |ee n|⁻¹ + -(c + 1)) atTop atTop :=
      (hinv.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun n => ?_) h1
    have h0 : 0 < |ee n| := he0 n
    have h2 : (q n : ℝ) < |ee n|⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ h0, mul_comm]; exact heq n
    have h3 := (hpbounds n).2
    rw [div_eq_mul_inv] at h3
    linarith
  have hpinf : Tendsto (fun n => (p n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      have : (0 : ℝ) ≤ q n := Nat.cast_nonneg _
      linarith) hpq
  have hpnat : Tendsto p atTop atTop := tendsto_natCast_atTop_iff.mp hpinf
  have hpe : Tendsto (fun n => (p n : ℝ) * |ee n|) atTop (𝓝 S) := by
    have h1 : Tendsto (fun n => S - (c + 1) * |ee n|) atTop (𝓝 S) := by
      simpa using (habs.const_mul (c + 1)).const_sub S
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · have h0 : 0 < |ee n| := he0 n
      have := mul_le_mul_of_nonneg_right (hpbounds n).2.le h0.le
      rw [sub_mul, div_mul_cancel₀ _ h0.ne'] at this
      exact this
    · have h0 : 0 < |ee n| := he0 n
      have := mul_le_mul_of_nonneg_right (hpbounds n).1 h0.le
      rwa [div_mul_cancel₀ _ h0.ne'] at this
  set f : ℝ → ℝ := fun x => g d (b + σ * S * (x - 1 / 2)) with hf
  have hfc : Continuous f := (continuous_g d).comp (by fun_prop)
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hflip : ∀ x y, |f x - f y| ≤ S * |x - y| := by
    intro x y
    refine (g_lipschitz d _ _).trans (le_of_eq ?_)
    rw [show b + σ * S * (x - 1 / 2) - (b + σ * S * (y - 1 / 2)) = σ * S * (x - y) by ring,
      abs_mul, abs_mul, hσ1, one_mul, abs_of_pos hS0]
  have hint : ∫ x in (0 : ℝ)..1, f x = (∫ y in (b - S / 2)..(b + S / 2), g d y) / S := by
    have h1 : ∫ x in (0 : ℝ)..1, g d (S * x + (b - S / 2))
        = (∫ y in (b - S / 2)..(b + S / 2), g d y) / S := by
      rw [intervalIntegral.integral_comp_mul_add (g d) hS0.ne', smul_eq_mul, inv_mul_eq_div]
      congr 2 <;> ring
    rw [← h1]
    rcases hσ with h | h
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hf, h]; congr 1; ring
    · have h2 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
        (fun x => g d (S * x + (b - S / 2))) 1
      rw [sub_self, sub_zero] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hf, h]; congr 1; ring
  -- eventual facts about the pair
  have hgood : ∀ᶠ n in atTop, q n < p n ∧ 0 < p n ∧ k n < p n := by
    filter_upwards [hpq.eventually_gt_atTop 0, hkinf.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop.comp hkinf).eventually_ge_atTop (2 / (c - 1))] with n h1 h2 h3
    have h4 : q n < p n := by
      have : (q n : ℝ) < p n := by linarith
      exact_mod_cast this
    refine ⟨h4, by omega, ?_⟩
    have h5 : c * k n < p n + 1 := Nat.lt_floor_add_one _
    rw [Function.comp_apply, div_le_iff₀ (by linarith)] at h3
    have : (k n : ℝ) < p n := by nlinarith
    exact_mod_cast this
  have hlim : Tendsto (fun n => ((simultaneous α d (p n) (i n) (j n)).ncard : ℝ) / p n) atTop
      (𝓝 (d ^ 2 + (∫ y in (b - S / 2)..(b + S / 2), g d y) / S)) := by
    have hsim : Tendsto (fun n => (((simultaneous α d (p n) (i n) (j n)).ncard : ℝ)
        - ∑ t ∈ Finset.Icc 1 (p n),
          F d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))) / p n)
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have h1 := hpnat.eventually (simultaneous_estimate (α := fun _ => α) tendsto_const_nhds hα
        (half_pos hε))
      filter_upwards [h1, hgood] with n h2 h3
      have h4 := h2 d ⟨hd0.le, hd1.le⟩ (i n) (j n)
      have hp0 : (0 : ℝ) < p n := by exact_mod_cast h3.2.1
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hp0, div_lt_iff₀ hp0]
      refine lt_of_le_of_lt h4 ?_
      exact mul_lt_mul_of_pos_right (half_lt_self hε) hp0
    have hriem : Tendsto (fun n => (∑ t ∈ Finset.Icc 1 (p n), f (t / p n)) / p n) atTop
        (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
        (hpinf.const_div_atTop S)
      filter_upwards [hgood] with n h
      rw [Real.norm_eq_abs]
      exact riemann_bound hfc hS0.le hflip h.2.1
    have herr : Tendsto (fun n => (∑ t ∈ Finset.Icc 1 (p n),
          g d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))) / p n
        - (∑ t ∈ Finset.Icc 1 (p n), f (t / p n)) / p n) atTop (𝓝 0) := by
      have hbound : Tendsto (fun n => |ee n| + |(p n : ℝ) * |ee n| - S| / 2) atTop (𝓝 0) := by
        simpa using habs.add (((hpe.sub_const S).abs).div_const 2)
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [hgood] with n h
      have hp0 : (0 : ℝ) < p n := by exact_mod_cast h.2.1
      have hi1 : 2 * i n ≤ p n + 1 - q n := by simp only [hi]; omega
      have hi2 : p n - q n ≤ 2 * i n := by simp only [hi]; omega
      have hm1 : 2 * (i n : ℝ) + q n ≤ p n + 1 := by
        have := h.1
        exact_mod_cast (show 2 * i n + q n ≤ p n + 1 by omega)
      have hm2 : (p n : ℝ) ≤ 2 * i n + q n := by
        exact_mod_cast (show p n ≤ 2 * i n + q n by omega)
      have hterm : ∀ t ∈ Finset.Icc 1 (p n),
          |g d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2)) - f (t / p n)|
            ≤ |ee n| + |(p n : ℝ) * |ee n| - S| / 2 := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        set m : ℝ := (i n : ℝ) + q n / 2 with hm
        obtain ⟨z, hz⟩ := hpar n
        have hgeq : g d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))
            = g d (b + ee n * ((t : ℝ) - m)) := by
          have h1 : 2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2)
              = b + ee n * ((t : ℝ) - m) + ((a n * ((t : ℤ) - i n) + z : ℤ) : ℝ) := by
            have h2 : (j n : ℝ) = i n + q n := by simp only [hj]; push_cast; ring
            rw [h2, hm, hee]; push_cast; linear_combination hz
          rw [h1, g_add_int]
        rw [hgeq]
        refine (g_lipschitz d _ _).trans ?_
        have h3 : b + ee n * ((t : ℝ) - m) - (b + σ * S * ((t : ℝ) / p n - 1 / 2))
            = ee n * ((p n : ℝ) / 2 - m)
              + σ * ((p n : ℝ) * |ee n| - S) * ((t : ℝ) / p n - 1 / 2) := by
          have h4 : ee n = σ * |ee n| := hsign n
          have h5 : (t : ℝ) / p n * p n = t := div_mul_cancel₀ _ hp0.ne'
          linear_combination ((t : ℝ) - p n / 2) * h4 - (σ * |ee n|) * h5
        rw [h3]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          have : |(p n : ℝ) / 2 - m| ≤ 1 := by
            rw [abs_le, hm]; constructor <;> linarith
          exact mul_le_of_le_one_right (abs_nonneg _) this
        · rw [abs_mul, abs_mul, hσ1, one_mul]
          have : |(t : ℝ) / p n - 1 / 2| ≤ 1 / 2 := by
            have h1 : (t : ℝ) / p n ≤ 1 := by
              rw [div_le_one hp0]; exact_mod_cast ht.2
            have h2 : 0 ≤ (t : ℝ) / p n := by positivity
            rw [abs_le]; constructor <;> linarith
          exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans (le_of_eq (by ring))
      rw [← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div, abs_of_pos hp0,
        div_le_iff₀ hp0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_comm]
    have htot := ((hsim.add herr).add hriem).const_add (d ^ 2)
    rw [add_zero, zero_add, hint] at htot
    refine htot.congr' ?_
    filter_upwards [hgood] with n h
    have hp0 : (p n : ℝ) ≠ 0 := by exact_mod_cast h.2.1.ne'
    have hF : ∑ t ∈ Finset.Icc 1 (p n),
          F d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))
        = (∑ t ∈ Finset.Icc 1 (p n),
          g d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))) + p n * d ^ 2 := by
      unfold F
      rw [Finset.sum_add_distrib]; simp
    rw [hF]; field_simp; ring
  have hnear : ∀ h : ℕ → ℝ,
      (∀ n, |h n - (simultaneous α d (p n) (i n) (j n)).ncard| ≤ 2) →
      Tendsto (fun n => h n / p n) atTop
        (𝓝 (d ^ 2 + (∫ y in (b - S / 2)..(b + S / 2), g d y) / S)) := by
    intro h hh
    have h0 : Tendsto (fun n => (h n - (simultaneous α d (p n) (i n) (j n)).ncard) / p n)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (hpinf.const_div_atTop 2)
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hh n) (Nat.cast_nonneg _)
    have := h0.add hlim
    rw [zero_add] at this
    refine this.congr fun n => ?_
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨fun n => k (n + N), fun n => i (n + N), fun n => j (n + N), hkinf.comp hshift,
    fun n => ?_, hlim.comp hshift,
    (hnear _ fun n => (abs_counts α d (p n) (i n) (j n)).1).comp hshift,
    (hnear _ fun n => (abs_counts α d (p n) (i n) (j n)).2).comp hshift⟩
  obtain ⟨h1, h2, h3⟩ := hN (n + N) (by omega)
  have h4 := hq1 (n + N)
  refine ⟨h3, ?_, ?_, ?_⟩
  · change 1 ≤ (p (n + N) + 1 - q (n + N)) / 2
    omega
  · change (p (n + N) + 1 - q (n + N)) / 2 < (p (n + N) + 1 - q (n + N)) / 2 + q (n + N)
    omega
  · change (p (n + N) + 1 - q (n + N)) / 2 + q (n + N) ≤ p (n + N)
    omega

/-- For every fixed irrational `α` there is a sign `κ` such that some orders give the limit
`d² - κ·2A(d)/3` and some give `d² + κ·2A(d)/5`, for all three counts with the same witnesses.
`table_same_differences` records that both use the same differences. -/
theorem two_orders {α d c : ℝ} (hα : Irrational α) (hd0 : 0 < d) (hd1 : d < 1) (hc : 1 < c) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧
      Witness α d c (d ^ 2 - κ * (2 * halfPeriodBias d / 3)) ∧
      Witness α d c (d ^ 2 + κ * (2 * halfPeriodBias d / 5)) := by
  obtain ⟨σ, b, hσ, hb, q, a, hmono, hq1, he0, heq, hsign, hpar⟩ := good_sequence hα
  have h1 := witness_of_sequence (d := d) (c := c) (S := 3 / 2) hα hd0 hd1 hc hσ (by norm_num)
    hmono hq1 he0 heq hsign hpar
  have h2 := witness_of_sequence (d := d) (c := c) (S := 5 / 2) hα hd0 hd1 hc hσ (by norm_num)
    hmono hq1 he0 heq hsign hpar
  obtain ⟨t1, t2, t3, t4⟩ := integral_table hd0.le hd1.le
  rcases hb with rfl | rfl
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [t1] at h1; convert h1 using 1; ring
    · rw [t2] at h2; convert h2 using 1; ring
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · rw [t3] at h1; convert h1 using 1; ring
    · rw [t4] at h2; convert h2 using 1; ring

lemma both_signs {α d c : ℝ} (hα : Irrational α) (hd0 : 0 < d) (hd1 : d < 1) (hc : 1 < c) :
    (∃ L ≤ d ^ 2 - 2 * halfPeriodBias d / 5, Witness α d c L) ∧
      (∃ U ≥ d ^ 2 + 2 * halfPeriodBias d / 5, Witness α d c U) := by
  have hA := halfPeriodBias_pos hd0 hd1
  obtain ⟨κ, hκ, h1, h2⟩ := two_orders hα hd0 hd1 hc
  rcases hκ with rfl | rfl
  · exact ⟨⟨_, by linarith, h1⟩, ⟨_, by linarith, h2⟩⟩
  · exact ⟨⟨_, by linarith, h2⟩, ⟨_, by linarith, h1⟩⟩

lemma large_pairs_of_witness {α d c L : ℝ} {P : ℝ → Prop} (hP : ∀ᶠ x in 𝓝 L, P x)
    (h : Witness α d c L) :
    HasArbitrarilyLargePairs c fun _ p i j => AllThreeRatesSatisfy α d p i j P := by
  obtain ⟨k, i, j, hk, hn, h1, h2, h3⟩ := h
  intro K
  obtain ⟨n, hK, a1, a2, a3⟩ := ((hk.eventually_gt_atTop K).and
    ((h1.eventually hP).and ((h2.eventually hP).and (h3.eventually hP)))).exists
  obtain ⟨b1, b2, b3, b4⟩ := hn n
  exact ⟨k n, _, i n, j n, hK, rfl, b1, b2, b3, b4, a1, a2, a3⟩

/-! ## Theorem 1 -/

/-- The ratios `count/p` over all pairs `1 ≤ i < j ≤ p`. -/
def ratios (N : ℕ → ℕ → ℕ → ℕ) (p : ℕ) : Set ℝ :=
  {x | ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ p ∧ x = (N p i j : ℝ) / p}

/-- **Theorem 1**, for each of the three counts `N`: the simultaneous count of Remark 2, the
common neighbor count and the short path count. -/
theorem theorem_one {α d c : ℝ} (hα : Irrational α) (hd0 : 0 < d) (hd1 : d < 1) (hc : 1 < c)
    (N : ℕ → ℕ → ℕ → ℕ)
    (hN : N = (fun p i j => (simultaneous α d p i j).ncard) ∨ N = codegree α d ∨
      N = shortPaths α d) :
    liminf (fun k : ℕ => sInf (ratios N ⌊c * k⌋₊)) atTop
        ≤ d ^ 2 - 2 * halfPeriodBias d / 5 ∧
      d ^ 2 + 2 * halfPeriodBias d / 5
        ≤ limsup (fun k : ℕ => sSup (ratios N ⌊c * k⌋₊)) atTop := by
  have hsim : ∀ p i j : ℕ, (simultaneous α d p i j).ncard ≤ p := by
    intro p i j
    have h := Set.ncard_le_ncard (show simultaneous α d p i j ⊆ Set.Icc 1 p from fun t ht => ht.1)
      (Set.finite_Icc 1 p)
    simpa [Set.ncard_eq_toFinset_card'] using h
  have hNle : ∀ p i j : ℕ, N p i j ≤ p + 1 := by
    intro p i j
    obtain ⟨b1, b2, b3, b4⟩ := codegree_bounds α d p i j
    have := hsim p i j
    rcases hN with rfl | rfl | rfl
    · dsimp only; omega
    · omega
    · omega
  have hbounds : ∀ p : ℕ, ∀ x ∈ ratios N p, 0 ≤ x ∧ x ≤ 2 := by
    rintro p x ⟨i, j, h1, h2, h3, rfl⟩
    refine ⟨by positivity, ?_⟩
    have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    rw [div_le_iff₀ hp]
    have h4 := hNle p i j
    exact_mod_cast (show N p i j ≤ 2 * p by omega)
  have hbdd : ∀ p, BddBelow (ratios N p) ∧ BddAbove (ratios N p) := fun p =>
    ⟨⟨0, fun x hx => (hbounds p x hx).1⟩, ⟨2, fun x hx => (hbounds p x hx).2⟩⟩
  have hInf : ∀ p, 0 ≤ sInf (ratios N p) ∧ sInf (ratios N p) ≤ 2 := by
    intro p
    refine ⟨Real.sInf_nonneg fun x hx => (hbounds p x hx).1, ?_⟩
    rcases Set.eq_empty_or_nonempty (ratios N p) with h | ⟨x, hx⟩
    · rw [h, Real.sInf_empty]; norm_num
    · exact (csInf_le (hbdd p).1 hx).trans (hbounds p x hx).2
  have hSup : ∀ p, 0 ≤ sSup (ratios N p) ∧ sSup (ratios N p) ≤ 2 := fun p =>
    ⟨Real.sSup_nonneg fun x hx => (hbounds p x hx).1,
      Real.sSup_le (fun x hx => (hbounds p x hx).2) (by norm_num)⟩
  have pick : ∀ L, Witness α d c L → ∀ P : ℝ → Prop, (∀ᶠ x in 𝓝 L, P x) →
      ∃ᶠ k : ℕ in atTop, ∃ x ∈ ratios N ⌊c * k⌋₊, P x := by
    intro L hL P hP
    rw [frequently_atTop]
    intro K
    obtain ⟨k, p, i, j, hK, rfl, _, h1, h2, h3, a1, a2, a3⟩ :=
      large_pairs_of_witness hP hL K
    refine ⟨k, hK.le, (N ⌊c * k⌋₊ i j : ℝ) / ⌊c * k⌋₊, ⟨i, j, h1, h2, h3, rfl⟩, ?_⟩
    rcases hN with rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
  obtain ⟨⟨L, hL, wL⟩, ⟨U, hU, wU⟩⟩ := both_signs hα hd0 hd1 hc
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine liminf_le_of_frequently_le ?_ (isBoundedUnder_of ⟨0, fun k => (hInf _).1⟩)
    refine (pick L wL (fun x => x < L + ε) (eventually_lt_nhds (by linarith))).mono ?_
    rintro k ⟨x, hx, h⟩
    exact (csInf_le (hbdd _).1 hx).trans (by linarith)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [← sub_le_iff_le_add]
    refine le_limsup_of_frequently_le ?_ (isBoundedUnder_of ⟨2, fun k => (hSup _).2⟩)
    refine (pick U wU (fun x => U - ε < x) (eventually_gt_nhds (by linarith))).mono ?_
    rintro k ⟨x, hx, h⟩
    exact le_trans (by linarith) (le_csSup (hbdd _).2 hx)

/-! ## Section 4: the short paths -/

lemma shortPaths_mono {α d d' : ℝ} (h : d ≤ d') (p i j : ℕ) :
    shortPaths α d p i j ≤ shortPaths α d' p i j := by
  have hB : ∀ a b, BelowThreshold α d a b → BelowThreshold α d' a b :=
    fun a b hab => lt_of_lt_of_le hab h
  refine Nat.add_le_add ?_ ?_
  · refine Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun t ht => ?_)
      (((Set.finite_Icc 1 p).subset fun t ht => ht.1).sdiff)
    exact ⟨ht.1, hB _ _ ht.2.1, hB _ _ ht.2.2⟩
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, hB _ _ h1.2⟩ h2
    · exact zero_le_one
    · exact le_rfl

/-- The slack `ε₀(c) = r₀²/100`. -/
noncomputable def slack (c : ℝ) : ℝ :=
  min (1 / √c) (1 - 1 / √c) ^ 2 / 100

/-- **Corollary.** For every `c > 1` (the paper has `1 < c < (3+√5)/2`), with
`d₀ = c^{-1/2}` and `ε₀ = slack c` one has `ε₀ > 0`, `d₀ + ε₀ < 1`, and for every irrational `α`
there are arbitrarily large `k` with a pair having fewer than `k` short paths simultaneously for all
`d ≤ d₀ + ε₀`. -/
theorem corollary {c : ℝ} (hc : 1 < c) :
    0 < slack c ∧ 1 / √c + slack c < 1 ∧
      ∀ α : ℝ, Irrational α →
        HasArbitrarilyLargePairs c fun k p i j =>
          ∀ d : ℝ, d ≤ 1 / √c + slack c → shortPaths α d p i j < k := by
  have hc0 : 0 < c := by linarith
  have hsc : 1 < √c := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  set d₀ := 1 / √c with hd₀
  have h00 : 0 < d₀ := by positivity
  have h01 : d₀ < 1 := by rw [hd₀, div_lt_one (by positivity)]; exact hsc
  have hsq : d₀ ^ 2 = 1 / c := by rw [hd₀, div_pow, Real.sq_sqrt hc0.le, one_pow]
  set r₀ := min d₀ (1 - d₀) with hr₀
  have hr0 : 0 < r₀ := lt_min h00 (by linarith)
  have hr1 : r₀ ≤ d₀ := min_le_left _ _
  have hr2 : r₀ ≤ 1 - d₀ := min_le_right _ _
  have hsl : slack c = r₀ ^ 2 / 100 := rfl
  have hsl0 : 0 < slack c := by rw [hsl]; positivity
  have hsmall : slack c < r₀ / 2 := by
    have : r₀ ≤ 1 := by linarith
    rw [hsl]; nlinarith
  set ds := d₀ + slack c with hds
  have hds0 : 0 < ds := by linarith
  have hds1 : ds < 1 := by linarith
  refine ⟨hsl0, hds1, fun α hα => ?_⟩
  obtain ⟨⟨L, hL, k, i, j, hk, hn, _, _, h3⟩, _⟩ := both_signs hα hds0 hds1 hc
  have hLc : L < 1 / c := by
    have hrs : r₀ / 2 < min ds (1 - ds) := lt_min (by linarith) (by linarith)
    have hA := halfPeriodBias_ge hds0.le hds1.le
    have h1 : r₀ ^ 2 / 16 ≤ halfPeriodBias ds := by
      refine le_trans ?_ hA
      have := pow_le_pow_left₀ (by linarith) hrs.le 2
      nlinarith
    have h2 : ds ^ 2 - 1 / c ≤ r₀ ^ 2 / 50 := by
      rw [← hsq, show ds ^ 2 - d₀ ^ 2 = (ds + d₀) * slack c by rw [hds]; ring, hsl]
      have : ds + d₀ ≤ 2 := by linarith
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ r₀ ^ 2 / 100 by positivity)
      linarith
    have h3 : 0 < r₀ ^ 2 := by positivity
    linarith
  intro K
  obtain ⟨n, hK, h4⟩ := ((hk.eventually_gt_atTop K).and
    (h3.eventually (eventually_lt_nhds hLc))).exists
  obtain ⟨b1, b2, b3, b4⟩ := hn n
  refine ⟨k n, _, i n, j n, hK, rfl, b1, b2, b3, b4, fun d hd => ?_⟩
  have hk0 : (0 : ℝ) < k n := by exact_mod_cast (show 0 < k n by omega)
  have hp0 : (0 : ℝ) < ⌊c * k n⌋₊ := by exact_mod_cast (show 0 < ⌊c * k n⌋₊ by omega)
  have h5 : (⌊c * k n⌋₊ : ℝ) ≤ c * k n := Nat.floor_le (by positivity)
  have h6 : (shortPaths α ds ⌊c * k n⌋₊ (i n) (j n) : ℝ) < k n := by
    rw [div_lt_iff₀ hp0] at h4
    refine lt_of_lt_of_le h4 ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc0, mul_comm (k n : ℝ)]
    exact h5
  exact lt_of_le_of_lt (shortPaths_mono hd _ _ _) (by exact_mod_cast h6)

/-- For a fixed `d > (1 + 1/c)/2` every pair has more than `k` common neighbors once `k` is
large. -/
theorem dense_threshold {α d c : ℝ} (hα : Irrational α) (hc : 1 < c)
    (hd : (1 + 1 / c) / 2 < d) (hd1 : d < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ ⌊c * k⌋₊ →
      k < codegree α d ⌊c * k⌋₊ i j := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < 1 / c := by positivity
  have hd0 : 0 < d := by linarith
  set δ := 2 * d - 1 - 1 / c with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hp : Tendsto (fun k : ℕ => ⌊c * k⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
  have h1 := hp.eventually (degree_estimate (α := fun _ => α) tendsto_const_nhds hα
    (show 0 < δ / 4 by positivity))
  filter_upwards [h1, hp.eventually (eventually_two_le (show 0 < δ / 6 by positivity))]
    with k h2 h3 i j hi hij hj
  set p := ⌊c * k⌋₊ with hpdef
  have hdeg : ∀ v : ℕ, (d - δ / 4) * p ≤ degree α d p v := by
    intro v
    have := abs_le.mp (h2 d ⟨hd0.le, hd1.le⟩ v)
    linarith [this.1]
  -- inclusion-exclusion
  have hincl : degree α d p i + degree α d p j ≤ codegree α d p i j + p + 2 := by
    have hfin : ∀ v, (simultaneous α d p v v).Finite := fun v =>
      (Set.finite_Icc 1 p).subset fun t ht => ht.1
    have hu := Set.ncard_union_add_ncard_inter (simultaneous α d p i i) (simultaneous α d p j j)
      (hfin i) (hfin j)
    have hi' : degree α d p i ≤ (simultaneous α d p i i).ncard :=
      Set.ncard_le_ncard Set.sdiff_subset (hfin i)
    have hj' : degree α d p j ≤ (simultaneous α d p j j).ncard :=
      Set.ncard_le_ncard Set.sdiff_subset (hfin j)
    have hun : (simultaneous α d p i i ∪ simultaneous α d p j j).ncard ≤ p := by
      have h := Set.ncard_le_ncard (show simultaneous α d p i i ∪ simultaneous α d p j j
        ⊆ Set.Icc 1 p from Set.union_subset (fun t ht => ht.1) (fun t ht => ht.1))
        (Set.finite_Icc 1 p)
      simpa [Set.ncard_eq_toFinset_card'] using h
    have hint : simultaneous α d p i i ∩ simultaneous α d p j j = simultaneous α d p i j := by
      ext t; simp only [simultaneous, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hint] at hu
    have := (codegree_bounds α d p i j).2.1
    omega
  have hincl' : (degree α d p i : ℝ) + degree α d p j ≤ codegree α d p i j + p + 2 := by
    exact_mod_cast hincl
  have hpk : c * k - 1 < p := by
    have : c * k < p + 1 := Nat.lt_floor_add_one _
    linarith
  have hk : (k : ℝ) < codegree α d p i j := by
    have hdp := add_le_add (hdeg i) (hdeg j)
    have h6 : (1 / c + δ / 2) * p - 2 ≤ codegree α d p i j := by
      have : (d - δ / 4) * p + (d - δ / 4) * p = (1 / c + δ / 2) * p + p := by
        rw [hδ]; ring
      linarith
    have h7 : (k : ℝ) - 1 / c ≤ 1 / c * p := by
      have := mul_le_mul_of_nonneg_left hpk.le hc1.le
      have e : 1 / c * (c * k - 1) = k - 1 / c := by field_simp
      linarith
    have h8 : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc.le
    linarith
  exact_mod_cast hk

/-! ## Section 5: Fourier expansion, exceptional differences, jumbledness -/

/-- The Fourier coefficients of `F_d`. -/
noncomputable def coef (d : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then d ^ 2 else sin (π * h * d) ^ 2 / (π ^ 2 * h ^ 2)

noncomputable def FC (d : ℝ) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun x => ((max (min d (1 - d) - ‖x‖) 0 - min d (1 - d) ^ 2 + d ^ 2 : ℝ) : ℂ), by fun_prop⟩

lemma FC_coe (d y : ℝ) : FC d (y : AddCircle (1 : ℝ)) = (F d y : ℂ) := by
  have : ‖(y : AddCircle (1 : ℝ))‖ = circ y := by
    rw [AddCircle.norm_eq]; simp [circ]
  simp only [FC, ContinuousMap.coe_mk, this, F, g]

lemma integral_tent {r ω : ℝ} (hω : ω ≠ 0) :
    ∫ x in (0 : ℝ)..r, (r - x) * cos (ω * x) = (1 - cos (ω * r)) / ω ^ 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (r - x) * sin (ω * x) / ω - cos (ω * x) / ω ^ 2)
      ((r - x) * cos (ω * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x => ω * x) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have h2 := (((hasDerivAt_id x).const_sub r).mul h1.sin).div_const ω
    have h3 := h1.cos.div_const (ω ^ 2)
    exact (h2.sub h3).congr_deriv (by simp only [id_eq]; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous fun x => (r - x) * cos (ω * x) by fun_prop).intervalIntegrable _ _)]
  simp; ring

lemma fourierCoeff_FC {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℤ) :
    fourierCoeff (FC d) n = (coef d n : ℂ) := by
  set r := min d (1 - d) with hr
  have hr0 : 0 ≤ r := le_min hd0 (by linarith)
  have hr1 : r ≤ 1 / 2 := by
    rcases le_total d (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have h0 : fourierCoeff (FC d) n
      = ∫ x in (-(1 / 2 : ℝ))..(1 / 2), e (-(n : ℝ) * x) * ((g d x + d ^ 2 : ℝ) : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral _ n (-(1 / 2))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, div_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [smul_eq_mul, fourier_coe, FC_coe, F]
    push_cast; ring_nf
  have hec : ∀ m : ℝ, Continuous fun x : ℝ => e (m * x) := by
    intro m; unfold e; fun_prop
  rw [h0]
  unfold coef
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, neg_zero, zero_mul, e_zero, one_mul]
    rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_add ((continuous_g d).intervalIntegrable _ _)
        intervalIntegrable_const]
    have := integral_g hd0 hd1 (-(1 / 2))
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at this
    rw [this]; norm_num
  · have hω : (2 * π * n : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    set G : ℝ → ℂ := fun x => e (-(n : ℝ) * x) * ((max (r - |x|) 0 : ℝ) : ℂ) with hG
    have hGc : Continuous G := (hec _).mul (Complex.continuous_ofReal.comp (by fun_prop))
    have h1 : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), e (-(n : ℝ) * x) * ((g d x + d ^ 2 : ℝ) : ℂ)
        = ∫ x in (-(1 / 2 : ℝ))..(1 / 2), (G x + ((d ^ 2 - r ^ 2 : ℝ) : ℂ) * e (-(n : ℝ) * x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have : circ x = |x| := circ_eq_abs (abs_le.mpr ⟨hx.1, hx.2⟩)
      simp only [hG, g, this, ← hr]
      push_cast; ring
    have h2 : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), e (-(n : ℝ) * x) = 0 := by
      have hper : Function.Periodic (fun x : ℝ => e (-(n : ℝ) * x)) 1 := by
        intro x
        simp only []
        rw [show -(n : ℝ) * (x + 1) = -(n : ℝ) * x + ((-n : ℤ) : ℝ) by push_cast; ring,
          e_add, e_int, mul_one]
      have := hper.intervalIntegral_add_eq (-(1 / 2)) 0
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at this
      rw [this]
      have h := integral_e_int (-n)
      rw [ite_eq_right (neg_ne_zero.mpr hn)] at h
      simpa using h
    have hzero : ∀ a b : ℝ, (∀ x ∈ Set.uIcc a b, r ≤ |x|) → ∫ x in a..b, G x = 0 := by
      intro a b h
      have : Set.EqOn G (fun _ => 0) (Set.uIcc a b) := fun x hx => by
        simp only [hG, max_eq_right (sub_nonpos.mpr (h x hx)), Complex.ofReal_zero, mul_zero]
      rw [intervalIntegral.integral_congr this]; simp
    have h3 : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), G x = ∫ x in (-r)..r, G x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hGc.intervalIntegrable (-(1 / 2)) (-r))
          (hGc.intervalIntegrable (-r) (1 / 2)),
        ← intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable (-r) r)
          (hGc.intervalIntegrable r (1 / 2)), hzero (-(1 / 2)) (-r), hzero r (1 / 2), zero_add,
        add_zero]
      · intro x hx
        rw [Set.uIcc_of_le hr1] at hx
        exact hx.1.trans (le_abs_self _)
      · intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact le_trans (by linarith [hx.2]) (neg_le_abs _)
    have h4 : ∫ x in (-r)..r, G x
        = ((2 * ∫ x in (0 : ℝ)..r, (r - x) * cos (2 * π * n * x) : ℝ) : ℂ) := by
      have hn1 : ∫ x in (-r)..0, G x = ∫ x in (0 : ℝ)..r, G (-x) := by
        rw [intervalIntegral.integral_comp_neg, neg_zero]
      have hGn : Continuous fun x => G (-x) := hGc.comp continuous_neg
      rw [← intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable (-r) 0)
          (hGc.intervalIntegrable 0 r), hn1,
        ← intervalIntegral.integral_add (hGn.intervalIntegrable _ _)
          (hGc.intervalIntegrable _ _),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hr0] at hx
      have hm : max (r - |x|) 0 = r - x := by
        rw [abs_of_nonneg hx.1, max_eq_left (by linarith [hx.2])]
      have he : e (-(n : ℝ) * -x) + e (-(n : ℝ) * x)
          = 2 * Complex.cos ((2 * π * n * x : ℝ) : ℂ) := by
        rw [Complex.two_cos]
        unfold e
        congr 1 <;> congr 1 <;> push_cast <;> ring
      simp only [hG, abs_neg, hm]
      rw [← add_mul, he]
      push_cast; ring
    have hGi : IntervalIntegrable G MeasureTheory.volume (-(1 / 2)) (1 / 2) :=
      hGc.intervalIntegrable _ _
    have hei : IntervalIntegrable (fun x => ((d ^ 2 - r ^ 2 : ℝ) : ℂ) * e (-(n : ℝ) * x))
        MeasureTheory.volume (-(1 / 2)) (1 / 2) :=
      (continuous_const.mul (hec _)).intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_add hGi hei, intervalIntegral.integral_const_mul, h2,
      mul_zero, add_zero, h3, h4, integral_tent hω]
    congr 1
    have h5 : cos (2 * π * n * r) = 1 - 2 * sin (π * n * r) ^ 2 := by
      rw [sin_sq_eq_half_sub]; ring_nf
    have h6 : sin (π * n * r) ^ 2 = sin (π * n * d) ^ 2 := by
      rcases min_choice d (1 - d) with h | h
      · rw [hr, h]
      · rw [hr, h, show π * n * (1 - d) = (n : ℝ) * π - π * n * d by ring, Real.sin_sub,
          sin_int_mul_pi, zero_mul, zero_sub, neg_sq, mul_pow]
        have : cos ((n : ℝ) * π) ^ 2 = 1 := by
          have h := sin_sq_add_cos_sq ((n : ℝ) * π)
          rw [sin_int_mul_pi] at h
          linarith
        rw [this, one_mul]
    rw [h5, h6]
    have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    field_simp
    ring

lemma abs_coef_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : ℤ) :
    ‖(coef d h : ℂ)‖ ≤ (if h = 0 then 1 else 0) + 1 / (h : ℝ) ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold coef
  split_ifs with h0
  · subst h0
    rw [abs_of_nonneg (by positivity)]
    have : (1 : ℝ) / ((0 : ℤ) : ℝ) ^ 2 = 0 := by simp
    rw [this]; nlinarith
  · have hh : (0 : ℝ) < (h : ℝ) ^ 2 := by
      have : (h : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
      positivity
    rw [abs_of_nonneg (by positivity), zero_add]
    refine div_le_div₀ zero_le_one (sin_sq_le_one _) hh (le_mul_of_one_le_left hh.le ?_)
    nlinarith [pi_gt_three]

lemma summable_bound :
    Summable fun h : ℤ => (if h = 0 then (1 : ℝ) else 0) + 1 / (h : ℝ) ^ 2 := by
  refine Summable.add ?_ (Real.summable_one_div_int_pow.mpr one_lt_two)
  exact summable_of_ne_finset_zero (s := {0}) fun h hh => by simp_all

lemma summable_coef {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    Summable fun h => (coef d h : ℂ) :=
  Summable.of_norm_bounded summable_bound (abs_coef_le hd0 hd1)

/-- The Fourier series of the overlap function. -/
theorem overlap_hasSum {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (y : ℝ) :
    HasSum (fun h : ℤ => (coef d h : ℂ) * e (h * y)) (F d y : ℂ) := by
  have hs : Summable (fourierCoeff (FC d)) :=
    (summable_coef hd0 hd1).congr fun n => (fourierCoeff_FC hd0 hd1 n).symm
  have := has_pointwise_sum_fourier_series_of_summable hs (y : AddCircle (1 : ℝ))
  simpa only [fourierCoeff_FC hd0 hd1, fourier_coe, FC_coe, smul_eq_mul] using this

lemma sum_F_hasSum {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (x m : ℝ) (p : ℕ) :
    HasSum (fun h : ℤ =>
        (coef d h : ℂ) * (e (-(h * x * m)) * ∑ t ∈ Finset.Icc 1 p, e (t * (h * x))))
      ((∑ t ∈ Finset.Icc 1 p, F d (x * ((t : ℝ) - m)) : ℝ) : ℂ) := by
  have := hasSum_sum (s := Finset.Icc 1 p) fun t _ => overlap_hasSum hd0 hd1 (x * ((t : ℝ) - m))
  push_cast
  refine this.congr_fun fun h => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← e_add]; congr 2; ring

/-- **Formula (8)**: uniformly in the threshold and in the pair,
`C_p(i,j)/p - d² = ∑_{h ≠ 0} sin²(πhd)/(π²h²) E(-hβqm) D_p(hβq) + o(1)`. -/
theorem formula_eight {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ℕ,
      ‖(((codegree (α p) d p i j : ℝ) / p - d ^ 2 : ℝ) : ℂ)
        - ∑' h : ℤ, if h = 0 then 0 else
          (coef d h : ℂ)
            * e (-(h * (2 * α p) * ((j : ℝ) - i) * (((i : ℝ) + j) / 2)))
            * ((∑ t ∈ Finset.Icc 1 p, e (t * (h * (2 * α p) * ((j : ℝ) - i)))) / p)‖ ≤ ε := by
  filter_upwards [codegree_estimate hα hirr hε, eventually_gt_atTop 0] with p hp hp0 d hd i j
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  set x : ℝ := 2 * α p * ((j : ℝ) - i) with hx
  set m : ℝ := ((i : ℝ) + j) / 2 with hm
  have hs := (sum_F_hasSum hd.1 hd.2 x m p).div_const (p : ℂ)
  have hs' := hs.update 0 0
  have h00 : (coef d 0 : ℂ) * (e (-(((0 : ℤ) : ℝ) * x * m))
      * ∑ t ∈ Finset.Icc 1 p, e (t * (((0 : ℤ) : ℝ) * x))) / (p : ℂ) = ((d ^ 2 : ℝ) : ℂ) := by
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    simp [coef, e_zero, this]
  rw [h00] at hs'
  have htsum : (∑' h : ℤ, if h = 0 then (0 : ℂ) else
        (coef d h : ℂ) * e (-(h * (2 * α p) * ((j : ℝ) - i) * m))
          * ((∑ t ∈ Finset.Icc 1 p, e (t * (h * (2 * α p) * ((j : ℝ) - i)))) / p))
      = 0 - ((d ^ 2 : ℝ) : ℂ)
        + ((∑ t ∈ Finset.Icc 1 p, F d (x * ((t : ℝ) - m)) : ℝ) : ℂ) / p := by
    rw [← hs'.tsum_eq]
    refine tsum_congr fun h => ?_
    by_cases h0 : h = 0
    · subst h0; simp
    · rw [ite_eq_right h0, Function.update_of_ne h0]
      have : (h : ℝ) * (2 * α p) * ((j : ℝ) - i) = h * x := by rw [hx]; ring
      rw [this]; ring
  rw [htsum]
  have h1 := hp d hd i j
  have h2 : (((codegree (α p) d p i j : ℝ) / p - d ^ 2 : ℝ) : ℂ)
        - (0 - ((d ^ 2 : ℝ) : ℂ)
          + ((∑ t ∈ Finset.Icc 1 p, F d (x * ((t : ℝ) - m)) : ℝ) : ℂ) / p)
      = ((((codegree (α p) d p i j : ℝ)
          - ∑ t ∈ Finset.Icc 1 p, F d (x * ((t : ℝ) - m))) / p : ℝ) : ℂ) := by
    push_cast; ring
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp', div_le_iff₀ hp']
  exact h1

/-- The Fourier tail is small uniformly in the threshold. -/
lemma truncation {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℤ, (0 : ℤ) ∉ s ∧ ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ (x m : ℝ) (p : ℕ),
      |∑ t ∈ Finset.Icc 1 p, F d (x * ((t : ℝ) - m)) - d ^ 2 * p|
        ≤ ∑ h ∈ s, ‖∑ t ∈ Finset.Icc 1 p, e (t * (h * x))‖ + ε * p := by
  set b : ℤ → ℝ := fun h => (if h = 0 then (1 : ℝ) else 0) + 1 / (h : ℝ) ^ 2 with hb
  have htail := tendsto_tsum_compl_atTop_zero b
  obtain ⟨s₀, hs₀, hs₀'⟩ := ((htail.eventually (eventually_le_nhds hε)).and
    (eventually_ge_atTop ({0} : Finset ℤ))).exists
  refine ⟨s₀.erase 0, Finset.notMem_erase _ _, fun d hd x m p => ?_⟩
  have h0 : (0 : ℤ) ∈ s₀ := hs₀' (Finset.mem_singleton_self 0)
  set T : ℤ → ℂ := fun h =>
    (coef d h : ℂ) * (e (-(h * x * m)) * ∑ t ∈ Finset.Icc 1 p, e (t * (h * x))) with hT
  have hs : HasSum T ((∑ t ∈ Finset.Icc 1 p, F d (x * ((t : ℝ) - m)) : ℝ) : ℂ) :=
    sum_F_hasSum hd.1 hd.2 x m p
  have hT0 : T 0 = ((d ^ 2 * p : ℝ) : ℂ) := by
    simp [hT, coef, e_zero]
  have hnorm : ∀ h, ‖T h‖ ≤ b h * p := by
    intro h
    simp only [hT, norm_mul, norm_e, one_mul]
    exact mul_le_mul (abs_coef_le hd.1 hd.2 h) (norm_sum_e_le _ _).1 (norm_nonneg _)
      (add_nonneg (by split_ifs <;> norm_num) (by positivity))
  have hsplit := hs.summable.sum_add_tsum_subtype_compl s₀
  rw [hs.tsum_eq] at hsplit
  have htl : ‖∑' h : {h // h ∉ s₀}, T h‖ ≤ ε * p := by
    have hbs : Summable fun h : {h // h ∉ s₀} => b h := summable_bound.subtype _
    refine (tsum_of_norm_bounded (hbs.hasSum.mul_right (p : ℝ)) fun h => hnorm h).trans ?_
    exact mul_le_mul_of_nonneg_right hs₀ (Nat.cast_nonneg _)
  have hfin : ‖∑ h ∈ s₀, T h - T 0‖
      ≤ ∑ h ∈ s₀.erase 0, ‖∑ t ∈ Finset.Icc 1 p, e (t * (h * x))‖ := by
    rw [← Finset.sum_erase_add s₀ T h0, add_sub_cancel_right]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
    simp only [hT, norm_mul, norm_e, one_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have hne := (Finset.mem_erase.mp hh).1
    refine (abs_coef_le hd.1 hd.2 h).trans ?_
    rw [ite_eq_right hne, zero_add]
    have : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ h ^ 2 := by
        have : 0 < h ^ 2 := by positivity
        omega
      exact_mod_cast h1
    rw [div_le_one (by linarith)]; exact this
  have h1 : ((∑ t ∈ Finset.Icc 1 p, F d (x * ((t : ℝ) - m)) - d ^ 2 * p : ℝ) : ℂ)
      = (∑ h ∈ s₀, T h - T 0) + ∑' h : {h // h ∉ s₀}, T h := by
    rw [Complex.ofReal_sub, ← hT0, ← hsplit]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
  exact (norm_add_le _ _).trans (add_le_add hfin htl)

/-- If the pair `i, i+q` deviates by `η`, then one of finitely many frequencies `h·2α_p q` is close
to an integer. -/
lemma large_frequency {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset ℤ) (K : ℝ), (0 : ℤ) ∉ s ∧ 0 < K ∧
      ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ i j q : ℕ, j = i + q →
        η ≤ |(codegree (α p) d p i j : ℝ) / p - d ^ 2| →
        ∃ h ∈ s, circ (h * (2 * α p) * q) ≤ K / p := by
  obtain ⟨s, hs0, hs⟩ := truncation (show 0 < η / 4 by positivity)
  set n : ℝ := s.card + 1 with hn
  have hn0 : 0 < n := by positivity
  refine ⟨s, n / η, hs0, by positivity, ?_⟩
  filter_upwards [codegree_estimate hα hirr (show 0 < η / 4 by positivity),
    eventually_gt_atTop 0] with p hp hp0 d hd i j q hj hdev
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have h1 := hp d hd i j
  have hjq : (j : ℝ) - i = q := by rw [hj]; push_cast; ring
  rw [hjq] at h1
  have h2 := hs d hd (2 * α p * q) (((i : ℝ) + j) / 2) p
  have h3 : η * p ≤ |(codegree (α p) d p i j : ℝ) - d ^ 2 * p| := by
    have : (codegree (α p) d p i j : ℝ) / p - d ^ 2
        = ((codegree (α p) d p i j : ℝ) - d ^ 2 * p) / p := by field_simp
    rw [this, abs_div, abs_of_pos hp', le_div_iff₀ hp'] at hdev
    exact hdev
  have h4 := abs_sub_le (codegree (α p) d p i j : ℝ)
    (∑ t ∈ Finset.Icc 1 p, F d (2 * α p * q * ((t : ℝ) - ((i : ℝ) + j) / 2))) (d ^ 2 * p)
  have h5 : η / 2 * p ≤ ∑ h ∈ s, ‖∑ t ∈ Finset.Icc 1 p, e (t * (h * (2 * α p * q)))‖ := by
    linarith
  have h6 : ∃ h ∈ s, η / 2 * p / n ≤ ‖∑ t ∈ Finset.Icc 1 p, e (t * (h * (2 * α p * q)))‖ := by
    by_contra hcon
    push Not at hcon
    have h7 := Finset.sum_le_sum fun h hh => (hcon h hh).le
    rw [Finset.sum_const, nsmul_eq_mul] at h7
    have h8 : (s.card : ℝ) * (η / 2 * p / n) < η / 2 * p := by
      rw [← mul_div_assoc, div_lt_iff₀ hn0, mul_comm]
      exact mul_lt_mul_of_pos_left (by rw [hn]; linarith) (by positivity)
    linarith
  obtain ⟨h, hh, hbig⟩ := h6
  refine ⟨h, hh, ?_⟩
  have hassoc : (h : ℝ) * (2 * α p) * q = h * (2 * α p * q) := by ring
  rw [hassoc]
  rcases eq_or_lt_of_le (circ_nonneg (h * (2 * α p * q))) with h9 | h9
  · rw [← h9]; positivity
  have h10 := hbig.trans ((norm_sum_e_le _ p).2 h9)
  rw [div_le_div_iff₀ hn0 (by positivity)] at h10
  rw [div_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma circ_tendsto {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀)) (h a : ℝ) :
    Tendsto (fun p => circ (h * (2 * α p) * a)) atTop (𝓝 (circ (h * (2 * α₀) * a))) :=
  (continuous_circ.tendsto _).comp (((hα.const_mul 2).const_mul h).mul_const a)

lemma frequency_pos {α₀ : ℝ} (hirr : Irrational α₀) {h : ℤ} (hh : h ≠ 0) {a : ℕ} (ha : a ≠ 0) :
    0 < circ (h * (2 * α₀) * a) := by
  have := circ_pos_of_irrational hirr (n := h * 2 * a)
    (mul_ne_zero (mul_ne_zero hh two_ne_zero) (Int.natCast_ne_zero.mpr ha))
  convert this using 2
  push_cast; ring

/-- For each fixed difference `q` the count tends to `d²`, uniformly in the threshold and in the
location of the pair. -/
theorem fixed_difference {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {q : ℕ} (hq : q ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ,
      |(codegree (α p) d p i (i + q) : ℝ) / p - d ^ 2| < ε := by
  obtain ⟨s, K, hs0, hK, hbig⟩ := large_frequency hα hirr hε
  have : ∀ᶠ p : ℕ in atTop, ∀ h ∈ s, K / p < circ (h * (2 * α p) * q) := by
    rw [eventually_all_finset]
    intro h hh
    have hh0 : h ≠ 0 := fun h0 => hs0 (h0 ▸ hh)
    have hpos := frequency_pos hirr hh0 hq
    filter_upwards [(circ_tendsto hα h q).eventually (eventually_gt_nhds (half_lt_self hpos)),
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop K).eventually
        (eventually_lt_nhds (half_pos hpos))] with p h1 h2 using h2.trans h1
  filter_upwards [hbig, this] with p h1 h2 d hd i
  by_contra hcon
  obtain ⟨h, hh, h3⟩ := h1 d hd i (i + q) q rfl (not_lt.mp hcon)
  exact absurd (h2 h hh) (not_lt.mpr h3)

open scoped Classical in
/-- The differences `q < p` for which some pair and some threshold deviate by at least `η`. -/
noncomputable def exceptional (α : ℝ) (p : ℕ) (η : ℝ) : Finset ℕ :=
  (Finset.Ico 1 p).filter fun q => ∃ d ∈ Set.Icc (0 : ℝ) 1, ∃ i : ℕ,
    1 ≤ i ∧ i + q ≤ p ∧ η ≤ |(codegree α d p i (i + q) : ℝ) / p - d ^ 2|

lemma card_separated {s : Finset ℕ} {p L : ℕ} (hs : ∀ x ∈ s, x < p)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x < y → L ≤ y - x) (hL : 0 < L) : s.card ≤ p / L + 1 := by
  have h : s.card ≤ (Finset.range (p / L + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x / L) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · have := Nat.div_le_div_right (c := L) (hs x hx).le
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    · simp only [] at hxy
      rcases lt_trichotomy x y with h | h | h
      · have h1 := hsep x hx y hy h
        have h2 : (x + L) / L ≤ y / L := Nat.div_le_div_right (by omega)
        rw [Nat.add_div_right _ hL] at h2
        omega
      · exact h
      · have h1 := hsep y hy x hx h
        have h2 : (y + L) / L ≤ x / L := Nat.div_le_div_right (by omega)
        rw [Nat.add_div_right _ hL] at h2
        omega
  simpa using h

lemma circ_sub_le (x y : ℝ) : circ (x - y) ≤ circ x + circ y := by
  have h := circ_le (x - y) (round x - round y)
  refine h.trans ?_
  have : x - y - ((round x - round y : ℤ) : ℝ) = (x - round x) - (y - round y) := by
    push_cast; ring
  rw [this]
  exact abs_sub _ _

/-- **Proposition 3**, first part: there are only `o(p)` exceptional differences. -/
theorem exceptional_differences {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun p => ((exceptional (α p) p η).card : ℝ) / p) atTop (𝓝 0) := by
  classical
  obtain ⟨s, K, hs0, hK, hbig⟩ := large_frequency hα hirr hη
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * (s.card + 1) / ε)
  have hL0 : (0 : ℝ) < L := lt_trans (by positivity) hL
  have hL0' : 0 < L := by exact_mod_cast hL0
  have hsmall : ∀ᶠ p : ℕ in atTop, ∀ h ∈ s, ∀ a ∈ Finset.Ico 1 L,
      2 * K / p < circ (h * (2 * α p) * a) := by
    rw [eventually_all_finset]
    intro h hh
    rw [eventually_all_finset]
    intro a ha
    have hh0 : h ≠ 0 := fun h0 => hs0 (h0 ▸ hh)
    have ha0 : a ≠ 0 := by rw [Finset.mem_Ico] at ha; omega
    have hpos := frequency_pos hirr hh0 ha0
    filter_upwards [(circ_tendsto hα h a).eventually (eventually_gt_nhds (half_lt_self hpos)),
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (2 * K)).eventually
        (eventually_lt_nhds (half_pos hpos))] with p h1 h2 using h2.trans h1
  filter_upwards [hbig, hsmall,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * s.card / ε),
    eventually_gt_atTop 0] with p h1 h2 h3 hp0
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  set B : ℤ → Finset ℕ := fun h => (Finset.Ico 1 p).filter fun q =>
    circ (h * (2 * α p) * q) ≤ K / p with hB
  have hsub : exceptional (α p) p η ⊆ s.biUnion B := by
    intro q hq
    rw [exceptional, Finset.mem_filter] at hq
    obtain ⟨hq1, d, hd, i, _, _, hdev⟩ := hq
    obtain ⟨h, hh, hc⟩ := h1 d hd i (i + q) q rfl hdev
    exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨hq1, hc⟩⟩
  have hcard : ∀ h ∈ s, (B h).card ≤ p / L + 1 := by
    intro h hh
    refine card_separated (fun x hx => (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2)
      (fun x hx y hy hxy => ?_) hL0'
    by_contra hcon
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have h4 := h2 h hh (y - x) (Finset.mem_Ico.mpr (by omega))
    have h5 : (h : ℝ) * (2 * α p) * ((y - x : ℕ) : ℝ)
        = h * (2 * α p) * y - h * (2 * α p) * x := by
      rw [Nat.cast_sub hxy.le]; ring
    rw [h5] at h4
    have h6 := circ_sub_le (h * (2 * α p) * y) (h * (2 * α p) * x)
    have : 2 * K / (p : ℝ) = K / p + K / p := by ring
    linarith
  have h7 : (exceptional (α p) p η).card ≤ s.card * (p / L + 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact (Finset.sum_le_sum hcard).trans (by simp)
  have h8 : ((exceptional (α p) p η).card : ℝ) ≤ s.card * ((p : ℝ) / L + 1) := by
    have h9 : ((exceptional (α p) p η).card : ℝ) ≤ s.card * (((p / L : ℕ) : ℝ) + 1) := by
      exact_mod_cast h7
    refine h9.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have := Nat.cast_div_le (α := ℝ) (m := p) (n := L)
    linarith
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hp']
  refine lt_of_le_of_lt h8 ?_
  have h10 : (s.card : ℝ) * ((p : ℝ) / L) ≤ ε / 2 * p := by
    rw [← mul_div_assoc, div_le_iff₀ hL0]
    rw [div_lt_iff₀ hε] at hL
    have : (s.card : ℝ) ≤ ε / 2 * L := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hp'.le]
  have h11 : (s.card : ℝ) < ε / 2 * p := by
    rw [div_lt_iff₀ hε] at h3; nlinarith
  rw [mul_add, mul_one]; linarith

/-! ### The graph -/

/-- The graph on the vertex set `{1, …, p}`. -/
def graph (α d : ℝ) (p : ℕ) : SimpleGraph (Finset.Icc 1 p) where
  Adj u v := u ≠ v ∧ BelowThreshold α d u.1 v.1
  symm := ⟨fun u v h => ⟨h.1.symm, by
    have := h.2
    unfold BelowThreshold at this ⊢
    rwa [show ((v.1 : ℝ) - u.1) ^ 2 = ((u.1 : ℝ) - v.1) ^ 2 by ring]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma belowThreshold_comm (α d : ℝ) (i j : ℕ) :
    BelowThreshold α d i j ↔ BelowThreshold α d j i := by
  unfold BelowThreshold
  rw [show ((i : ℝ) - j) ^ 2 = ((j : ℝ) - i) ^ 2 by ring]

lemma codegree_comm (α d : ℝ) (p i j : ℕ) : codegree α d p i j = codegree α d p j i := by
  unfold codegree
  rw [Set.pair_comm]
  congr 2
  ext t; simp only [simultaneous, Set.mem_ofPred_eq, and_comm]

lemma image_neighborSet (α d : ℝ) (p : ℕ) (u : Finset.Icc 1 p) :
    Subtype.val '' (graph α d p).neighborSet u = simultaneous α d p u.1 u.1 \ {u.1} := by
  ext t
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, graph, simultaneous, Set.mem_sdiff,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, and_self]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨Finset.mem_Icc.mp v.2, (belowThreshold_comm _ _ _ _).mp h2⟩, fun h => h1 ?_⟩
    exact (Subtype.ext h).symm
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨t, Finset.mem_Icc.mpr h1⟩, ⟨fun h => h3 ?_, (belowThreshold_comm _ _ _ _).mp h2⟩, rfl⟩
    exact (congrArg Subtype.val h).symm

/-- `degree` is the degree in `graph`. -/
lemma ncard_neighborSet (α d : ℝ) (p : ℕ) (u : Finset.Icc 1 p) :
    ((graph α d p).neighborSet u).ncard = degree α d p u.1 := by
  rw [degree, ← image_neighborSet, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- `codegree` is the number of common neighbors in `graph`. -/
lemma ncard_commonNeighbors (α d : ℝ) (p : ℕ) (u v : Finset.Icc 1 p) :
    ((graph α d p).commonNeighbors u v).ncard = codegree α d p u.1 v.1 := by
  have h : Subtype.val '' (graph α d p).commonNeighbors u v
      = simultaneous α d p u.1 v.1 \ {u.1, v.1} := by
    rw [SimpleGraph.commonNeighbors, Set.image_inter Subtype.val_injective, image_neighborSet,
      image_neighborSet]
    ext t
    simp only [simultaneous, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, and_self,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    tauto
  rw [codegree, ← h, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- `shortPaths` counts the paths of length at most two in `graph`. -/
theorem ncard_paths (α d : ℝ) (p : ℕ) {u v : Finset.Icc 1 p} (huv : u ≠ v) :
    {w : (graph α d p).Walk u v | w.IsPath ∧ w.length ≤ 2}.ncard = shortPaths α d p u.1 v.1 := by
  classical
  set G := graph α d p with hG
  have hadj : G.Adj u v ↔ u.1 ≠ v.1 ∧ BelowThreshold α d u.1 v.1 := by
    simp only [hG, graph, ne_eq, Subtype.ext_iff]
  set two : G.commonNeighbors u v → G.Walk u v := fun w =>
    .cons (G.mem_commonNeighbors.mp w.2).1 (.cons (G.mem_commonNeighbors.mp w.2).2.symm .nil)
    with htwo
  set one : Set (G.Walk u v) := {w | ∃ h : G.Adj u v, w = .cons h .nil} with hone
  have hset : {w : G.Walk u v | w.IsPath ∧ w.length ≤ 2} = Set.range two ∪ one := by
    ext w
    constructor
    · rintro ⟨hp, hl⟩
      cases w with
      | nil => exact absurd rfl huv
      | cons h w =>
        cases w with
        | nil => exact Or.inr ⟨h, rfl⟩
        | cons h' w =>
          cases w with
          | nil => exact Or.inl ⟨⟨_, G.mem_commonNeighbors.mpr ⟨h, h'.symm⟩⟩, rfl⟩
          | cons h'' w => simp at hl
    · rintro (⟨⟨x, hx⟩, rfl⟩ | ⟨h, rfl⟩)
      · obtain ⟨h1, h2⟩ := G.mem_commonNeighbors.mp hx
        refine ⟨?_, by simp [htwo]⟩
        simp [htwo, SimpleGraph.Walk.cons_isPath_iff, h1.ne, h2.ne', huv]
      · exact ⟨by simp [SimpleGraph.Walk.cons_isPath_iff, huv], by simp⟩
  have hinj : Function.Injective two := by
    intro x y h
    have := congrArg (fun w : G.Walk u v => w.getVert 1) h
    exact Subtype.ext (by simpa [htwo] using this)
  have hdisj : Disjoint (Set.range two) one := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨h, h'⟩
    have := congrArg SimpleGraph.Walk.length h'
    simp [htwo] at this
  have hone1 : one.ncard = if u.1 ≠ v.1 ∧ BelowThreshold α d u.1 v.1 then 1 else 0 := by
    split_ifs with h
    · have : one = {.cons (hadj.mpr h) .nil} := by
        ext w; simp only [hone, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩
      rw [this, Set.ncard_singleton]
    · have : one = ∅ := by
        ext w; simp only [hone, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h', _⟩
        exact h (hadj.mp h')
      rw [this, Set.ncard_empty]
  have hfin1 : one.Finite := by
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rfl
  rw [hset, Set.ncard_union_eq hdisj (Set.finite_range two) hfin1, hone1,
    Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq, ncard_commonNeighbors α d p]
  rfl

/-- The adjacency matrix. -/
noncomputable def adj (α d : ℝ) (p : ℕ) (u v : Finset.Icc 1 p) : ℝ :=
  open scoped Classical in if (graph α d p).Adj u v then 1 else 0

lemma adj_comm (α d : ℝ) (p : ℕ) (u v : Finset.Icc 1 p) : adj α d p u v = adj α d p v u := by
  unfold adj
  by_cases h : (graph α d p).Adj u v
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

lemma sum_adj (α d : ℝ) (p : ℕ) (u : Finset.Icc 1 p) :
    ∑ v, adj α d p u v = degree α d p u.1 := by
  classical
  rw [← ncard_neighborSet, Set.ncard_eq_toFinset_card']
  unfold adj
  rw [Finset.sum_boole]
  congr 2
  ext v; simp

lemma sum_adj_mul (α d : ℝ) (p : ℕ) (u v : Finset.Icc 1 p) :
    ∑ w, adj α d p u w * adj α d p w v = codegree α d p u.1 v.1 := by
  classical
  rw [← ncard_commonNeighbors α d p, Set.ncard_eq_toFinset_card']
  have : ∀ w, adj α d p u w * adj α d p w v
      = if w ∈ (graph α d p).commonNeighbors u v then 1 else 0 := by
    intro w
    rw [adj_comm α d p w v]
    unfold adj
    by_cases h1 : (graph α d p).Adj u w <;> by_cases h2 : (graph α d p).Adj v w <;>
      simp [SimpleGraph.mem_commonNeighbors, h1, h2]
  simp_rw [this]
  rw [Finset.sum_boole]
  congr 2
  ext w; simp

lemma two_edges_induce (α d : ℝ) (p : ℕ) (U : Finset (Finset.Icc 1 p)) :
    2 * ((((graph α d p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard : ℕ) : ℝ)
      = ∑ u ∈ U, ∑ v ∈ U, adj α d p u v := by
  classical
  set H := (graph α d p).induce (U : Set (Finset.Icc 1 p)) with hH
  have h := H.sum_degrees_eq_twice_card_edges
  have h1 : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; rfl
  have h2 : (2 : ℝ) * H.edgeFinset.card = ∑ x, (H.degree x : ℝ) := by exact_mod_cast h.symm
  rw [h1, h2, ← Finset.sum_coe_sort U]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_coe_sort U]
  unfold adj
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  rfl

/-- **Proposition 3**, second part, in uniform form: `|e(U) - d·C(|U|,2)| ≤ ε p |U|`. -/
theorem jumbled_uniform {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ U : Finset (Finset.Icc 1 p),
      |((((graph (α p) d p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard : ℕ) : ℝ)
        - d * (U.card.choose 2 : ℕ)| ≤ ε * p * U.card := by
  classical
  set η := min (ε ^ 2 / 16) 1 with hη
  have hη0 : 0 < η := lt_min (by positivity) one_pos
  have hexc := (exceptional_differences hα hirr hη0).eventually (eventually_le_nhds hη0)
  filter_upwards [hexc, degree_estimate hα hirr hη0, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max (2 / ε ^ 2) (1 / ε))]
    with p hE hdeg hp0 hpbig d hd U
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hcardV : Fintype.card (Finset.Icc 1 p) = p := by simp
  set Q := exceptional (α p) p η with hQ
  rw [div_le_iff₀ hp'] at hE
  set B : Finset.Icc 1 p → Finset.Icc 1 p → ℝ := fun u v => adj (α p) d p u v - d with hB
  set M : Finset.Icc 1 p → Finset.Icc 1 p → ℝ := fun v w => ∑ u, B v u * B u w with hM
  have hBsymm : ∀ u v, B u v = B v u := fun u v => by simp only [hB, adj_comm (α p) d p u v]
  have hBabs : ∀ u v, |B u v| ≤ 1 := by
    intro u v
    have h01 : 0 ≤ adj (α p) d p u v ∧ adj (α p) d p u v ≤ 1 := by
      unfold adj; split_ifs <;> norm_num
    simp only [hB]; rw [abs_le]; constructor <;> linarith [h01.1, h01.2, hd.1, hd.2]
  have hMabs : ∀ v w, |M v w| ≤ p := by
    intro v w
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun u _ => ?_).trans (by simp)
    rw [abs_mul]
    exact (mul_le_mul (hBabs _ _) (hBabs _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  -- good pairs
  have hgood : ∀ v w : Finset.Icc 1 p, v ≠ w → Nat.dist v.1 w.1 ∉ Q → |M v w| ≤ 3 * η * p := by
    intro v w hvw hq
    have hv := v.2
    have hw := w.2
    rw [Finset.mem_Icc] at hv hw
    have hne : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
    have hdist : 1 ≤ Nat.dist v.1 w.1 ∧ Nat.dist v.1 w.1 < p := by
      unfold Nat.dist; omega
    have hC : |(codegree (α p) d p v.1 w.1 : ℝ) / p - d ^ 2| < η := by
      by_contra hcon
      rw [not_lt] at hcon
      apply hq
      rw [hQ, exceptional, Finset.mem_filter]
      refine ⟨Finset.mem_Ico.mpr hdist, d, hd, min v.1 w.1, by omega, by unfold Nat.dist; omega, ?_⟩
      rcases le_total v.1 w.1 with h | h
      · have e1 : min v.1 w.1 = v.1 := min_eq_left h
        have e2 : v.1 + Nat.dist v.1 w.1 = w.1 := by unfold Nat.dist; omega
        rw [e1, e2]; exact hcon
      · have e1 : min v.1 w.1 = w.1 := min_eq_right h
        have e2 : w.1 + Nat.dist v.1 w.1 = v.1 := by unfold Nat.dist; omega
        rw [e1, e2, codegree_comm]; exact hcon
    have hMval : M v w = (codegree (α p) d p v.1 w.1 : ℝ)
        - d * (degree (α p) d p v.1 + degree (α p) d p w.1) + d ^ 2 * p := by
      have h1 : ∀ u, B v u * B u w = adj (α p) d p v u * adj (α p) d p u w
          - d * adj (α p) d p v u - d * adj (α p) d p w u + d ^ 2 := by
        intro u
        simp only [hB, adj_comm (α p) d p u w]; ring
      simp only [hM, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_adj_mul, sum_adj, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]
      ring
    have hdv := hdeg d hd v.1
    have hdw := hdeg d hd w.1
    have hC' : |(codegree (α p) d p v.1 w.1 : ℝ) - d ^ 2 * p| ≤ η * p := by
      have : (codegree (α p) d p v.1 w.1 : ℝ) / p - d ^ 2
          = ((codegree (α p) d p v.1 w.1 : ℝ) - d ^ 2 * p) / p := by field_simp
      rw [this, abs_div, abs_of_pos hp', div_lt_iff₀ hp'] at hC
      exact hC.le
    rw [abs_le] at hdv hdw hC'
    have m1 := mul_le_mul_of_nonneg_left hdv.1 hd.1
    have m2 := mul_le_mul_of_nonneg_left hdv.2 hd.1
    have m3 := mul_le_mul_of_nonneg_left hdw.1 hd.1
    have m4 := mul_le_mul_of_nonneg_left hdw.2 hd.1
    have m5 : d * (η * p) ≤ η * p := mul_le_of_le_one_left (by positivity) hd.2
    rw [hMval, abs_le]
    constructor <;> nlinarith [hC'.1, hC'.2]
  -- row sums
  have hrow : ∀ v, ∑ w, |M v w| ≤ p + 5 * η * p ^ 2 := by
    intro v
    set bad := Finset.univ.filter fun w : Finset.Icc 1 p => Nat.dist v.1 w.1 ∈ Q with hbad
    have hbadcard : (bad.card : ℝ) ≤ 2 * (η * p) := by
      have h1 : bad.card ≤ 2 * Q.card := by
        have h2 : bad.card ≤ ((Q.image fun q => v.1 + q) ∪ (Q.image fun q => v.1 - q)).card := by
          refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
            Subtype.val_injective.injOn
          have hw' : Nat.dist v.1 w.1 ∈ Q := (Finset.mem_filter.mp hw).2
          rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image]
          rcases le_total v.1 w.1 with h | h
          · exact Or.inl ⟨_, hw', by unfold Nat.dist; omega⟩
          · exact Or.inr ⟨_, hw', by unfold Nat.dist; omega⟩
        refine h2.trans ((Finset.card_union_le _ _).trans ?_)
        have a := Finset.card_image_le (s := Q) (f := fun q => v.1 + q)
        have b := Finset.card_image_le (s := Q) (f := fun q => v.1 - q)
        omega
      have h3 : (bad.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast h1
      linarith
    have hpt : ∀ w, |M v w| ≤ (if w = v then (p : ℝ) else 0) + (if w ∈ bad then (p : ℝ) else 0)
        + 3 * η * p := by
      intro w
      have h0 : (0 : ℝ) ≤ 3 * η * p := by positivity
      have hp0' : (0 : ℝ) ≤ p := hp'.le
      by_cases h1 : w = v
      · rw [ite_eq_left h1]
        have := hMabs v w
        split_ifs <;> linarith
      by_cases h2 : w ∈ bad
      · rw [ite_eq_right h1, ite_eq_left h2]
        linarith [hMabs v w]
      rw [ite_eq_right h1, ite_eq_right h2, zero_add, zero_add]
      exact hgood v w (Ne.symm h1) fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    refine (Finset.sum_le_sum fun w _ => hpt w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      hcardV, ite_eq_left (Finset.mem_univ _), nsmul_eq_mul, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hbadcard hp'.le
    nlinarith
  -- the quadratic form
  set X := ∑ u ∈ U, ∑ v ∈ U, B u v with hX
  have hXsq : X ^ 2 ≤ (U.card : ℝ) ^ 2 * (p + 5 * η * p ^ 2) := by
    have h1 : X ^ 2 ≤ U.card * ∑ u ∈ U, (∑ v ∈ U, B u v) ^ 2 := sq_sum_le_card_mul_sum_sq
    have h2 : ∑ u ∈ U, (∑ v ∈ U, B u v) ^ 2 ≤ ∑ u, (∑ v ∈ U, B u v) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h3 : ∑ u, (∑ v ∈ U, B u v) ^ 2 = ∑ v ∈ U, ∑ w ∈ U, M v w := by
      have h : ∀ u, (∑ v ∈ U, B u v) ^ 2 = ∑ v ∈ U, ∑ w ∈ U, B v u * B u w := by
        intro u
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [hBsymm u v]
      simp only [h, hM]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    have h4 : ∑ v ∈ U, ∑ w ∈ U, M v w ≤ ∑ _v ∈ U, ((p : ℝ) + 5 * η * p ^ 2) := by
      refine Finset.sum_le_sum fun v _ => ?_
      refine (Finset.sum_le_sum fun w _ => le_abs_self _).trans ((?_ : _ ≤ _).trans (hrow v))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left (h2.trans (h3.le.trans h4))
      (Nat.cast_nonneg (α := ℝ) U.card)
    exact h1.trans (h5.trans (le_of_eq (by ring)))
  have hXle : |X| ≤ ε * p * U.card := by
    have h1 : (p : ℝ) + 5 * η * p ^ 2 ≤ (ε * p) ^ 2 := by
      have a : 2 / ε ^ 2 ≤ (p : ℝ) := le_trans (le_max_left _ _) hpbig
      rw [div_le_iff₀ (by positivity)] at a
      have b : η ≤ ε ^ 2 / 16 := min_le_left _ _
      have c1 := mul_le_mul_of_nonneg_right b (sq_nonneg (p : ℝ))
      have c2 := mul_le_mul_of_nonneg_left a hp'.le
      have : 0 ≤ (ε * p) ^ 2 := sq_nonneg _
      nlinarith
    have h2 : X ^ 2 ≤ (ε * p * U.card) ^ 2 :=
      hXsq.trans ((mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (le_of_eq (by ring)))
    have h4 := sq_le_sq.mp h2
    rwa [abs_of_nonneg (show 0 ≤ ε * p * U.card by positivity)] at h4
  have hchoose : ((U.card.choose 2 : ℕ) : ℝ) = U.card * (U.card - 1) / 2 := Nat.cast_choose_two ℝ _
  have hsum : 2 * ((((graph (α p) d p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard : ℕ) : ℝ)
      = X + d * U.card ^ 2 := by
    rw [two_edges_induce, hX]
    simp only [hB, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h1ε : 1 ≤ ε * p := by
    have a : 1 / ε ≤ (p : ℝ) := le_trans (le_max_right _ _) hpbig
    rw [div_le_iff₀ hε] at a; linarith
  have hdU : d * U.card ≤ ε * p * U.card :=
    mul_le_mul_of_nonneg_right (le_trans hd.2 h1ε) (Nat.cast_nonneg _)
  have hdU0 : 0 ≤ d * U.card := mul_nonneg hd.1 (Nat.cast_nonneg _)
  rw [hchoose, abs_le]
  rw [abs_le] at hXle
  constructor <;> nlinarith [hXle.1, hXle.2]

/-- **Proposition 3**, formula (9): there are `λ_p = o(p)` with
`|e(U) - d·C(|U|,2)| ≤ λ_p |U|` for every order, threshold and vertex set. -/
theorem jumbled {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀)) (hirr : Irrational α₀) :
    ∃ lam : ℕ → ℝ, Tendsto (fun p => lam p / p) atTop (𝓝 0) ∧
      ∀ p : ℕ, ∀ d ∈ Set.Icc (0 : ℝ) 1, ∀ U : Finset (Finset.Icc 1 p),
        |((((graph (α p) d p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard : ℕ) : ℝ)
          - d * (U.card.choose 2 : ℕ)| ≤ lam p * U.card := by
  set D : (p : ℕ) → ℝ → Finset (Finset.Icc 1 p) → ℝ := fun p d U =>
    |((((graph (α p) d p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard : ℕ) : ℝ)
      - d * (U.card.choose 2 : ℕ)| with hD
  set S : ℕ → Set ℝ := fun p =>
    insert 0 {x | ∃ d ∈ Set.Icc (0 : ℝ) 1, ∃ U, x = D p d U / U.card} with hS
  have hempty : ∀ p d, D p d ∅ = 0 := by
    intro p d
    have h := two_edges_induce (α p) d p ∅
    rw [Finset.sum_empty] at h
    have : ((((graph (α p) d p).induce ((∅ : Finset (Finset.Icc 1 p)) : Set (Finset.Icc 1 p))
        ).edgeSet.ncard : ℕ) : ℝ) = 0 := by linarith
    simp only [hD, this, Finset.card_empty, Nat.choose_zero_succ, Nat.cast_zero, mul_zero,
      sub_zero, abs_zero]
  have hbdd : ∀ p, BddAbove (S p) := by
    intro p
    have hfin : ∀ U : Finset (Finset.Icc 1 p), ∀ d ∈ Set.Icc (0 : ℝ) 1,
        D p d U ≤ ((((graph 0 2 p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard : ℕ) : ℝ)
          + (U.card.choose 2 : ℕ) := by
      intro U d hd
      have hle : (((graph (α p) d p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard)
          ≤ (((graph 0 2 p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard) := by
        refine Set.ncard_le_ncard (SimpleGraph.edgeSet_mono fun u v h => ?_) (Set.toFinite _)
        refine ⟨h.1, ?_⟩
        unfold BelowThreshold
        simp
      have h1 : (((((graph (α p) d p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard) : ℕ) : ℝ)
          ≤ ((((graph 0 2 p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard : ℕ) : ℝ) := by
        exact_mod_cast hle
      have h2 : d * ((U.card.choose 2 : ℕ) : ℝ) ≤ (U.card.choose 2 : ℕ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) hd.2
      have h3 : 0 ≤ d * ((U.card.choose 2 : ℕ) : ℝ) := mul_nonneg hd.1 (Nat.cast_nonneg _)
      simp only [hD]
      rw [abs_le]
      have h4 : (0 : ℝ) ≤ ((((graph (α p) d p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard
          : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith [(Nat.cast_nonneg (U.card.choose 2) : (0 : ℝ) ≤ _)]
    set T : Finset (Finset.Icc 1 p) → ℝ := fun U =>
      (((((graph 0 2 p).induce (U : Set (Finset.Icc 1 p))).edgeSet.ncard : ℕ) : ℝ)
        + (U.card.choose 2 : ℕ)) / U.card with hT
    have hT0 : ∀ U, 0 ≤ T U := fun U => by positivity
    refine ⟨∑ U, T U, ?_⟩
    rintro x (rfl | ⟨d, hd, U, rfl⟩)
    · exact Finset.sum_nonneg fun U _ => hT0 U
    refine le_trans ?_ (Finset.single_le_sum (fun U _ => hT0 U) (Finset.mem_univ U))
    exact div_le_div_of_nonneg_right (hfin U d hd) (Nat.cast_nonneg _)
  refine ⟨fun p => sSup (S p), ?_, fun p d hd U => ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [jumbled_uniform hα hirr (half_pos hε), eventually_gt_atTop 0] with p h hp0
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
    have h0 : 0 ≤ sSup (S p) := le_csSup (hbdd p) (Set.mem_insert _ _)
    have h1 : sSup (S p) ≤ ε / 2 * p := by
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro x (rfl | ⟨d, hd, U, rfl⟩)
      · positivity
      rcases Nat.eq_zero_or_pos U.card with hU | hU
      · rw [hU, Nat.cast_zero, div_zero]; positivity
      rw [div_le_iff₀ (by exact_mod_cast hU)]
      exact h d hd U
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hp']
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right (half_lt_self hε) hp')
  · change D p d U ≤ sSup (S p) * U.card
    rcases Nat.eq_zero_or_pos U.card with hU | hU
    · rw [Finset.card_eq_zero] at hU
      subst hU
      rw [hempty]; simp
    have h : D p d U / U.card ≤ sSup (S p) :=
      le_csSup (hbdd p) (Set.mem_insert_of_mem _ ⟨d, hd, U, rfl⟩)
    rwa [div_le_iff₀ (by exact_mod_cast hU)] at h

/-- **The edge count** `e = d p²/2 + o(p²)`, uniformly in the threshold. -/
theorem edge_count {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1,
      |(((graph (α p) d p).edgeSet.ncard : ℕ) : ℝ) - d * p ^ 2 / 2| ≤ ε * p ^ 2 := by
  filter_upwards [degree_estimate hα hirr hε] with p h d hd
  classical
  set G := graph (α p) d p with hG
  have h1 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; rfl
  have h2 : (2 : ℝ) * G.edgeSet.ncard = ∑ u : Finset.Icc 1 p, (degree (α p) d p u.1 : ℝ) := by
    have h3 : ∀ u : Finset.Icc 1 p, G.degree u = degree (α p) d p u.1 := fun u => by
      rw [← ncard_neighborSet, ← hG, ← SimpleGraph.card_neighborSet_eq_degree,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [h1]
    simp_rw [← h3]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
  have h4 : |∑ u : Finset.Icc 1 p, ((degree (α p) d p u.1 : ℝ) - d * p)| ≤ p * (ε * p) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun (u : Finset.Icc 1 p) _ => h d hd u.1).trans (le_of_eq ?_)
    simp
  rw [Finset.sum_sub_distrib, ← h2, Finset.sum_const, Finset.card_univ] at h4
  have h5 : Fintype.card (Finset.Icc 1 p) = p := by simp
  rw [h5, nsmul_eq_mul, abs_le] at h4
  rw [abs_le]
  have : 0 ≤ ε * (p : ℝ) ^ 2 := by positivity
  constructor <;> nlinarith [h4.1, h4.2]

/-! ## Section 6: varying irrational parameters -/

/-- The parameters of Proposition 4. -/
noncomputable def varying (α : ℝ) (p : ℕ) : ℝ :=
  let b₀ : ℤ := ⌊2 * α⌋
  let ξ : ℝ := Int.fract (2 * α)
  let L : ℕ := Nat.findGreatest (fun L => L ! ≤ Nat.sqrt p) p
  let N : ℕ := 1 + (p - 1 + (Nat.factorial L - 1)) / Nat.factorial L * Nat.factorial L
  let a : ℕ := ⌊(L : ℝ) * ξ⌋₊ * ((N - 1) / L)
  if p = 0 then α else ((b₀ : ℝ) + (a : ℝ) / N) / 2 + √2 / p ^ 3

/-- **Proposition 4.** For every irrational `α` there are irrationals `α_p → α` for which every
pair has `p d² + o(p)` common neighbors, uniformly in the threshold. -/
theorem varying_parameters {α : ℝ} (hα : Irrational α) :
    ∃ αp : ℕ → ℝ, (∀ p, Irrational (αp p)) ∧ Tendsto αp atTop (𝓝 α) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, ∀ d ∈ Set.Icc (0 : ℝ) 1,
        ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ p →
          |(codegree (αp p) d p i j : ℝ) / p - d ^ 2| ≤ ε := by
  set b₀ : ℤ := ⌊2 * α⌋ with hb₀
  set ξ : ℝ := Int.fract (2 * α) with hξ
  set L : ℕ → ℕ := fun p => Nat.findGreatest (fun L => L ! ≤ Nat.sqrt p) p with hL
  set N : ℕ → ℕ := fun p =>
    1 + (p - 1 + (Nat.factorial (L p) - 1)) / Nat.factorial (L p) * Nat.factorial (L p) with hN
  set a : ℕ → ℕ := fun p => ⌊(L p : ℝ) * ξ⌋₊ * ((N p - 1) / L p) with ha
  have hval : ∀ p, p ≠ 0 → varying α p = ((b₀ : ℝ) + (a p : ℝ) / N p) / 2 + √2 / p ^ 3 := by
    intro p hp
    simp only [varying, ite_eq_right hp, hb₀, ha, hN, hL, hξ]
  have hirr : ∀ p, Irrational (varying α p) := by
    intro p
    by_cases hp : p = 0
    · simpa [varying, hp] using hα
    rw [hval p hp]
    have h1 : Irrational (√2 / (p : ℝ) ^ 3) := by
      have := irrational_sqrt_two.div_natCast (pow_ne_zero 3 hp)
      simpa using this
    have h2 : ((b₀ : ℝ) + (a p : ℝ) / N p) / 2 = (((b₀ + (a p : ℚ) / N p) / 2 : ℚ) : ℝ) := by
      push_cast; ring
    rw [h2]
    exact h1.ratCast_add _
  have hξ0 : 0 < ξ := by
    have h2 : Irrational (2 * α) := by simpa using hα.natCast_mul two_ne_zero
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_
    exact h2.ne_int ⌊2 * α⌋ (by
      have := Int.floor_add_fract (2 * α)
      rw [← hξ, ← h] at this
      linarith)
  have hξ1 : ξ < 1 := Int.fract_lt_one _
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M => ⟨M * M, fun p hp => Nat.le_sqrt.mpr hp⟩
  have hLinf : Tendsto L atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [hsqrt.eventually_ge_atTop (M !), eventually_ge_atTop M] with p h1 h2
    exact Nat.le_findGreatest h2 h1
  have hprops : ∀ᶠ p : ℕ in atTop, p ≤ N p ∧ (N p - p : ℕ) ≤ Nat.sqrt p ∧
      (L p) ! ∣ N p - 1 ∧ 1 ≤ L p := by
    filter_upwards [hLinf.eventually_ge_atTop 1, eventually_ge_atTop 1,
      hsqrt.eventually_ge_atTop 1] with p h1 h2 h3
    have hfac : (L p) ! ≤ Nat.sqrt p :=
      Nat.findGreatest_spec (P := fun L => L ! ≤ Nat.sqrt p) (m := 0) (Nat.zero_le _)
        (by simpa using h3)
    have hpos := Nat.factorial_pos (L p)
    set f := (L p) ! with hf
    have hN' : N p = 1 + (p - 1 + (f - 1)) / f * f := rfl
    have h4 := Nat.div_add_mod (p - 1 + (f - 1)) f
    have h5 := Nat.mod_lt (p - 1 + (f - 1)) hpos
    rw [mul_comm] at h4
    refine ⟨by omega, by omega, ?_, h1⟩
    rw [hN', Nat.add_sub_cancel_left]
    exact Nat.dvd_mul_left _ _
  have hNp : Tendsto (fun p => (N p : ℝ) / p) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℕ => 1 + (√(p : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using ((Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hprops, eventually_gt_atTop 0] with p h hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      rw [le_div_iff₀ hp', one_mul]; exact_mod_cast h.1
    · filter_upwards [hprops, eventually_gt_atTop 0] with p h hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have h2 : (N p : ℝ) ≤ p + √(p : ℝ) := by
        have h3 : N p ≤ p + Nat.sqrt p := by have := h.2.1; omega
        have h4 : (N p : ℝ) ≤ p + Nat.sqrt p := by exact_mod_cast h3
        exact h4.trans (add_le_add le_rfl Real.nat_sqrt_le_real_sqrt)
      rw [div_le_iff₀ hp']
      have h5 : (√(p : ℝ))⁻¹ * p = √(p : ℝ) := by
        rw [inv_mul_eq_div, Real.div_sqrt]
      linarith
  have haN : Tendsto (fun p => (a p : ℝ) / N p) atTop (𝓝 ξ) := by
    have h1 : Tendsto (fun p => (⌊ξ * (L p : ℝ)⌋₊ : ℝ) / (L p : ℝ)) atTop (𝓝 ξ) :=
      (tendsto_nat_floor_mul_div_atTop hξ0.le).comp (tendsto_natCast_atTop_atTop.comp hLinf)
    have h2 : Tendsto (fun p => 1 - ((N p : ℝ))⁻¹) atTop (𝓝 1) := by
      have h3 : Tendsto (fun p => (N p : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
        filter_upwards [hprops] with p h using by exact_mod_cast h.1
      simpa using h3.inv_tendsto_atTop.const_sub 1
    have := h1.mul h2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hprops, eventually_gt_atTop 0] with p h hp
    have hL0 : L p ≠ 0 := by have := h.2.2.2; omega
    have hdvd : L p ∣ N p - 1 := (Nat.dvd_factorial (by omega) le_rfl).trans h.2.2.1
    have hN0 : N p ≠ 0 := by have := h.1; omega
    have h4 : (a p : ℝ) = ⌊(L p : ℝ) * ξ⌋₊ * (((N p : ℝ) - 1) / L p) := by
      simp only [ha]
      rw [Nat.cast_mul, Nat.cast_div hdvd (by exact_mod_cast hL0), Nat.cast_sub (by omega),
        Nat.cast_one]
    have h5 : (N p : ℝ) ≠ 0 := by exact_mod_cast hN0
    have h6 : (L p : ℝ) ≠ 0 := by exact_mod_cast hL0
    rw [h4, mul_comm ξ]
    field_simp
  have htend : Tendsto (varying α) atTop (𝓝 α) := by
    have h1 : Tendsto (fun p : ℕ => √2 / (p : ℝ) ^ 3) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (α := ℝ) three_ne_zero).comp
        tendsto_natCast_atTop_atTop).const_div_atTop _
    have h2 := ((haN.const_add (b₀ : ℝ)).div_const 2).add h1
    have h3 : ((b₀ : ℝ) + ξ) / 2 + 0 = α := by
      rw [hb₀, hξ, Int.floor_add_fract]; ring
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    rw [hval p (by omega)]
  refine ⟨varying α, hirr, htend, fun ε hε => ?_⟩
  obtain ⟨s, hs0, hs⟩ := truncation (show 0 < ε / 4 by positivity)
  set n : ℝ := s.card + 1 with hn
  have hn0 : 0 < n := by positivity
  set δ := ε / (2 * n) with hδ
  have hδ0 : 0 < δ := by positivity
  have hfreq : ∀ᶠ p : ℕ in atTop, ∀ h ∈ s, ∀ q : ℕ, 1 ≤ q → q < p →
      ‖∑ t ∈ Finset.Icc 1 p, e (t * (h * (2 * varying α p * q)))‖ ≤ δ * p := by
    rw [eventually_all_finset]
    intro h hh
    have hh0 : h ≠ 0 := fun h0 => hs0 (h0 ▸ hh)
    have hhabs : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh0
    have hbig : ∀ᶠ p : ℕ in atTop, (Nat.sqrt p : ℝ) + p * (4 * π * √2 * |(h : ℝ)| / p) ≤ δ * p := by
      have h1 : Tendsto (fun p : ℕ => (√(p : ℝ))⁻¹ + (4 * π * √2 * |(h : ℝ)|) / p) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_sqrt_atTop.comp
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop).add
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (4 * π * √2 * |(h : ℝ)|))
      filter_upwards [h1.eventually (eventually_le_nhds hδ0), eventually_gt_atTop 0] with p h2 hp
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have h3 := mul_le_mul_of_nonneg_right h2 hp'.le
      rw [add_mul, inv_mul_eq_div, Real.div_sqrt] at h3
      have h4 : (p : ℝ) * (4 * π * √2 * |(h : ℝ)| / p) = 4 * π * √2 * |(h : ℝ)| / p * p :=
        mul_comm _ _
      linarith [Real.nat_sqrt_le_real_sqrt (a := p)]
    filter_upwards [hprops, hbig, hLinf.eventually_ge_atTop h.natAbs,
      (hLinf.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / ξ))),
      eventually_gt_atTop 0] with p hP hb hLh hLξ hp q hq1 hqp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hL0 : L p ≠ 0 := by have := hP.2.2.2; omega
    have hN0 : 0 < N p := by have := hP.1; omega
    set m := ⌊(L p : ℝ) * ξ⌋₊ with hm
    have hm1 : 1 ≤ m := by
      refine Nat.le_floor ?_
      rw [div_le_iff₀ hξ0] at hLξ
      simpa using hLξ
    have hmL : m ≤ L p := by
      refine Nat.floor_le_of_le ?_
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hξ1.le
    -- coprimality
    have hcopN : Nat.Coprime (L p) ! (N p) := by
      have h1 : N p = (N p - 1) + 1 := by omega
      rw [h1]
      obtain ⟨c, hc⟩ := hP.2.2.1
      rw [hc, add_comm, Nat.coprime_add_mul_left_right]
      exact Nat.coprime_one_right _
    have hmcop : Nat.Coprime m (N p) :=
      hcopN.coprime_dvd_left (Nat.dvd_factorial (by omega) hmL)
    have hhcop : Nat.Coprime h.natAbs (N p) :=
      hcopN.coprime_dvd_left (Nat.dvd_factorial (by omega) hLh)
    have hmcop2 : Nat.Coprime ((N p - 1) / L p) (N p) := by
      have hdvd : L p ∣ N p - 1 := (Nat.dvd_factorial (by omega) le_rfl).trans hP.2.2.1
      have h2 : (N p - 1) / L p ∣ N p - 1 := Nat.div_dvd_of_dvd hdvd
      refine Nat.Coprime.coprime_dvd_left h2 ?_
      have h1 : N p = (N p - 1) + 1 := by omega
      conv_rhs => rw [h1]
      rw [Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    have hacop : Nat.Coprime (a p) (N p) := Nat.Coprime.mul_left hmcop hmcop2
    -- the complete sum vanishes
    set z : ℤ := h * (a p : ℤ) * (q : ℤ) with hz
    have hndvd : ¬ N p ∣ z.natAbs := by
      intro hd
      have h1 : z.natAbs = h.natAbs * a p * q := by
        simp [hz, Int.natAbs_mul]
      rw [h1] at hd
      have h2 : Nat.Coprime (N p) (h.natAbs * a p) := (Nat.Coprime.mul_left hhcop hacop).symm
      have h3 : N p ∣ q := h2.dvd_of_dvd_mul_left hd
      have h4 := Nat.le_of_dvd (by omega) h3
      have := hP.1
      omega
    set x : ℝ := (z : ℝ) / N p with hx
    have hN' : (N p : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    have hex : e x ≠ 1 := by
      intro hc
      unfold e at hc
      rw [Complex.exp_eq_one_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have h1 : (2 * π * x : ℝ) = k * (2 * π) := by
        have := congrArg Complex.im hk
        simpa using this
      have h2 : x = k := by
        have := pi_pos
        nlinarith [mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
          (show (2 * π) * x = (2 * π) * k by linarith)]
      have h3 : (z : ℝ) = k * N p := by
        rw [hx, div_eq_iff hN'] at h2; exact h2
      have h4 : z = k * (N p : ℤ) := by exact_mod_cast h3
      apply hndvd
      rw [h4, Int.natAbs_mul]
      simp
    have hfull : ∑ t ∈ Finset.Icc 1 (N p), e (t * x) = 0 := by
      have h1 : ∑ t ∈ Finset.Icc 1 (N p), e (t * x) = e x * ∑ s ∈ Finset.range (N p), e x ^ s := by
        rw [sum_Icc_eq_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← e_nat_mul, ← e_add]; congr 1; push_cast; ring
      have h2 : e x ^ N p = 1 := by
        rw [← e_nat_mul, hx, mul_div_cancel₀ _ hN', e_int]
      rw [h1, geom_sum_eq hex, h2, sub_self, zero_div, mul_zero]
    have htrunc : ‖∑ t ∈ Finset.Icc 1 p, e (t * x)‖ ≤ Nat.sqrt p := by
      rw [sum_Icc_eq_range] at hfull ⊢
      have h1 := Finset.sum_range_add (fun s => e (((s + 1 : ℕ) : ℝ) * x)) p (N p - p)
      rw [Nat.add_sub_cancel' hP.1, hfull] at h1
      rw [eq_neg_of_add_eq_zero_left h1.symm, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast hP.2.1
    -- replace a/N by 2α_p
    have hpert : ∀ t ∈ Finset.Icc 1 p,
        ‖e (t * (h * (2 * varying α p * q))) - e (t * x)‖ ≤ 4 * π * √2 * |(h : ℝ)| / p := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      set w : ℝ := (h : ℝ) * (2 * √2 / p ^ 3) * q * t with hw
      have h1 : (t : ℝ) * (h * (2 * varying α p * q))
          = t * x + w + ((h * b₀ * q * t : ℤ) : ℝ) := by
        rw [hval p (by omega), hx, hw, hz]; push_cast; ring
      rw [h1, e_add, e_int, mul_one, e_add]
      have h2 : e (t * x) * e w - e (t * x) = e (t * x) * (e w - 1) := by ring
      rw [h2, norm_mul, norm_e, one_mul]
      have h3 : ‖e w - 1‖ ≤ 2 * π * |w| := by
        unfold e
        rw [mul_comm]
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      refine h3.trans ?_
      have h4 : |w| ≤ |(h : ℝ)| * (2 * √2) / p := by
        have hq' : (q : ℝ) ≤ p := by exact_mod_cast hqp.le
        have ht' : (t : ℝ) ≤ p := by exact_mod_cast ht.2
        have h5 : |w| = |(h : ℝ)| * (2 * √2 / p ^ 3) * q * t := by
          rw [hw, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * √2 / p ^ 3), Nat.abs_cast, Nat.abs_cast]
        rw [h5]
        have h6 : |(h : ℝ)| * (2 * √2 / p ^ 3) * q * t
            ≤ |(h : ℝ)| * (2 * √2 / p ^ 3) * p * p := by
          gcongr
        refine h6.trans (le_of_eq ?_)
        field_simp
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
      ring
    have hdiff : ‖∑ t ∈ Finset.Icc 1 p, e (t * (h * (2 * varying α p * q)))
        - ∑ t ∈ Finset.Icc 1 p, e (t * x)‖ ≤ p * (4 * π * √2 * |(h : ℝ)| / p) := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpert).trans (le_of_eq ?_))
      simp
    have := norm_le_norm_add_norm_sub' (∑ t ∈ Finset.Icc 1 p, e (t * (h * (2 * varying α p * q))))
      (∑ t ∈ Finset.Icc 1 p, e (t * x))
    linarith
  filter_upwards [hfreq, codegree_estimate htend hα (show 0 < ε / 4 by positivity),
    eventually_gt_atTop 0] with p h1 h2 hp d hd i j hi hij hj
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set q := j - i with hq
  have hjq : (j : ℝ) - i = q := by rw [hq, Nat.cast_sub hij.le]
  have h3 := h2 d hd i j
  rw [hjq] at h3
  have h4 := hs d hd (2 * varying α p * q) (((i : ℝ) + j) / 2) p
  have h5 : ∑ h ∈ s, ‖∑ t ∈ Finset.Icc 1 p, e (t * (h * (2 * varying α p * q)))‖
      ≤ ε / 2 * p := by
    have h6 := Finset.sum_le_sum fun h hh => h1 h hh q (by omega) (by omega)
    rw [Finset.sum_const, nsmul_eq_mul] at h6
    refine h6.trans ?_
    have h7 : (s.card : ℝ) * δ ≤ ε / 2 := by
      have h8 : n * δ = ε / 2 := by rw [hδ]; field_simp
      have h9 : (s.card : ℝ) ≤ n := by rw [hn]; linarith
      exact (mul_le_mul_of_nonneg_right h9 hδ0.le).trans h8.le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h7 hp'.le
  have h10 := abs_sub_le (codegree (varying α p) d p i j : ℝ)
    (∑ t ∈ Finset.Icc 1 p, F d (2 * varying α p * q * ((t : ℝ) - ((i : ℝ) + j) / 2))) (d ^ 2 * p)
  have h11 : (codegree (varying α p) d p i j : ℝ) / p - d ^ 2
      = ((codegree (varying α p) d p i j : ℝ) - d ^ 2 * p) / p := by field_simp
  rw [h11, abs_div, abs_of_pos hp', div_le_iff₀ hp']
  linarith

/-- With the parameters of Proposition 4 and a fixed `ε > 0`, the threshold `d = c^{-1/2} + ε < 1`
gives at least `k` short paths between every pair at all large orders `p = ⌊ck⌋`. -/
theorem varying_parameters_paths {α c ε : ℝ} (hα : Irrational α) (hc : 1 < c) (hε : 0 < ε)
    (hd : 1 / √c + ε < 1) :
    ∃ αp : ℕ → ℝ, (∀ p, Irrational (αp p)) ∧ Tendsto αp atTop (𝓝 α) ∧
      ∀ᶠ k : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ ⌊c * k⌋₊ →
        k ≤ shortPaths (αp ⌊c * k⌋₊) (1 / √c + ε) ⌊c * k⌋₊ i j := by
  obtain ⟨αp, h1, h2, h3⟩ := varying_parameters hα
  refine ⟨αp, h1, h2, ?_⟩
  have hc0 : 0 < c := by linarith
  set d₀ := 1 / √c with hd₀
  have h00 : 0 < d₀ := by positivity
  have hsq : d₀ ^ 2 = 1 / c := by rw [hd₀, div_pow, Real.sq_sqrt hc0.le, one_pow]
  set d := d₀ + ε with hdd
  set δ := d ^ 2 - 1 / c with hδ
  have hδ0 : 0 < δ := by
    have : d₀ ^ 2 < d ^ 2 := by rw [hdd]; nlinarith
    rw [hδ]; linarith
  have hp : Tendsto (fun k : ℕ => ⌊c * k⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
  filter_upwards [hp.eventually (h3 (δ / 2) (half_pos hδ0)),
    hp.eventually (eventually_two_le (half_pos hδ0)), hp.eventually (eventually_gt_atTop 0)]
    with k h4 h5 h6 i j hi hij hj
  set p := ⌊c * k⌋₊ with hpdef
  have hp' : (0 : ℝ) < p := by exact_mod_cast h6
  have h7 := h4 d ⟨by linarith, hd.le⟩ i j hi hij hj
  have h8 : c * k < p + 1 := Nat.lt_floor_add_one _
  have h9 : (k : ℝ) - 1 / c ≤ 1 / c * p := by
    have := mul_le_mul_of_nonneg_left (show c * k - 1 ≤ (p : ℝ) by linarith)
      (show (0 : ℝ) ≤ 1 / c by positivity)
    have e : 1 / c * (c * k - 1) = k - 1 / c := by field_simp
    linarith
  have h10 : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc.le
  have h11 : (1 / c + δ / 2) * p ≤ codegree (αp p) d p i j := by
    have h12 := (abs_le.mp h7).1
    have : 1 / c + δ / 2 ≤ (codegree (αp p) d p i j : ℝ) / p := by
      have : d ^ 2 = 1 / c + δ := by rw [hδ]; ring
      linarith
    rwa [le_div_iff₀ hp'] at this
  have h13 : (k : ℝ) < codegree (αp p) d p i j + 1 := by
    have : 0 < 1 / c := by positivity
    linarith
  have h14 : k ≤ codegree (αp p) d p i j := by
    have : k < codegree (αp p) d p i j + 1 := by exact_mod_cast h13
    omega
  exact h14.trans (codegree_bounds (αp p) d p i j).2.2.1

/-! ## Section 7: the two printed bounds -/

lemma exists_deviation {α d : ℝ} (hα : Irrational α) (hd0 : 0 < d) (hd1 : d < 1)
    {f : ℕ → ℝ} (hf : Tendsto (fun n => f n / n) atTop (𝓝 0)) (σ : Bool) :
    ∃ n i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
      if σ then d ^ 2 * n + f n < codegree α d n i j
      else (codegree α d n i j : ℝ) < d ^ 2 * n - f n := by
  have hA := halfPeriodBias_pos hd0 hd1
  obtain ⟨⟨L, hL, wL⟩, ⟨U, hU, wU⟩⟩ := both_signs (c := 2) hα hd0 hd1 one_lt_two
  have hp : Tendsto (fun k : ℕ => ⌊(2 : ℝ) * k⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hf' := (hf.comp hp).eventually
    (eventually_lt_nhds (show 0 < halfPeriodBias d / 5 by linarith))
  cases σ
  · obtain ⟨k, i, j, hk, hn, _, h2, _⟩ := wL
    obtain ⟨n, a1, a2⟩ := ((h2.eventually (eventually_lt_nhds
      (show L < d ^ 2 - halfPeriodBias d / 5 by linarith))).and (hk.eventually hf')).exists
    obtain ⟨b1, b2, b3, b4⟩ := hn n
    refine ⟨_, i n, j n, b2, b3, b4, ?_⟩
    have hp' : (0 : ℝ) < ⌊(2 : ℝ) * k n⌋₊ := by
      exact_mod_cast (show 0 < ⌊(2 : ℝ) * k n⌋₊ by omega)
    rw [div_lt_iff₀ hp'] at a1
    rw [Function.comp_apply, div_lt_iff₀ hp'] at a2
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  · obtain ⟨k, i, j, hk, hn, _, h2, _⟩ := wU
    obtain ⟨n, a1, a2⟩ := ((h2.eventually (eventually_gt_nhds
      (show d ^ 2 + halfPeriodBias d / 5 < U by linarith))).and (hk.eventually hf')).exists
    obtain ⟨b1, b2, b3, b4⟩ := hn n
    refine ⟨_, i n, j n, b2, b3, b4, ?_⟩
    have hp' : (0 : ℝ) < ⌊(2 : ℝ) * k n⌋₊ := by
      exact_mod_cast (show 0 < ⌊(2 : ℝ) * k n⌋₊ by omega)
    rw [lt_div_iff₀ hp'] at a1
    rw [Function.comp_apply, div_lt_iff₀ hp'] at a2
    simp only [↓reduceIte]
    linarith

/-- The upper bound `C_n(i,j) ≤ δ²n + o(n)` printed by Thomason (Theorem 5.3) is false for every
irrational `α` and every fixed `δ ∈ (0,1)`. -/
theorem not_upper_bound {α d : ℝ} (hα : Irrational α) (hd0 : 0 < d) (hd1 : d < 1) :
    ¬ ∃ f : ℕ → ℝ, Tendsto (fun n => f n / n) atTop (𝓝 0) ∧
      ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n → (codegree α d n i j : ℝ) ≤ d ^ 2 * n + f n := by
  rintro ⟨f, hf, h⟩
  obtain ⟨n, i, j, h1, h2, h3, h4⟩ := exists_deviation hα hd0 hd1 hf true
  exact absurd (h n i j h1 h2 h3) (not_le.mpr h4)

/-- The bound `|C_n(i,j) - δ²n| ≤ f(n) = o(n)` (Bollobás, Theorem 13.17) is false for every
irrational `α` and every fixed `δ ∈ (0,1)`, even if `f` is allowed to depend on `δ`. -/
theorem not_two_sided_bound {α d : ℝ} (hα : Irrational α) (hd0 : 0 < d) (hd1 : d < 1) :
    ¬ ∃ f : ℕ → ℝ, Tendsto (fun n => f n / n) atTop (𝓝 0) ∧
      ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n → |(codegree α d n i j : ℝ) - d ^ 2 * n| ≤ f n := by
  rintro ⟨f, hf, h⟩
  refine not_upper_bound hα hd0 hd1 ⟨f, hf, fun n i j h1 h2 h3 => ?_⟩
  linarith [(abs_le.mp (h n i j h1 h2 h3)).2]

/-! ## The summary statement -/

/-- Theorem 1 and the Corollary: for every irrational `α`, at every threshold both deviations
occur for arbitrarily large orders, for all three counts; and in the range of the paper there is a
slack `ε₀` for which the graph fails to have `k` short paths between every pair. -/
theorem codegree_deviations_and_short_paths :
    (∀ α d c : ℝ, Irrational α → 0 < d → d < 1 → 1 < c →
      0 < halfPeriodBias d ∧
      ∀ η : ℝ, 0 < η →
        (HasArbitrarilyLargePairs c fun _ p i j =>
          AllThreeRatesSatisfy α d p i j fun x => x < d ^ 2 - 2 * halfPeriodBias d / 5 + η) ∧
        (HasArbitrarilyLargePairs c fun _ p i j =>
          AllThreeRatesSatisfy α d p i j fun x => d ^ 2 + 2 * halfPeriodBias d / 5 - η < x)) ∧
    ∀ c : ℝ, 1 < c → c < (3 + Real.sqrt 5) / 2 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ 1 / Real.sqrt c + ε₀ < 1 ∧
      ∀ α : ℝ, Irrational α →
        HasArbitrarilyLargePairs c fun k p i j =>
          ∀ d : ℝ, d ≤ 1 / Real.sqrt c + ε₀ → shortPaths α d p i j < k := by
  refine ⟨fun α d c hα hd0 hd1 hc => ⟨halfPeriodBias_pos hd0 hd1, fun η hη => ?_⟩,
    fun c hc _ => ⟨slack c, corollary hc⟩⟩
  obtain ⟨⟨L, hL, wL⟩, ⟨U, hU, wU⟩⟩ := both_signs hα hd0 hd1 hc
  exact ⟨large_pairs_of_witness (eventually_lt_nhds (by linarith)) wL,
    large_pairs_of_witness (eventually_gt_nhds (by linarith)) wU⟩

/-! ### Further statements -/

section Further
open Filter Topology Real

/-- Admissible pairs of difference `q (n + N)` at the orders built from `S`, with limit `L`. -/
def SameDiff (α d c : ℝ) (q : ℕ → ℕ) (a : ℕ → ℤ) (S L : ℝ) : Prop :=
  ∃ N : ℕ, ∃ k i j : ℕ → ℕ, Tendsto k atTop atTop ∧
    (∀ n, k n = ⌊S / (c * |2 * α * q (n + N) - a (n + N)|)⌋₊) ∧
    (∀ n, j n = i n + q (n + N)) ∧
    (∀ n, k n < ⌊c * k n⌋₊ ∧ 1 ≤ i n ∧ i n < j n ∧ j n ≤ ⌊c * k n⌋₊) ∧
    Tendsto (fun n => ((simultaneous α d ⌊c * k n⌋₊ (i n) (j n)).ncard : ℝ) / ⌊c * k n⌋₊)
      atTop (𝓝 L) ∧
    Tendsto (fun n => (codegree α d ⌊c * k n⌋₊ (i n) (j n) : ℝ) / ⌊c * k n⌋₊) atTop (𝓝 L) ∧
    Tendsto (fun n => (shortPaths α d ⌊c * k n⌋₊ (i n) (j n) : ℝ) / ⌊c * k n⌋₊) atTop (𝓝 L)

lemma sameDiff_of_sequence {α d c σ b S : ℝ} (hα : Irrational α) (hd0 : 0 < d) (hd1 : d < 1)
    (hc : 1 < c) (hσ : σ = 1 ∨ σ = -1) (hS : 1 < S)
    {q : ℕ → ℕ} {a : ℕ → ℤ} (hmono : StrictMono q) (hq1 : ∀ n, 1 ≤ q n)
    (he0 : ∀ n, 0 < |2 * α * q n - a n|) (heq : ∀ n, |2 * α * q n - a n| * q n < 1)
    (hsign : ∀ n, 2 * α * q n - a n = σ * |2 * α * q n - a n|)
    (hpar : ∀ n, ∃ z : ℤ, -((a n : ℝ) * q n) / 2 = b + z) :
    SameDiff α d c q a S (d ^ 2 + (∫ y in (b - S / 2)..(b + S / 2), g d y) / S) := by
  set ee : ℕ → ℝ := fun n => 2 * α * q n - a n with hee
  have hS0 : 0 < S := by linarith
  have hc0 : 0 < c := by linarith
  have hqinf : Tendsto (fun n => (q n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have habs : Tendsto (fun n => |ee n|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hqinf.inv_tendsto_atTop
    have hq : (0 : ℝ) < q n := by exact_mod_cast hq1 n
    change |ee n| ≤ (q n : ℝ)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ hq]
    exact (heq n).le
  have hinv : Tendsto (fun n => |ee n|⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨habs, Eventually.of_forall he0⟩).inv_tendsto_nhdsGT_zero
  set k : ℕ → ℕ := fun n => ⌊S / (c * |ee n|)⌋₊ with hk
  set p : ℕ → ℕ := fun n => ⌊c * k n⌋₊ with hp
  set i : ℕ → ℕ := fun n => (p n + 1 - q n) / 2 with hi
  set j : ℕ → ℕ := fun n => i n + q n with hj
  have hkinf : Tendsto k atTop atTop := by
    have h1 : Tendsto (fun n => S / (c * |ee n|)) atTop atTop := by
      have := hinv.const_mul_atTop (show 0 < S / c by positivity)
      refine this.congr fun n => ?_
      rw [div_mul_eq_div_div, div_eq_mul_inv (S / c)]
    exact tendsto_nat_floor_atTop.comp h1
  have hpbounds : ∀ n, (p n : ℝ) ≤ S / |ee n| ∧ S / |ee n| - (c + 1) < p n := by
    intro n
    have h0 : 0 < |ee n| := he0 n
    have hk1 : (k n : ℝ) ≤ S / (c * |ee n|) := Nat.floor_le (div_nonneg hS0.le (by positivity))
    have hk2 : S / (c * |ee n|) < k n + 1 := Nat.lt_floor_add_one _
    have hp1 : (p n : ℝ) ≤ c * k n := Nat.floor_le (by positivity)
    have hp2 : c * k n < p n + 1 := Nat.lt_floor_add_one _
    have hid : c * (S / (c * |ee n|)) = S / |ee n| := by
      rw [div_mul_eq_div_div_swap]; exact mul_div_cancel₀ _ hc0.ne'
    have m1 := mul_le_mul_of_nonneg_left hk1 hc0.le
    have m2 := mul_lt_mul_of_pos_left hk2 hc0
    rw [hid] at m1 m2
    constructor <;> linarith
  have hpq : Tendsto (fun n => (p n : ℝ) - q n) atTop atTop := by
    have h1 : Tendsto (fun n => (S - 1) * |ee n|⁻¹ + -(c + 1)) atTop atTop :=
      (hinv.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun n => ?_) h1
    have h0 : 0 < |ee n| := he0 n
    have h2 : (q n : ℝ) < |ee n|⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ h0, mul_comm]; exact heq n
    have h3 := (hpbounds n).2
    rw [div_eq_mul_inv] at h3
    linarith
  have hpinf : Tendsto (fun n => (p n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      have : (0 : ℝ) ≤ q n := Nat.cast_nonneg _
      linarith) hpq
  have hpnat : Tendsto p atTop atTop := tendsto_natCast_atTop_iff.mp hpinf
  have hpe : Tendsto (fun n => (p n : ℝ) * |ee n|) atTop (𝓝 S) := by
    have h1 : Tendsto (fun n => S - (c + 1) * |ee n|) atTop (𝓝 S) := by
      simpa using (habs.const_mul (c + 1)).const_sub S
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
      (fun n => ?_)
    · have h0 : 0 < |ee n| := he0 n
      have := mul_le_mul_of_nonneg_right (hpbounds n).2.le h0.le
      rw [sub_mul, div_mul_cancel₀ _ h0.ne'] at this
      exact this
    · have h0 : 0 < |ee n| := he0 n
      have := mul_le_mul_of_nonneg_right (hpbounds n).1 h0.le
      rwa [div_mul_cancel₀ _ h0.ne'] at this
  set f : ℝ → ℝ := fun x => g d (b + σ * S * (x - 1 / 2)) with hf
  have hfc : Continuous f := (continuous_g d).comp (by fun_prop)
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hflip : ∀ x y, |f x - f y| ≤ S * |x - y| := by
    intro x y
    refine (g_lipschitz d _ _).trans (le_of_eq ?_)
    rw [show b + σ * S * (x - 1 / 2) - (b + σ * S * (y - 1 / 2)) = σ * S * (x - y) by ring,
      abs_mul, abs_mul, hσ1, one_mul, abs_of_pos hS0]
  have hint : ∫ x in (0 : ℝ)..1, f x = (∫ y in (b - S / 2)..(b + S / 2), g d y) / S := by
    have h1 : ∫ x in (0 : ℝ)..1, g d (S * x + (b - S / 2))
        = (∫ y in (b - S / 2)..(b + S / 2), g d y) / S := by
      rw [intervalIntegral.integral_comp_mul_add (g d) hS0.ne', smul_eq_mul, inv_mul_eq_div]
      congr 2 <;> ring
    rw [← h1]
    rcases hσ with h | h
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hf, h]; congr 1; ring
    · have h2 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
        (fun x => g d (S * x + (b - S / 2))) 1
      rw [sub_self, sub_zero] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hf, h]; congr 1; ring
  -- eventual facts about the pair
  have hgood : ∀ᶠ n in atTop, q n < p n ∧ 0 < p n ∧ k n < p n := by
    filter_upwards [hpq.eventually_gt_atTop 0, hkinf.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop.comp hkinf).eventually_ge_atTop (2 / (c - 1))] with n h1 h2 h3
    have h4 : q n < p n := by
      have : (q n : ℝ) < p n := by linarith
      exact_mod_cast this
    refine ⟨h4, by omega, ?_⟩
    have h5 : c * k n < p n + 1 := Nat.lt_floor_add_one _
    rw [Function.comp_apply, div_le_iff₀ (by linarith)] at h3
    have : (k n : ℝ) < p n := by nlinarith
    exact_mod_cast this
  have hlim : Tendsto (fun n => ((simultaneous α d (p n) (i n) (j n)).ncard : ℝ) / p n) atTop
      (𝓝 (d ^ 2 + (∫ y in (b - S / 2)..(b + S / 2), g d y) / S)) := by
    have hsim : Tendsto (fun n => (((simultaneous α d (p n) (i n) (j n)).ncard : ℝ)
        - ∑ t ∈ Finset.Icc 1 (p n),
          F d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))) / p n)
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have h1 := hpnat.eventually (simultaneous_estimate (α := fun _ => α) tendsto_const_nhds hα
        (half_pos hε))
      filter_upwards [h1, hgood] with n h2 h3
      have h4 := h2 d ⟨hd0.le, hd1.le⟩ (i n) (j n)
      have hp0 : (0 : ℝ) < p n := by exact_mod_cast h3.2.1
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hp0, div_lt_iff₀ hp0]
      refine lt_of_le_of_lt h4 ?_
      exact mul_lt_mul_of_pos_right (half_lt_self hε) hp0
    have hriem : Tendsto (fun n => (∑ t ∈ Finset.Icc 1 (p n), f (t / p n)) / p n) atTop
        (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
        (hpinf.const_div_atTop S)
      filter_upwards [hgood] with n h
      rw [Real.norm_eq_abs]
      exact riemann_bound hfc hS0.le hflip h.2.1
    have herr : Tendsto (fun n => (∑ t ∈ Finset.Icc 1 (p n),
          g d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))) / p n
        - (∑ t ∈ Finset.Icc 1 (p n), f (t / p n)) / p n) atTop (𝓝 0) := by
      have hbound : Tendsto (fun n => |ee n| + |(p n : ℝ) * |ee n| - S| / 2) atTop (𝓝 0) := by
        simpa using habs.add (((hpe.sub_const S).abs).div_const 2)
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [hgood] with n h
      have hp0 : (0 : ℝ) < p n := by exact_mod_cast h.2.1
      have hi1 : 2 * i n ≤ p n + 1 - q n := by simp only [hi]; omega
      have hi2 : p n - q n ≤ 2 * i n := by simp only [hi]; omega
      have hm1 : 2 * (i n : ℝ) + q n ≤ p n + 1 := by
        have := h.1
        exact_mod_cast (show 2 * i n + q n ≤ p n + 1 by omega)
      have hm2 : (p n : ℝ) ≤ 2 * i n + q n := by
        exact_mod_cast (show p n ≤ 2 * i n + q n by omega)
      have hterm : ∀ t ∈ Finset.Icc 1 (p n),
          |g d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2)) - f (t / p n)|
            ≤ |ee n| + |(p n : ℝ) * |ee n| - S| / 2 := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        set m : ℝ := (i n : ℝ) + q n / 2 with hm
        obtain ⟨z, hz⟩ := hpar n
        have hgeq : g d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))
            = g d (b + ee n * ((t : ℝ) - m)) := by
          have h1 : 2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2)
              = b + ee n * ((t : ℝ) - m) + ((a n * ((t : ℤ) - i n) + z : ℤ) : ℝ) := by
            have h2 : (j n : ℝ) = i n + q n := by simp only [hj]; push_cast; ring
            rw [h2, hm, hee]; push_cast; linear_combination hz
          rw [h1, g_add_int]
        rw [hgeq]
        refine (g_lipschitz d _ _).trans ?_
        have h3 : b + ee n * ((t : ℝ) - m) - (b + σ * S * ((t : ℝ) / p n - 1 / 2))
            = ee n * ((p n : ℝ) / 2 - m)
              + σ * ((p n : ℝ) * |ee n| - S) * ((t : ℝ) / p n - 1 / 2) := by
          have h4 : ee n = σ * |ee n| := hsign n
          have h5 : (t : ℝ) / p n * p n = t := div_mul_cancel₀ _ hp0.ne'
          linear_combination ((t : ℝ) - p n / 2) * h4 - (σ * |ee n|) * h5
        rw [h3]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          have : |(p n : ℝ) / 2 - m| ≤ 1 := by
            rw [abs_le, hm]; constructor <;> linarith
          exact mul_le_of_le_one_right (abs_nonneg _) this
        · rw [abs_mul, abs_mul, hσ1, one_mul]
          have : |(t : ℝ) / p n - 1 / 2| ≤ 1 / 2 := by
            have h1 : (t : ℝ) / p n ≤ 1 := by
              rw [div_le_one hp0]; exact_mod_cast ht.2
            have h2 : 0 ≤ (t : ℝ) / p n := by positivity
            rw [abs_le]; constructor <;> linarith
          exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans (le_of_eq (by ring))
      rw [← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div, abs_of_pos hp0,
        div_le_iff₀ hp0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
      rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_comm]
    have htot := ((hsim.add herr).add hriem).const_add (d ^ 2)
    rw [add_zero, zero_add, hint] at htot
    refine htot.congr' ?_
    filter_upwards [hgood] with n h
    have hp0 : (p n : ℝ) ≠ 0 := by exact_mod_cast h.2.1.ne'
    have hF : ∑ t ∈ Finset.Icc 1 (p n),
          F d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))
        = (∑ t ∈ Finset.Icc 1 (p n),
          g d (2 * α * ((j n : ℝ) - i n) * ((t : ℝ) - ((i n : ℝ) + j n) / 2))) + p n * d ^ 2 := by
      unfold F
      rw [Finset.sum_add_distrib]; simp
    rw [hF]; field_simp; ring
  have hnear : ∀ h : ℕ → ℝ,
      (∀ n, |h n - (simultaneous α d (p n) (i n) (j n)).ncard| ≤ 2) →
      Tendsto (fun n => h n / p n) atTop
        (𝓝 (d ^ 2 + (∫ y in (b - S / 2)..(b + S / 2), g d y) / S)) := by
    intro h hh
    have h0 : Tendsto (fun n => (h n - (simultaneous α d (p n) (i n) (j n)).ncard) / p n)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (hpinf.const_div_atTop 2)
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hh n) (Nat.cast_nonneg _)
    have := h0.add hlim
    rw [zero_add] at this
    refine this.congr fun n => ?_
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨N, fun n => k (n + N), fun n => i (n + N), fun n => j (n + N), hkinf.comp hshift,
    fun n => rfl, fun n => rfl, fun n => ?_, hlim.comp hshift,
    (hnear _ fun n => (abs_counts α d (p n) (i n) (j n)).1).comp hshift,
    (hnear _ fun n => (abs_counts α d (p n) (i n) (j n)).2).comp hshift⟩
  obtain ⟨h1, h2, h3⟩ := hN (n + N) (by omega)
  have h4 := hq1 (n + N)
  refine ⟨h3, ?_, ?_, ?_⟩
  · change 1 ≤ (p (n + N) + 1 - q (n + N)) / 2
    omega
  · change (p (n + N) + 1 - q (n + N)) / 2 < (p (n + N) + 1 - q (n + N)) / 2 + q (n + N)
    omega
  · change (p (n + N) + 1 - q (n + N)) / 2 + q (n + N) ≤ p (n + N)
    omega

/-- The table of Section 3: one sequence of differences `q`, used at both families of orders,
with the sign fixed by the parity of `a q`, for every threshold and every `c > 1`. -/
theorem table_same_differences {α : ℝ} (hα : Irrational α) :
    ∃ (q : ℕ → ℕ) (a : ℕ → ℤ) (κ : ℝ), StrictMono q ∧
      (∀ n, 0 < |2 * α * q n - a n| ∧ |2 * α * q n - a n| * q n < 1) ∧
      ((κ = 1 ∧ ∀ n, Even (a n * q n)) ∨ (κ = -1 ∧ ∀ n, Odd (a n * q n))) ∧
      ∀ d c : ℝ, 0 < d → d < 1 → 1 < c →
        SameDiff α d c q a (3 / 2) (d ^ 2 - κ * (2 * halfPeriodBias d / 3)) ∧
        SameDiff α d c q a (5 / 2) (d ^ 2 + κ * (2 * halfPeriodBias d / 5)) := by
  obtain ⟨σ, b, hσ, hb, q, a, hmono, hq1, he0, heq, hsign, hpar⟩ := good_sequence hα
  have key : ∀ d c S : ℝ, 0 < d → d < 1 → 1 < c → 1 < S →
      SameDiff α d c q a S (d ^ 2 + (∫ y in (b - S / 2)..(b + S / 2), g d y) / S) :=
    fun d c S hd0 hd1 hc hS => sameDiff_of_sequence (d := d) (c := c) (S := S) hα hd0 hd1 hc hσ hS
      hmono hq1 he0 heq hsign hpar
  refine ⟨q, a, if b = 0 then 1 else -1, hmono, fun n => ⟨he0 n, heq n⟩, ?_, ?_⟩
  · have hint : ∀ n, ∃ z : ℤ, -((a n : ℝ) * q n) = 2 * b + 2 * z := fun n => by
      obtain ⟨z, hz⟩ := hpar n; exact ⟨z, by linarith⟩
    rcases hb with rfl | rfl
    · refine Or.inl ⟨by simp, fun n => ?_⟩
      obtain ⟨z, hz⟩ := hint n
      have h : -(a n * (q n : ℤ)) = 2 * z := by
        have : -((a n : ℝ) * q n) = 2 * z := by linarith
        exact_mod_cast this
      exact ⟨-z, by omega⟩
    · refine Or.inr ⟨by norm_num, fun n => ?_⟩
      obtain ⟨z, hz⟩ := hint n
      have h : -(a n * (q n : ℤ)) = 2 * z + 1 := by
        have : -((a n : ℝ) * q n) = 2 * z + 1 := by linarith
        exact_mod_cast this
      exact ⟨-z - 1, by omega⟩
  · intro d c hd0 hd1 hc
    have h1 := key d c (3 / 2) hd0 hd1 hc (by norm_num)
    have h2 := key d c (5 / 2) hd0 hd1 hc (by norm_num)
    obtain ⟨t1, t2, t3, t4⟩ := integral_table hd0.le hd1.le
    rcases hb with rfl | rfl
    · rw [t1] at h1; rw [t2] at h2
      rw [ite_eq_left rfl]
      exact ⟨by convert h1 using 1; ring, by convert h2 using 1; ring⟩
    · rw [t3] at h1; rw [t4] at h2
      rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      exact ⟨by convert h1 using 1; ring, by convert h2 using 1; ring⟩

/-- Estimate (5) with the sum over `1 ≤ t ≤ p`, as written. -/
theorem weyl_Icc {γ : ℕ → ℝ} {γ₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (hirr : Irrational γ₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ θ : ℝ,
      ‖∑ t ∈ Finset.Icc 1 p, e (γ p * (t : ℝ) ^ 2 + θ * t)‖ ≤ ε * p := by
  filter_upwards [weyl hγ hirr hε] with p hp θ
  have : ∑ t ∈ Finset.Icc 1 p, e (γ p * (t : ℝ) ^ 2 + θ * t)
      = e (γ p + θ) * ∑ s ∈ Finset.range p, e (γ p * (s : ℝ) ^ 2 + (θ + 2 * γ p) * s) := by
    rw [sum_Icc_eq_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← e_add]; congr 1; push_cast; ring
  rw [this, norm_mul, norm_e, one_mul]
  exact hp _

/-- `D_p` equals one at integers (unnormalized). -/
theorem sum_e_int (n : ℤ) (p : ℕ) : ∑ t ∈ Finset.Icc 1 p, e (t * (n : ℝ)) = p := by
  have : ∀ t : ℕ, e (t * (n : ℝ)) = 1 := fun t => by
    have := e_int (t * n); push_cast at this; exact this
  simp [this]

open scoped Classical in
/-- Each vertex has only `o(p)` exceptional partners, uniformly in the vertex. -/
theorem exceptional_partners {α : ℕ → ℝ} {α₀ : ℝ} (hα : Tendsto α atTop (𝓝 α₀))
    (hirr : Irrational α₀) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ i ∈ Finset.Icc 1 p,
      ((((Finset.Icc 1 p).filter fun j => j ≠ i ∧ ∃ d ∈ Set.Icc (0 : ℝ) 1,
        η ≤ |(codegree (α p) d p i j : ℝ) / p - d ^ 2|).card : ℕ) : ℝ) ≤ δ * p := by
  filter_upwards [(exceptional_differences hα hirr hη).eventually
    (eventually_le_nhds (half_pos hδ)), eventually_gt_atTop 0] with p hp hp0 i hi
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  rw [div_le_iff₀ hp'] at hp
  set Q := exceptional (α p) p η with hQ
  set T := (Finset.Icc 1 p).filter fun j => j ≠ i ∧ ∃ d ∈ Set.Icc (0 : ℝ) 1,
    η ≤ |(codegree (α p) d p i j : ℝ) / p - d ^ 2| with hT
  have hsub : T ⊆ Q.image (fun q => i + q) ∪ Q.image (fun q => i - q) := by
    intro j hj
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_Icc] at hi
    obtain ⟨⟨hj1, hj2⟩, hne, d, hd, hdev⟩ := hj
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases lt_or_gt_of_ne hne with h | h
    · refine Or.inr ⟨i - j, ?_, by omega⟩
      rw [hQ, exceptional, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨by omega, d, hd, j, hj1, by omega, ?_⟩
      rwa [show j + (i - j) = i by omega, codegree_comm]
    · refine Or.inl ⟨j - i, ?_, by omega⟩
      rw [hQ, exceptional, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨by omega, d, hd, i, hi.1, by omega, ?_⟩
      rwa [show i + (j - i) = j by omega]
  have h := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have h' : (T.card : ℝ) ≤ Q.card + Q.card := by exact_mod_cast h
  linarith

/-- Failure along any thresholds `d₀ + o(1)`. -/
theorem corollary_moving {c : ℝ} (hc : 1 < c) {α : ℝ} (hα : Irrational α) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) :
    HasArbitrarilyLargePairs c fun k p i j =>
      shortPaths α (1 / √c + δ k) p i j < k := by
  obtain ⟨h0, _, h⟩ := corollary hc
  intro K
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hδ.eventually (eventually_le_nhds h0))
  obtain ⟨k, p, i, j, hK, h1, h2, h3, h4, h5, h6⟩ := h α hα (max K M)
  exact ⟨k, p, i, j, by omega, h1, h2, h3, h4, h5,
    h6 _ (by have := hM k (by omega); linarith)⟩

/-- The corollary as a failure of the property `P(p, k)` in the graph itself. -/
theorem corollary_graph {c : ℝ} (hc : 1 < c) {α : ℝ} (hα : Irrational α) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ ∃ u v : Finset.Icc 1 ⌊c * k⌋₊, u ≠ v ∧
      ∀ d ≤ 1 / √c + slack c,
        {w : (graph α d ⌊c * k⌋₊).Walk u v | w.IsPath ∧ w.length ≤ 2}.ncard < k := by
  obtain ⟨k, p, i, j, hK, rfl, _, h1, h2, h3, h4⟩ := (corollary hc).2.2 α hα K
  refine ⟨k, hK, ⟨i, Finset.mem_Icc.mpr ⟨h1, by omega⟩⟩,
    ⟨j, Finset.mem_Icc.mpr ⟨by omega, h3⟩⟩, ?_, fun d hd => ?_⟩
  · exact fun h => h2.ne (congrArg Subtype.val h)
  · rw [ncard_paths _ _ _ (fun h => h2.ne (congrArg Subtype.val h))]
    exact h4 d hd

/-- The numbers `9/40` and `11/40` of the landing page (`d = 1/2`). -/
theorem half_threshold {α c : ℝ} (hα : Irrational α) (hc : 1 < c) :
    (∃ L ≤ (9 / 40 : ℝ), Witness α (1 / 2) c L) ∧
      (∃ U ≥ (11 / 40 : ℝ), Witness α (1 / 2) c U) := by
  have hA : halfPeriodBias (1 / 2) = 1 / 16 := by
    unfold halfPeriodBias; norm_num
  obtain ⟨⟨L, hL, wL⟩, ⟨U, hU, wU⟩⟩ :=
    both_signs (d := 1 / 2) hα (by norm_num) (by norm_num) hc
  rw [hA] at hL hU
  exact ⟨⟨L, by norm_num at hL ⊢; linarith, wL⟩, ⟨U, by norm_num at hU ⊢; linarith, wU⟩⟩

/-- The closed-square remark of the review: at most one `s` has `{α s²} = d`. -/
theorem fract_sq_inj {α d : ℝ} (hα : Irrational α) {s t : ℕ}
    (hs : Int.fract (α * (s : ℝ) ^ 2) = d) (ht : Int.fract (α * (t : ℝ) ^ 2) = d) : s = t := by
  by_contra hne
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp (hs.trans ht.symm)
  have hn : ((s : ℤ) ^ 2 - (t : ℤ) ^ 2) ≠ 0 := by
    intro h
    have : s ^ 2 = t ^ 2 := by exact_mod_cast (sub_eq_zero.mp h)
    exact hne (Nat.pow_left_injective two_ne_zero this)
  refine (hα.mul_intCast hn).ne_int z ?_
  push_cast
  linear_combination hz

end Further

end BollobasErdosFixedIrrational

