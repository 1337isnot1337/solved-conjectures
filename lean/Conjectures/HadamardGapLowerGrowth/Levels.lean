import Conjectures.HadamardGapLowerGrowth.Moments
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Levels of a gap series

With `x = -log r` the terms of the series have the moduli `c a n k x = |a_k| e^{-n_k x}`. This file
defines the largest term `mu`, the index `kap x` and the next level `x'` of Section 2 of the
written proof, and it proves the first inequality of (1), the monotonicity of `kap`, (3) and (4).
-/

open Real Complex Filter Topology Finset

namespace HadamardGapLowerGrowth

/-- The modulus of the term `k` at the level `x`. -/
noncomputable def c (a : ℕ → ℂ) (n : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ := ‖a k‖ * rexp (-(n k * x))

/-- The modulus of the largest term at the level `x`. -/
noncomputable def mu (a : ℕ → ℂ) (n : ℕ → ℝ) (x : ℝ) : ℝ := ⨆ k, c a n k x

/-- The coefficients at the level `x`. -/
noncomputable def coef (a : ℕ → ℂ) (n : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℂ := a k * (rexp (-(n k * x)) : ℂ)

/-- The value of the series at `e^{-x + iθ}`. -/
noncomputable def F (a : ℕ → ℂ) (n : ℕ → ℝ) (x θ : ℝ) : ℂ := G (coef a n x) n θ

/-- The ratio of the modulus of the sum to the largest term. -/
noncomputable def Z (a : ℕ → ℂ) (n : ℕ → ℝ) (x θ : ℝ) : ℝ := ‖F a n x θ‖ / mu a n x

/-- The sum of the squares of the terms after the index `k`. -/
noncomputable def Q (a : ℕ → ℂ) (n : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ := ∑' i, c a n (k + 1 + i) x ^ 2

/-- The standing hypotheses on the series in logarithmic coordinates. -/
structure Core (q : ℝ) (n : ℕ → ℝ) (a : ℕ → ℂ) : Prop where
  freq : Freq q n
  summ : ∀ x, 0 < x → Summable fun k => c a n k x
  unb : Tendsto (mu a n) (𝓝[>] 0) atTop

section
variable {q : ℝ} {n : ℕ → ℝ} {a : ℕ → ℂ}

lemma c_nonneg (a : ℕ → ℂ) (n : ℕ → ℝ) (k : ℕ) (x : ℝ) : 0 ≤ c a n k x := by unfold c; positivity

lemma norm_coef (a : ℕ → ℂ) (n : ℕ → ℝ) (x : ℝ) (k : ℕ) : ‖coef a n x k‖ = c a n k x := by
  rw [coef, c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma c_shift (a : ℕ → ℂ) (n : ℕ → ℝ) (k : ℕ) (x y : ℝ) :
    c a n k y = c a n k x * rexp (n k * (x - y)) := by
  rw [c, c, mul_assoc, ← Real.exp_add]; congr 2; ring

lemma convexOn_c (a : ℕ → ℂ) (n : ℕ → ℝ) (k : ℕ) : ConvexOn ℝ (Set.Ioi 0) (c a n k) := by
  have h1 : ConvexOn ℝ Set.univ fun x : ℝ => rexp (-(n k * x)) :=
    ⟨convex_univ, fun x _ y _ s t hs ht hst => by
      have := convexOn_exp.2 (Set.mem_univ (-(n k * x))) (Set.mem_univ (-(n k * y))) hs ht hst
      simp only [smul_eq_mul] at this ⊢
      refine le_of_eq_of_le ?_ this
      congr 1; ring⟩
  exact (h1.subset (Set.subset_univ _) (convex_Ioi 0)).smul (norm_nonneg (a k))

namespace Core
variable (H : Core q n a)
include H

lemma c_anti (k : ℕ) {x y : ℝ} (h : y ≤ x) : c a n k x ≤ c a n k y := by
  unfold c
  have := H.freq.pos k
  gcongr

lemma summ_coef {x : ℝ} (hx : 0 < x) : Summable fun k => ‖coef a n x k‖ := by
  simp only [norm_coef]; exact H.summ x hx

lemma bdd {x : ℝ} (hx : 0 < x) : BddAbove (Set.range fun k => c a n k x) :=
  ⟨∑' k, c a n k x, by
    rintro _ ⟨k, rfl⟩
    exact (H.summ x hx).le_tsum k fun _ _ => c_nonneg _ _ _ _⟩

lemma c_le_mu {x : ℝ} (hx : 0 < x) (k : ℕ) : c a n k x ≤ mu a n x := le_ciSup (H.bdd hx) k

lemma mu_pos {x : ℝ} (hx : 0 < x) : 0 < mu a n x := by
  obtain ⟨y, hy1, hy2⟩ := ((H.unb.eventually_gt_atTop 0).and self_mem_nhdsWithin).exists
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hy1
  have hak : 0 < ‖a k‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h => ?_
    rw [c, h, zero_mul] at hk; exact lt_irrefl _ hk
  exact lt_of_lt_of_le (by unfold c; positivity) (H.c_le_mu hx k)

lemma exists_max {x : ℝ} (hx : 0 < x) : ∃ k, c a n k x = mu a n x := by
  have h0 := H.mu_pos hx
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((H.summ x hx).tendsto_atTop_zero.eventually_lt_const (half_pos h0))
  obtain ⟨k, -, hk⟩ := exists_max_image (range (K + 1)) (fun k => c a n k x) ⟨0, by simp⟩
  refine ⟨k, le_antisymm (H.c_le_mu hx k) (ciSup_le fun j => ?_)⟩
  by_contra hj
  push Not at hj
  have h1 : mu a n x ≤ max (c a n k x) (mu a n x / 2) := ciSup_le fun i => by
    rcases lt_or_ge i (K + 1) with hi | hi
    · exact le_max_of_le_left (hk i (mem_range.2 hi))
    · exact le_max_of_le_right (hK i (by omega)).le
  rcases le_max_iff.1 h1 with h2 | h2
  · exact absurd ((H.c_le_mu hx j).trans h2) (not_le.2 hj)
  · linarith

lemma mu_anti {x y : ℝ} (hy : 0 < y) (h : y ≤ x) : mu a n x ≤ mu a n y :=
  ciSup_le fun k => (H.c_anti k h).trans (H.c_le_mu hy k)

/-- The first inequality of (1). -/
lemma mu_ge {x y : ℝ} (hy : 0 < y) {k : ℕ} (hk : c a n k x = mu a n x) :
    mu a n x * rexp (n k * (x - y)) ≤ mu a n y := by
  rw [← hk, ← c_shift]; exact H.c_le_mu hy k

lemma continuousOn_mu : ContinuousOn (mu a n) (Set.Ioi 0) := by
  refine ConvexOn.continuousOn isOpen_Ioi ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
  refine ciSup_le fun k => ((convexOn_c a n k).2 hx hy hs ht hst).trans ?_
  have := H.c_le_mu hx k
  have := H.c_le_mu hy k
  simp only [smul_eq_mul]
  gcongr

lemma summ_sq {x : ℝ} (hx : 0 < x) (k : ℕ) : Summable fun i => c a n (k + i) x ^ 2 := by
  have := (summable_sq (H.summ_coef hx)).comp_injective (add_right_injective k)
  refine this.congr fun i => ?_
  simp only [Function.comp, norm_coef]

lemma summ_tail {x : ℝ} (hx : 0 < x) (k : ℕ) : Summable fun i => c a n (k + i) x :=
  (H.summ x hx).comp_injective (add_right_injective k)

omit H in
lemma Q_nonneg (k : ℕ) (x : ℝ) : 0 ≤ Q a n k x := tsum_nonneg fun _ => sq_nonneg _

lemma continuousOn_Q (k : ℕ) : ContinuousOn (Q a n k) (Set.Ioi 0) := by
  refine ConvexOn.continuousOn isOpen_Ioi ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
  have hz : 0 < s • x + t • y := (convex_Ioi (0 : ℝ)) hx hy hs ht hst
  simp only [Q, smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((H.summ_sq hx _).mul_left s).tsum_add
    ((H.summ_sq hy _).mul_left t)]
  refine (H.summ_sq hz _).tsum_le_tsum (fun i => ?_)
    (((H.summ_sq hx _).mul_left s).add ((H.summ_sq hy _).mul_left t))
  have h1 := (convexOn_c a n (k + 1 + i)).2 hx hy hs ht hst
  have h2 := (convexOn_pow 2).2 (Set.mem_Ici.2 (c_nonneg a n (k + 1 + i) x))
    (Set.mem_Ici.2 (c_nonneg a n (k + 1 + i) y)) hs ht hst
  simp only [smul_eq_mul] at h1 h2
  refine le_trans ?_ h2
  have := c_nonneg a n (k + 1 + i) (s * x + t * y)
  gcongr

/-! ### The index `kap` -/

omit H in
/-- The condition on an index `k` in the definition of `kap`: some maximal term has index at most
`k`, and the terms after `k` have a sum of at most `2 q / (q - 1)` times the largest term. -/
def _root_.HadamardGapLowerGrowth.Good (q : ℝ) (a : ℕ → ℂ) (n : ℕ → ℝ) (x : ℝ) (k : ℕ) : Prop :=
  (∃ j ≤ k, c a n j x = mu a n x) ∧ ∑' i, c a n (k + 1 + i) x ≤ 2 * gc q * mu a n x

lemma exists_good {x : ℝ} (hx : 0 < x) : ∃ k, Good q a n x k := by
  obtain ⟨j, hj⟩ := H.exists_max hx
  have h0 := H.mu_pos hx
  have hg := one_lt_gc H.freq.one_lt
  have h1 := (tendsto_sum_nat_add fun k => c a n k x).eventually_le_const
    (show 0 < 2 * gc q * mu a n x by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.1 h1
  refine ⟨max j K, ⟨j, le_max_left _ _, hj⟩, ?_⟩
  refine le_of_eq_of_le (tsum_congr fun i => ?_) (hK (max j K + 1) (by omega))
  rw [add_comm]

open Classical in
omit H in
/-- The index that plays the role of `κ(x)` in Section 2, the least index with the property
`Good`. -/
noncomputable def _root_.HadamardGapLowerGrowth.kap (q : ℝ) (a : ℕ → ℂ) (n : ℕ → ℝ) (x : ℝ) : ℕ :=
  if h : ∃ k, Good q a n x k then Nat.find h else 0

lemma good_kap {x : ℝ} (hx : 0 < x) : Good q a n x (kap q a n x) := by
  classical
  rw [kap, dite_eq_left (H.exists_good hx)]; exact Nat.find_spec (H.exists_good hx)

lemma kap_le {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : Good q a n x k) : kap q a n x ≤ k := by
  classical
  rw [kap, dite_eq_left (H.exists_good hx)]; exact Nat.find_min' _ hk

/-- The index `κ` increases as the level goes down. -/
lemma kap_mono {x y : ℝ} (hy : 0 < y) (h : y ≤ x) : kap q a n x ≤ kap q a n y := by
  have hx := hy.trans_le h
  refine H.kap_le hx ?_
  obtain ⟨⟨j, hj, hjm⟩, ht⟩ := H.good_kap hy
  have hmy := H.mu_pos hy
  have hmx := H.mu_pos hx
  -- the terms after `j` are relatively smaller at `x`
  have key : ∀ i, j ≤ i → c a n i x * mu a n y ≤ c a n j x * c a n i y := by
    intro i hi
    rw [← hjm, c_shift a n i x y, c_shift a n j x y]
    have h1 : n j ≤ n i := H.freq.strictMono.monotone hi
    have h2 : rexp (n j * (x - y)) ≤ rexp (n i * (x - y)) := by
      gcongr
    calc _ = c a n i x * c a n j x * rexp (n j * (x - y)) := by ring
      _ ≤ c a n i x * c a n j x * rexp (n i * (x - y)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (c_nonneg _ _ _ _) (c_nonneg _ _ _ _))
      _ = _ := by ring
  constructor
  · obtain ⟨j', hj'⟩ := H.exists_max hx
    rcases le_or_gt j' (kap q a n y) with h1 | h1
    · exact ⟨j', h1, hj'⟩
    · refine ⟨j, hj, le_antisymm (H.c_le_mu hx j) ?_⟩
      have h2 := key j' (by omega)
      rw [hj'] at h2
      have h3 : c a n j x * c a n j' y ≤ c a n j x * mu a n y :=
        mul_le_mul_of_nonneg_left (H.c_le_mu hy j') (c_nonneg _ _ _ _)
      exact le_of_mul_le_mul_right (h2.trans h3) hmy
  · refine le_of_mul_le_mul_right ?_ hmy
    rw [← tsum_mul_right]
    calc _ ≤ ∑' i, c a n j x * c a n (kap q a n y + 1 + i) y :=
          ((H.summ_tail hx _).mul_right _).tsum_le_tsum (fun i => key _ (by omega))
            ((H.summ_tail hy _).mul_left _)
      _ = c a n j x * ∑' i, c a n (kap q a n y + 1 + i) y := tsum_mul_left
      _ ≤ mu a n x * (2 * gc q * mu a n y) := by
          have : 0 ≤ ∑' i, c a n (kap q a n y + 1 + i) y := tsum_nonneg fun _ => c_nonneg _ _ _ _
          gcongr
          exact H.c_le_mu hx j
      _ = _ := by ring

/-- The inequality (4): between two levels at which the largest term at most doubles, the frequency
`N(x)` times the distance is at most 1. -/
lemma kap_mul_le {x y : ℝ} (hy : 0 < y) (h : y < x) (h2 : mu a n y ≤ 2 * mu a n x) :
    n (kap q a n x) * (x - y) ≤ 1 := by
  have hx := hy.trans h
  have hd : 0 < x - y := sub_pos.2 h
  have hmx := H.mu_pos hx
  by_contra hc
  push Not at hc
  obtain ⟨⟨j, hj, hjm⟩, -⟩ := H.good_kap hx
  have hj1 : n j * (x - y) < 1 := by
    have h3 := (H.mu_ge hy hjm).trans h2
    have h4 : rexp (n j * (x - y)) ≤ 2 := by
      rw [mul_comm] at h3; exact le_of_mul_le_mul_right h3 hmx
    have h5 := (Real.add_one_le_exp (n j * (x - y))).trans h4
    refine lt_of_le_of_ne (by linarith) fun h6 => ?_
    rw [h6] at h4
    linarith [Real.add_one_lt_exp one_ne_zero]
  have hjk : j < kap q a n x := by
    refine lt_of_le_of_ne hj fun h3 => ?_
    rw [← h3] at hc; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : kap q a n x ≠ 0)
  have : Good q a n x k := by
    refine ⟨⟨j, by omega, hjm⟩, ?_⟩
    have hsh := H.freq.shift (k + 1)
    rw [hk] at hc
    calc _ ≤ ∑' i, 2 * mu a n x * rexp (-(n (k + 1 + i) * (x - y))) := by
          refine (H.summ_tail hx _).tsum_le_tsum (fun i => ?_) ((hsh.summable_exp hd).mul_left _)
          rw [c_shift a n _ y x, show n (k + 1 + i) * (y - x) = -(n (k + 1 + i) * (x - y)) by ring]
          gcongr
          exact (H.c_le_mu hy _).trans h2
      _ = 2 * mu a n x * ∑' i, rexp (-(n (k + 1 + i) * (x - y))) := tsum_mul_left
      _ ≤ 2 * mu a n x * gc q := by
          gcongr; exact hsh.tsum_exp_le hd (by simpa using hc.le)
      _ = _ := by ring
  have := H.kap_le hx this
  omega

/-! ### Change of the point -/

omit H in
lemma norm_ex_sub_le (ω s t : ℝ) : ‖ex ω s - ex ω t‖ ≤ |ω| * |s - t| := by
  have e : ex ω s - ex ω t = ex ω t * (cexp (I * (ω * (s - t) : ℝ)) - 1) := by
    rw [mul_sub, mul_one, ex, ex, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, norm_mul, norm_ex, one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The terms after `κ(x)` at the level `y`, as a function of the angle. -/
noncomputable def _root_.HadamardGapLowerGrowth.hi (q : ℝ) (a : ℕ → ℂ) (n : ℕ → ℝ) (x y : ℝ) :
    ℝ → ℂ :=
  G (fun i => coef a n y (kap q a n x + 1 + i)) fun i => n (kap q a n x + 1 + i)

lemma norm_tail_le {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    ‖hi q a n x x θ‖ ≤ 2 * gc q * mu a n x := by
  have h1 : Summable fun i => ‖coef a n x (kap q a n x + 1 + i)‖ := by
    simp only [norm_coef]; exact H.summ_tail hx _
  refine (norm_G_le h1 _ θ).trans ?_
  simp only [norm_coef]
  exact (H.good_kap hx).2

/-- The estimate for the error `e(θ)` in Section 2. -/
lemma norm_change_le {x y θ θ₀ : ℝ} (hy : 0 < y) (h : y ≤ x) (h2 : mu a n y ≤ 2 * mu a n x)
    (hd : n (kap q a n x) * (x - y) ≤ 1) (hθ : n (kap q a n x) * |θ - θ₀| ≤ 1) :
    ‖F a n y θ - F a n x θ₀ - hi q a n x y θ‖ ≤ 6 * gc q * mu a n x := by
  have hx := hy.trans_le h
  have hmx := H.mu_pos hx
  have hg := one_lt_gc H.freq.one_lt
  set k := kap q a n x with hk
  have split : ∀ z, 0 < z → ∀ t, F a n z t = ∑ i ∈ range (k + 1), coef a n z i * ex (n i) t
      + hi q a n x z t := by
    intro z hz t
    rw [F, G, ← (summable_term (H.summ_coef hz) n t).sum_add_tsum_nat_add (k + 1), hi, G]
    congr 1
    exact tsum_congr fun i => by rw [← hk, add_comm (k + 1) i]
  have hlow : ∀ i ∈ range (k + 1), ‖coef a n y i * ex (n i) θ - coef a n x i * ex (n i) θ₀‖
      ≤ 2 * mu a n x * (n i * (|θ - θ₀| + (x - y))) := by
    intro i _
    have hni := H.freq.pos i
    have e : coef a n x i = coef a n y i * (rexp (-(n i * (x - y))) : ℂ) := by
      rw [coef, coef, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
    have e2 : coef a n y i * ex (n i) θ - coef a n x i * ex (n i) θ₀
        = coef a n y i * ((ex (n i) θ - ex (n i) θ₀)
          + ((1 - rexp (-(n i * (x - y))) : ℝ) : ℂ) * ex (n i) θ₀) := by
      rw [e]; push_cast; ring
    rw [e2, norm_mul, norm_coef]
    have h3 : 0 ≤ n i * (x - y) := mul_nonneg hni.le (by linarith)
    have h4 : ‖((1 - rexp (-(n i * (x - y))) : ℝ) : ℂ) * ex (n i) θ₀‖ ≤ n i * (x - y) := by
      rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      · linarith [Real.add_one_le_exp (-(n i * (x - y)))]
      · linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 h3)]
    have h5 := norm_ex_sub_le (n i) θ θ₀
    rw [abs_of_pos hni] at h5
    gcongr
    · exact (H.c_le_mu hy i).trans h2
    · refine (norm_add_le _ _).trans ?_
      linarith
  have e : F a n y θ - F a n x θ₀ - hi q a n x y θ
      = ∑ i ∈ range (k + 1), (coef a n y i * ex (n i) θ - coef a n x i * ex (n i) θ₀)
        - hi q a n x x θ₀ := by
    rw [split y hy, split x hx, sum_sub_distrib]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h6 := H.norm_tail_le hx θ₀
  have h7 := H.freq.sum_le k
  have hs : 0 ≤ |θ - θ₀| + (x - y) := by have := abs_nonneg (θ - θ₀); linarith
  have h8 : ∑ i ∈ range (k + 1), 2 * mu a n x * (n i * (|θ - θ₀| + (x - y)))
      ≤ 4 * gc q * mu a n x := by
    rw [← mul_sum, ← sum_mul]
    calc _ ≤ 2 * mu a n x * (gc q * n k * (|θ - θ₀| + (x - y))) := by gcongr
      _ = 2 * mu a n x * gc q * (n k * |θ - θ₀| + n k * (x - y)) := by ring
      _ ≤ 2 * mu a n x * gc q * (1 + 1) := by gcongr
      _ = _ := by ring
  have h9 := (norm_sum_le _ _).trans ((sum_le_sum hlow).trans h8)
  linarith

/-- The inequality (3). -/
lemma Z_sub_le {x θ θ₀ : ℝ} (hx : 0 < x) (hθ : n (kap q a n x) * |θ - θ₀| ≤ 1) :
    Z a n x θ ≤ Z a n x θ₀ + 8 * gc q := by
  have hmx := H.mu_pos hx
  have h1 := H.norm_change_le hx le_rfl (by linarith) (by simp) hθ
  have h2 := H.norm_tail_le hx θ
  rw [Z, Z, div_add' _ _ _ hmx.ne']
  gcongr
  calc ‖F a n x θ‖ = ‖F a n x θ₀ + ((F a n x θ - F a n x θ₀ - hi q a n x x θ)
        + hi q a n x x θ)‖ := by congr 1; ring
    _ ≤ ‖F a n x θ₀‖ + (6 * gc q * mu a n x + 2 * gc q * mu a n x) :=
        (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2))
    _ = _ := by ring

/-! ### The next level -/

lemma Q_kap_le {x : ℝ} (hx : 0 < x) :
    Q a n (kap q a n x) x ≤ 2 * gc q * mu a n x ^ 2 := by
  have hmx := H.mu_pos hx
  calc Q a n (kap q a n x) x ≤ ∑' i, mu a n x * c a n (kap q a n x + 1 + i) x :=
        (H.summ_sq hx _).tsum_le_tsum (fun i => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (H.c_le_mu hx _) (c_nonneg _ _ _ _))
          ((H.summ_tail hx _).mul_left _)
    _ = mu a n x * ∑' i, c a n (kap q a n x + 1 + i) x := tsum_mul_left
    _ ≤ mu a n x * (2 * gc q * mu a n x) := by gcongr; exact (H.good_kap hx).2
    _ = _ := by ring

/-- The level `x'` of one step: either the largest term has doubled, or the sum of the squares of
the later terms has reached the bound `T μ(x)²`. -/
lemma exists_next {x T : ℝ} (hx : 0 < x) (hT : 2 * gc q < T) :
    ∃ y, 0 < y ∧ y < x ∧ mu a n y ≤ 2 * mu a n x ∧
      Q a n (kap q a n x) y ≤ T * mu a n x ^ 2 ∧
      (mu a n y = 2 * mu a n x ∨ Q a n (kap q a n x) y = T * mu a n x ^ 2) := by
  have hmx := H.mu_pos hx
  have hg := one_lt_gc H.freq.one_lt
  have hT0 : 0 < T := by linarith
  set k := kap q a n x
  let φ : ℝ → ℝ := fun y => max (mu a n y / (2 * mu a n x)) (Q a n k y / (T * mu a n x ^ 2))
  obtain ⟨y₀, hy1, hy2, hy3⟩ : ∃ y₀, 2 * mu a n x ≤ mu a n y₀ ∧ y₀ < x ∧ 0 < y₀ := by
    obtain ⟨y, h1, h2⟩ := ((H.unb.eventually_ge_atTop (2 * mu a n x)).and
      (Ioo_mem_nhdsGT hx)).exists
    exact ⟨y, h1, h2.2, h2.1⟩
  have hc : ContinuousOn φ (Set.Icc y₀ x) := by
    have hs : Set.Icc y₀ x ⊆ Set.Ioi 0 := fun y hy => hy3.trans_le hy.1
    exact ((H.continuousOn_mu.mono hs).div_const _).sup (((H.continuousOn_Q k).mono hs).div_const _)
  have hQ : Q a n k x ≤ 2 * gc q * mu a n x ^ 2 := H.Q_kap_le hx
  have h1 : φ x < 1 := by
    refine max_lt ?_ ?_
    · rw [div_lt_one (by positivity)]; linarith
    · rw [div_lt_one (by positivity)]
      exact hQ.trans_lt (by gcongr)
  have h0 : 1 ≤ φ y₀ := le_max_of_le_left (by rwa [one_le_div (by positivity)])
  obtain ⟨y, hy, hφ⟩ := intermediate_value_Icc' hy2.le hc ⟨h1.le, h0⟩
  have hyx : y ≠ x := by rintro rfl; rw [hφ] at h1; exact lt_irrefl _ h1
  have ha := le_max_left (mu a n y / (2 * mu a n x)) (Q a n k y / (T * mu a n x ^ 2))
  have hb := le_max_right (mu a n y / (2 * mu a n x)) (Q a n k y / (T * mu a n x ^ 2))
  change max _ _ = 1 at hφ
  rw [hφ, div_le_one (by positivity)] at ha hb
  refine ⟨y, hy3.trans_le hy.1, lt_of_le_of_ne hy.2 hyx, ha, hb, ?_⟩
  rcases max_choice (mu a n y / (2 * mu a n x)) (Q a n k y / (T * mu a n x ^ 2)) with h | h
  · left; rw [hφ] at h; exact (div_eq_one_iff_eq (by positivity)).1 h.symm
  · right; rw [hφ] at h; exact (div_eq_one_iff_eq (by positivity)).1 h.symm

/-- The energy increases by a fixed amount at every step. This shows that the levels tend to 0. -/
lemma energy_step {x y T : ℝ} (hy : 0 < y) (h : y < x) (hT : 2 * gc q + 1 ≤ T)
    (hc : mu a n y = 2 * mu a n x ∨ Q a n (kap q a n x) y = T * mu a n x ^ 2) :
    ∑' k, c a n k x ^ 2 + mu a n x ^ 2 ≤ ∑' k, c a n k y ^ 2 := by
  have hx := hy.trans h
  have hmx := H.mu_pos hx
  have s1 : Summable fun k => c a n k x ^ 2 := by simpa using H.summ_sq hx 0
  have s2 : Summable fun k => c a n k y ^ 2 := by simpa using H.summ_sq hy 0
  have hle : ∀ k, c a n k x ^ 2 ≤ c a n k y ^ 2 := fun k => by
    have := c_nonneg a n k x; gcongr; exact H.c_anti k h.le
  rcases hc with hc | hc
  · obtain ⟨j, hj⟩ := H.exists_max hy
    have h1 := (s2.sub s1).le_tsum j fun k _ => sub_nonneg.2 (hle k)
    rw [s2.tsum_sub s1, hj, hc] at h1
    have h2 : c a n j x ^ 2 ≤ mu a n x ^ 2 := by
      have := c_nonneg a n j x; gcongr; exact H.c_le_mu hx j
    nlinarith
  · set k := kap q a n x
    have e1 := s1.sum_add_tsum_nat_add (k + 1)
    have e2 := s2.sum_add_tsum_nat_add (k + 1)
    have h1 : ∑ i ∈ range (k + 1), c a n i x ^ 2 ≤ ∑ i ∈ range (k + 1), c a n i y ^ 2 :=
      sum_le_sum fun i _ => hle i
    have h3 : ∀ z, ∑' i, c a n (i + (k + 1)) z ^ 2 = Q a n k z := fun z =>
      tsum_congr fun i => by rw [add_comm]
    rw [h3] at e1 e2
    have hQ : Q a n k x ≤ 2 * gc q * mu a n x ^ 2 := H.Q_kap_le hx
    have h4 : (2 * gc q + 1) * mu a n x ^ 2 ≤ T * mu a n x ^ 2 := by gcongr
    linarith

end Core
end
end HadamardGapLowerGrowth
