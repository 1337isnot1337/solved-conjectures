import Conjectures.PartialCubeProfiles.Local
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Smooth tests of the occupation

For a smooth compactly supported `φ` the exponential of `φ (S / r)`, corrected by the sum of the
discrete generator, does not increase in mean. This bounds the occupation integral of
`-Δφ - |∇φ|²` for all lengths of the walk. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

/-- Euclidean space. -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Infinitely differentiable real functions. -/
abbrev Smooth (φ : Eu d → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ

/-- The coordinate vectors. -/
noncomputable def ev (i : Fin d) : Eu d := EuclideanSpace.single i 1

/-- The partial derivative in direction `i`. -/
noncomputable def pd (i : Fin d) (φ : Eu d → ℝ) (x : Eu d) : ℝ := fderiv ℝ φ x (ev i)

/-- The Laplacian. -/
noncomputable def lap (φ : Eu d → ℝ) (x : Eu d) : ℝ := ∑ i, pd i (pd i φ) x

/-- The square of the length of the gradient. -/
noncomputable def gsq (φ : Eu d → ℝ) (x : Eu d) : ℝ := ∑ i, pd i φ x ^ 2

/-- The occupation test attached to `φ`. -/
noncomputable def tst (φ : Eu d → ℝ) (x : Eu d) : ℝ := -lap φ x - gsq φ x

lemma pd_smooth {φ : Eu d → ℝ} (h : Smooth φ) (i : Fin d) : Smooth (pd i φ) :=
  (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma pd_supp {φ : Eu d → ℝ} (h : HasCompactSupport φ) (i : Fin d) : HasCompactSupport (pd i φ) :=
  h.fderiv_apply (𝕜 := ℝ) (ev i)

lemma tst_cont {φ : Eu d → ℝ} (h : Smooth φ) : Continuous (tst φ) := by
  have h1 : ∀ i, Continuous (pd i φ) := fun i => (pd_smooth h i).continuous
  have h2 : ∀ i, Continuous (pd i (pd i φ)) := fun i => (pd_smooth (pd_smooth h i) i).continuous
  unfold tst lap gsq; fun_prop

lemma tsupport_pd (φ : Eu d → ℝ) (i : Fin d) : tsupport (pd i φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ (ev i)

lemma tst_zero {φ : Eu d → ℝ} {x : Eu d} (h : x ∉ tsupport φ) : tst φ x = 0 := by
  have h1 : ∀ i, pd i φ x = 0 := fun i => image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_pd φ i h')
  have h2 : ∀ i, pd i (pd i φ) x = 0 := fun i =>
    image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_pd φ i (tsupport_pd _ i h'))
  simp [tst, lap, gsq, h1, h2]

lemma tst_supp {φ : Eu d → ℝ} (h : HasCompactSupport φ) : HasCompactSupport (tst φ) :=
  h.mono' fun x hx => by
    by_contra h'; exact hx (tst_zero h')

/-- Second order expansion on the line. -/
lemma expand {g g₁ g₂ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt g (g₁ t) t) (h2 : ∀ t, HasDerivAt g₁ (g₂ t) t)
    {L : ℝ} (hL : 0 ≤ L) (h3 : ∀ t, |g₂ t - g₂ 0| ≤ L * |t|) (t : ℝ) :
    |g t - g 0 - t * g₁ 0 - t ^ 2 * g₂ 0 / 2| ≤ L * |t| ^ 3 := by
  have hs : ∀ s ∈ Icc (-|t|) |t|, |s| ≤ |t| := fun s hs => abs_le.2 hs
  have h0 : (0 : ℝ) ∈ Icc (-|t|) |t| := ⟨by simp, abs_nonneg _⟩
  have a1 : ∀ s ∈ Icc (-|t|) |t|, |g₁ s - g₁ 0 - s * g₂ 0| ≤ L * |t| * |t| := fun s hs' => by
    have h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => g₁ s - s * g₂ 0) (f' := fun s => g₂ s - 1 * g₂ 0) (C := L * |t|)
      (fun u _ => ((h2 u).sub ((hasDerivAt_id u).mul_const _)).hasDerivWithinAt)
      (fun u hu => by rw [one_mul]; exact (h3 u).trans (mul_le_mul_of_nonneg_left (hs u hu) hL)) h0 hs'
    simp only [Real.norm_eq_abs, zero_mul, sub_zero] at h
    rw [show g₁ s - g₁ 0 - s * g₂ 0 = g₁ s - s * g₂ 0 - g₁ 0 by ring]
    exact h.trans (mul_le_mul_of_nonneg_left (hs s hs') (by positivity))
  have h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => g s - s * g₁ 0 - s ^ 2 * g₂ 0 / 2)
    (f' := fun s => g₁ s - 1 * g₁ 0 - (((2 : ℕ) : ℝ) * s ^ (2 - 1)) * g₂ 0 / 2) (C := L * |t| * |t|)
    (fun u _ => (((h1 u).sub ((hasDerivAt_id u).mul_const _)).sub
      (((hasDerivAt_pow 2 u).mul_const _).div_const 2)).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs]; convert a1 u hu using 2; push_cast; ring) h0
    ⟨neg_abs_le t, le_abs_self t⟩
  simp only [Real.norm_eq_abs, zero_mul, sub_zero] at h
  rw [show g t - g 0 - t * g₁ 0 - t ^ 2 * g₂ 0 / 2 = g t - t * g₁ 0 - t ^ 2 * g₂ 0 / 2 -
    (g 0 - 0 ^ 2 * g₂ 0 / 2) by ring]
  refine h.trans (le_of_eq (by ring))

lemma exp_le_cubic {a : ℝ} (h : |a| ≤ 1) : Real.exp a ≤ 1 + a + a ^ 2 / 2 + |a| ^ 3 := by
  have h1 := Real.exp_bound h (n := 3) (by norm_num)
  have h2 : ∑ m ∈ Finset.range 3, a ^ m / m.factorial = 1 + a + a ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [h2] at h1
  have h3 := (abs_le.1 h1).2
  have h4 : |a| ^ 3 * ((Nat.succ 3 : ℕ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ)) : ℝ) ≤ |a| ^ 3 :=
    mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial])
  linarith

lemma sgn_abs (e : Dir d) : |sgn e| = 1 := by unfold sgn; split_ifs <;> simp

/-- The lattice embedded in Euclidean space. -/
noncomputable def emb (z : Site d) : Eu d := WithLp.toLp 2 fun i => (z i : ℝ)

lemma emb_add (x y : Site d) : emb (x + y) = emb x + emb y := by ext i; simp [emb]

lemma emb_vec (e : Dir d) : emb (vec e) = sgn e • ev e.1 := by
  ext i
  have := vec_apply e i
  simp only [emb, ev, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  exact this

@[simp] lemma norm_ev (i : Fin d) : ‖ev i‖ = 1 := by simp [ev]

lemma bdd_of_supp {f : Eu d → ℝ} (h : Continuous f) (hc : HasCompactSupport f) : ∃ M, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous h
  exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩

lemma line_deriv {φ : Eu d → ℝ} (h : Smooth φ) (y : Eu d) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => φ (y + t • ev i)) (pd i φ (y + t • ev i)) t := by
  have h1 := (h.differentiable (by simp) (y + t • ev i)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => y + t • ev i) (ev i) t := by
    simpa using ((hasDerivAt_id t).smul_const (ev i)).const_add y
  exact h1.comp_hasDerivAt t h2

/-- The mean of the exponential of an increment of a smooth function. -/
lemma avg_exp [NeZero d] {φ : Eu d → ℝ} (h : Smooth φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ y : Eu d,
      avg (fun e => Real.exp (φ (y + (η * sgn e) • ev e.1) - φ y)) ≤
        Real.exp (-(η ^ 2 * tst φ y / (2 * d)) + C * η ^ 3) := by
  have hd := d_pos (d := d)
  have hM1 : ∀ i, ∃ M, 0 ≤ M ∧ ∀ x, |pd i φ x| ≤ M := fun i =>
    bdd_of_supp (pd_smooth h i).continuous (pd_supp hc i)
  have hM2 : ∀ i, ∃ M, 0 ≤ M ∧ ∀ x, |pd i (pd i φ) x| ≤ M := fun i =>
    bdd_of_supp (pd_smooth (pd_smooth h i) i).continuous (pd_supp (pd_supp hc i) i)
  have hL : ∀ i, ∃ L : NNReal, LipschitzWith L (pd i (pd i φ)) := fun i =>
    (pd_smooth (pd_smooth h i) i).lipschitzWith_of_hasCompactSupport (pd_supp (pd_supp hc i) i) (by simp)
  choose M1 h10 h1 using hM1
  choose M2 h20 h2 using hM2
  choose L0 h3 using hL
  set M := ∑ i, M1 i + ∑ i, M2 i
  set L : ℝ := ∑ i, (L0 i : ℝ)
  have hM0 : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun i _ => h10 i) (Finset.sum_nonneg fun i _ => h20 i)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => (L0 i).2
  have hM1 : ∀ i x, |pd i φ x| ≤ M := fun i x => (h1 i x).trans <|
    (Finset.single_le_sum (fun i _ => h10 i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h20 i))
  have hM2 : ∀ i x, |pd i (pd i φ) x| ≤ M := fun i x => (h2 i x).trans <|
    (Finset.single_le_sum (fun i _ => h20 i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => h10 i))
  have hLi : ∀ i, (L0 i : ℝ) ≤ L := fun i =>
    Finset.single_le_sum (f := fun i => (L0 i : ℝ)) (fun i _ => (L0 i).2) (Finset.mem_univ i)
  set N := 2 * M + L
  have hN0 : 0 ≤ N := by positivity
  set C := L + (2 * M * (M + L) + (M + L) ^ 2) / 2 + N ^ 3
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, 1 / (N + 1), by positivity, fun η hη hη0 y => ?_⟩
  have hηN : η * N ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hη0; nlinarith
  have hη1 : η ≤ 1 := hη0.trans (by rw [div_le_one (by positivity)]; linarith)
  have key : ∀ e : Dir d, Real.exp (φ (y + (η * sgn e) • ev e.1) - φ y) ≤
      1 + sgn e * (η * pd e.1 φ y) +
        (η ^ 2 * (pd e.1 (pd e.1 φ) y + pd e.1 φ y ^ 2) / 2 + C * η ^ 3) := fun e => by
    set i := e.1
    set p := pd i φ y with hp
    set q := pd i (pd i φ) y with hq
    have hs2 := sgn_sq e
    have hsa : |sgn e| = 1 := sgn_abs e
    have hab : |η * sgn e| = η := by rw [abs_mul, hsa, mul_one, abs_of_pos hη]
    have e1 := expand (g := fun t : ℝ => φ (y + t • ev i)) (g₁ := fun t : ℝ => pd i φ (y + t • ev i))
      (g₂ := fun t : ℝ => pd i (pd i φ) (y + t • ev i)) (line_deriv h y i) (line_deriv (pd_smooth h i) y i) hL0
      (fun t => by
        have h4 := (h3 i).dist_le_mul (y + t • ev i) (y + (0 : ℝ) • ev i)
        rw [Real.dist_eq, dist_eq_norm, zero_smul, add_zero, add_sub_cancel_left, norm_smul, norm_ev,
          mul_one, Real.norm_eq_abs] at h4
        rw [zero_smul, add_zero]
        exact h4.trans (mul_le_mul_of_nonneg_right (hLi i) (abs_nonneg _))) (η * sgn e)
    simp only [zero_smul, add_zero] at e1
    rw [hab, ← hp, ← hq, mul_pow, hs2, mul_one] at e1
    set a := φ (y + (η * sgn e) • ev i) - φ y with ha
    set b := a - η * sgn e * p with hb
    have hpM := hM1 i y
    have hqM := hM2 i y
    rw [← hp] at hpM
    rw [← hq] at hqM
    have hb0 : |b - η ^ 2 * q / 2| ≤ L * η ^ 3 := e1
    have hb1 : |b| ≤ η ^ 2 * (M + L) := by
      have h5 := abs_add_le (b - η ^ 2 * q / 2) (η ^ 2 * q / 2)
      rw [sub_add_cancel] at h5
      have h6 : |η ^ 2 * q / 2| ≤ η ^ 2 * M := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hη 2), abs_two]
        have := mul_le_mul_of_nonneg_left hqM (pow_pos hη 2).le
        have : 0 ≤ η ^ 2 * |q| := by positivity
        linarith
      have h7 : L * η ^ 3 ≤ η ^ 2 * L := by
        have : η ^ 3 ≤ η ^ 2 := pow_le_pow_of_le_one hη.le hη1 (by norm_num)
        nlinarith
      linarith
    have hlin : |η * sgn e * p| ≤ η * M := by
      rw [abs_mul, hab]; exact mul_le_mul_of_nonneg_left hpM hη.le
    have hae : a = η * sgn e * p + b := by rw [hb]; ring
    have haN : |a| ≤ η * N := by
      rw [hae]
      refine (abs_add_le _ _).trans ((add_le_add hlin hb1).trans ?_)
      have : η ^ 2 * (M + L) ≤ η * (M + L) := by
        have : η ^ 2 ≤ η := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      simp only [N]; linarith
    have h8 := exp_le_cubic (haN.trans hηN)
    have h9 : |a| ^ 3 ≤ N ^ 3 * η ^ 3 := by
      rw [← mul_pow, mul_comm N]; exact pow_le_pow_left₀ (abs_nonneg _) haN 3
    have h10 : a ^ 2 ≤ η ^ 2 * p ^ 2 + η ^ 3 * (2 * M * (M + L) + (M + L) ^ 2) := by
      have g1 : a ^ 2 = η ^ 2 * p ^ 2 * sgn e ^ 2 + 2 * (η * sgn e * p * b) + b ^ 2 := by rw [hae]; ring
      have g2 : η * sgn e * p * b ≤ η * M * (η ^ 2 * (M + L)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul hlin hb1 (abs_nonneg _) (by positivity)
      have g3 : b ^ 2 ≤ (η ^ 2 * (M + L)) ^ 2 := by
        rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have g4 : (η ^ 2 * (M + L)) ^ 2 ≤ η ^ 3 * (M + L) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη.le hη1 (by norm_num)) (by positivity)
      rw [g1, hs2]; linarith
    have h11 := (abs_le.1 hb0).2
    have h12 : a = η * sgn e * p + b := hae
    calc _ ≤ 1 + a + a ^ 2 / 2 + |a| ^ 3 := h8
      _ ≤ _ := by simp only [C]; linarith
  refine (avg_mono key).trans ?_
  rw [avg_add, avg_add, avg_const, avg_sgn fun i => η * pd i φ y,
    avg_fst fun i => η ^ 2 * (pd i (pd i φ) y + pd i φ y ^ 2) / 2 + C * η ^ 3]
  have h13 : (∑ i : Fin d, (η ^ 2 * (pd i (pd i φ) y + pd i φ y ^ 2) / 2 + C * η ^ 3)) / d =
      -(η ^ 2 * tst φ y / (2 * d)) + C * η ^ 3 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [tst, lap, gsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  rw [h13, add_zero, add_comm]
  exact Real.add_one_le_exp _

/-- The occupation of the walk, in units of `r`, tested against `φ`. -/
noncomputable def occT (r : ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (φ : Eu d → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, φ (r⁻¹ • emb (x + pos ω k))) / r ^ d

/-- The exponential bound for the smooth tests. -/
theorem test_prob [NeZero d] (hd : 3 ≤ d) {φ : Eu d → ℝ} (h : Smooth φ) (hc : HasCompactSupport φ)
    {ρ : ℝ} (hρ : ∀ x ∈ tsupport φ, ‖x‖ < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ (x : Site d) (a : ℝ),
      Pr {ω | ∃ N : ℕ, a + C / r * occT r x ω N (indicator (Metric.ball 0 ρ) 1) ≤
        occT r x ω N (tst φ) / (2 * d)} ≤ C * Real.exp (-(a * r ^ (d - 2))) := by
  have hd0 := d_pos (d := d)
  obtain ⟨C₁, hC1, η₀, hη0, hav⟩ := avg_exp h hc
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp h.continuous hc
  set C := max C₁ (Real.exp (2 * M)) with hC
  have hC0 : 0 ≤ C := hC1.trans (le_max_left _ _)
  have hevt : ∀ᶠ r : ℝ in atTop, r⁻¹ ≤ η₀ ∧ r⁻¹ ≤ 1 ∧ ∀ y : Eu d, ρ ≤ ‖y‖ → ∀ e : Dir d, φ (y + (r⁻¹ * sgn e) • ev e.1) = φ y := by
    have hK : IsCompact (tsupport φ) := hc
    obtain ⟨σ, hσ, hσ1⟩ : ∃ σ < ρ, ∀ x ∈ tsupport φ, ‖x‖ ≤ σ := by
      rcases (tsupport φ).eq_empty_or_nonempty with h0 | h0
      · exact ⟨ρ - 1, by linarith, by simp [h0]⟩
      · obtain ⟨x₀, hx, hm⟩ := hK.exists_isMaxOn h0 continuous_norm.continuousOn
        exact ⟨‖x₀‖, hρ x₀ hx, fun x hx => hm hx⟩
    have t1 : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    filter_upwards [t1.eventually_le_const hη0, t1.eventually_le_const one_pos,
      t1.eventually_lt_const (sub_pos.2 hσ), eventually_gt_atTop 0] with r h1 h2 h3 h4
    refine ⟨h1, h2, fun y hy e => ?_⟩
    have g1 : y ∉ tsupport φ := fun hy' => absurd (hσ1 y hy') (by linarith)
    have g2 : y + (r⁻¹ * sgn e) • ev e.1 ∉ tsupport φ := fun hy' => by
      have h5 := hσ1 _ hy'
      have h6 := norm_sub_norm_le y (-((r⁻¹ * sgn e) • ev e.1))
      have hsa : |sgn e| = 1 := sgn_abs e
      rw [sub_neg_eq_add, norm_neg, norm_smul, norm_ev, mul_one, Real.norm_eq_abs, abs_mul, hsa, mul_one,
        abs_of_pos (by positivity)] at h6
      linarith
    rw [image_eq_zero_of_notMem_tsupport g1, image_eq_zero_of_notMem_tsupport g2]
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hevt, eventually_gt_atTop 0] with r ⟨h1, h2, h3⟩ hr x a
  set η := r⁻¹ with hη
  have hη' : 0 < η := by positivity
  let S : ℕ → Steps d → Eu d := fun k ω => η • emb (x + pos ω k)
  let q : Eu d → ℝ := fun y => η ^ 2 * tst φ y / (2 * d) - C * η ^ 3 * indicator (Metric.ball 0 ρ) 1 y
  have hstep : ∀ y : Eu d, avg (fun e => Real.exp (φ (y + (η * sgn e) • ev e.1))) ≤
      Real.exp (φ y - q y) := fun y => by
    have e1 : avg (fun e => Real.exp (φ (y + (η * sgn e) • ev e.1))) =
        Real.exp (φ y) * avg (fun e => Real.exp (φ (y + (η * sgn e) • ev e.1) - φ y)) := by
      rw [← avg_mul_left]; congr 1; funext e; rw [← Real.exp_add]; ring_nf
    rw [e1, sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases hy : ‖y‖ < ρ
    · refine (hav η hη' h1 y).trans (Real.exp_le_exp.2 ?_)
      have : y ∈ Metric.ball (0 : Eu d) ρ := by simpa using hy
      simp only [q, indicator_of_mem this, Pi.one_apply, mul_one]
      have : C₁ * η ^ 3 ≤ C * η ^ 3 := by gcongr; exact le_max_left _ _
      linarith
    · have hy' := not_lt.1 hy
      have g1 : y ∉ tsupport φ := fun h' => hy (hρ y h')
      have g2 : y ∉ Metric.ball (0 : Eu d) ρ := by simpa using hy'
      simp [q, tst_zero g1, indicator_of_notMem g2, h3 y hy']
  let Z : ℕ → Steps d → ℝ := fun k ω =>
    Real.exp (φ (S k ω) + ∑ j ∈ Finset.range k, q (S j ω) + (M - a * r ^ (d - 2)))
  have hv := ville (d := d) (t := fun k => k) (ℓ := fun _ => 1) rfl (fun _ => rfl) (Z := Z)
    (c := C * Real.exp (-(a * r ^ (d - 2)))) (fun k => by
      have h5 : Dep (d := d) k fun ω => φ (S k ω) := (dep_pos le_rfl).comp fun y => φ (η • emb (x + y))
      have h6 : Dep (d := d) k fun ω => ∑ j ∈ Finset.range k, q (S j ω) := Dep.sum fun j hj =>
        (dep_pos (Finset.mem_range.1 hj).le).comp fun y => q (η • emb (x + y))
      exact h5.comp2 h6 fun u v => Real.exp (u + v + (M - a * r ^ (d - 2))))
    (fun _ _ => (Real.exp_pos _).le) (fun k ω => by
      have e1 : ∀ ω', Z (k + 1) (splice k ω ω') = Real.exp (∑ j ∈ Finset.range (k + 1), q (S j ω) +
          (M - a * r ^ (d - 2))) * Real.exp (φ (S k ω + (η * sgn (ω' 0)) • ev (ω' 0).1)) := fun ω' => by
        have g1 : S (k + 1) (splice k ω ω') = S k ω + (η * sgn (ω' 0)) • ev (ω' 0).1 := by
          simp only [S]
          rw [pos_splice_add, ← add_assoc, emb_add (x + pos ω k), smul_add]
          congr 1
          have : pos ω' 1 = vec (ω' 0) := by simp [pos]
          rw [this, emb_vec, smul_smul]
        have g2 : ∑ j ∈ Finset.range (k + 1), q (S j (splice k ω ω')) = ∑ j ∈ Finset.range (k + 1), q (S j ω) :=
          Finset.sum_congr rfl fun j hj => by
            simp only [S]; rw [pos_splice_le (by have := Finset.mem_range.1 hj; omega)]
        simp only [Z]
        rw [g1, g2, ← Real.exp_add]; ring_nf
      simp only [e1]
      rw [integral_const_mul, integral_first fun e => Real.exp (φ (S k ω + (η * sgn e) • ev e.1))]
      refine (mul_le_mul_of_nonneg_left (hstep (S k ω)) (Real.exp_pos _).le).trans (le_of_eq ?_)
      simp only [Z]
      rw [← Real.exp_add, Finset.sum_range_succ]; ring_nf)
    (fun ω => by
      simp only [Z, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [show φ (S 0 ω) + (M - a * r ^ (d - 2)) = (φ (S 0 ω) + M) + -(a * r ^ (d - 2)) by ring, Real.exp_add]
      refine mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.2 ?_) (le_max_right _ _)) (Real.exp_pos _).le
      linarith [(abs_le.1 (hM (S 0 ω))).2])
  refine (Pr_mono ?_).trans hv
  rintro ω ⟨N, hN⟩
  refine ⟨N, Real.one_le_exp ?_⟩
  have e2 : ∑ j ∈ Finset.range N, q (S j ω) = r ^ (d - 2) * (occT r x ω N (tst φ) / (2 * d) -
      C / r * occT r x ω N (indicator (Metric.ball 0 ρ) 1)) := by
    have hrd : r ^ d = r ^ (d - 2) * r ^ 2 := by rw [← pow_add]; congr 1; omega
    simp only [q, occT, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, S, hrd, hη]
    field_simp
  rw [e2]
  have h7 := (abs_le.1 (hM (S N ω))).1
  have h8 : r ^ (d - 2) * a ≤ r ^ (d - 2) * (occT r x ω N (tst φ) / (2 * d) -
      C / r * occT r x ω N (indicator (Metric.ball 0 ρ) 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end PartialCubeProfiles
