import Conjectures.CroftRotation.Profile
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Copies wedged between half-spaces

`body ε v` is the body of revolution with axis `v` cut out by the half-spaces
`⟪y, u⟫ ≤ 1 - ε f (∠ u v)`. `container ε e₁ e₂ e₃` is the convex set `K` of the counterexample.
`exists_translate` shows that `K` holds a translate of every `body ε v`, `barrier` that a copy at
angle `r n` from `e₁` is low or high according to the parity of `n`, and `axis_fixed` that a
continuous motion starting at the axis `e₁` keeps this axis.
-/

namespace CroftRotation

open InnerProductGeometry
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The body with axis `v`, as an intersection of half-spaces. -/
def body (ε : ℝ) (v : V) : Set V := {y | ∀ u : V, ‖u‖ = 1 → ⟪y, u⟫ ≤ 1 - ε * f (angle u v)}

lemma norm_le_of_mem_body {ε : ℝ} (hε : 0 ≤ ε) {v y : V} (hy : y ∈ body ε v) : ‖y‖ ≤ 1 + ε := by
  rcases eq_or_ne y 0 with rfl | h0
  · rw [norm_zero]; linarith
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have h := hy (‖y‖⁻¹ • y) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    have e : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by field_simp
    rw [e] at h
    nlinarith [neg_one_le_f (angle (‖y‖⁻¹ • y) v)]

lemma ball_subset_body {ε : ℝ} (hε : 0 ≤ ε) (v : V) :
    Metric.closedBall (0 : V) (1 - 40 * ε) ⊆ body ε v := by
  intro y hy u hu
  rw [mem_closedBall_zero_iff] at hy
  have h1 := real_inner_le_norm y u
  rw [hu, mul_one] at h1
  nlinarith [f_le (angle_le_pi u v)]

lemma body_eq_iInter (ε : ℝ) (v : V) :
    body ε v = ⋂ u : V, ⋂ _ : ‖u‖ = 1, {y | ⟪y, u⟫ ≤ 1 - ε * f (angle u v)} := by
  ext y; simp [body]

lemma isClosed_body (ε : ℝ) (v : V) : IsClosed (body ε v) := by
  rw [body_eq_iInter]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

lemma convex_halfspace (u : V) (a : ℝ) : Convex ℝ {y : V | ⟪y, u⟫ ≤ a} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at *
  calc s * ⟪x, u⟫ + t * ⟪y, u⟫ ≤ s * a + t * a :=
        add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    _ = a := by rw [← add_mul, hst, one_mul]

lemma convex_body (ε : ℝ) (v : V) : Convex ℝ (body ε v) := by
  rw [body_eq_iInter]
  exact convex_iInter fun u => convex_iInter fun _ => convex_halfspace _ _

lemma cos_le_sub {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) : Real.cos φ ≤ 1 - φ ^ 2 / 8 := by
  have h := Real.cos_le_one_sub_mul_cos_sq (x := φ) (by rwa [abs_of_nonneg h0])
  have : 1 / 8 * φ ^ 2 ≤ 2 / Real.pi ^ 2 * φ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_div_iff₀ (by norm_num) (by have := Real.pi_pos; positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  linarith

/-- A point where the body touches its supporting half-space in direction `u₀`. -/
lemma contact {ε a : ℝ} (hε' : ε ≤ 1 / 160) (ha : 1 ≤ a) {v u₀ : V} (hu₀ : ‖u₀‖ = 1)
    (hf : ∀ α, ε * f α ≤ 1 - a + ε * (20 * (α - angle u₀ v) ^ 2)) : a • u₀ ∈ body ε v := by
  intro u hu
  have hi : ⟪a • u₀, u⟫ = a * Real.cos (angle u₀ u) := by
    rw [real_inner_smul_left, inner_eq_cos_angle_of_norm_eq_one hu₀ hu]
  rw [hi]
  have h0 := angle_nonneg u₀ u
  have hc := cos_le_sub h0 (angle_le_pi u₀ u)
  have t1 := angle_le_angle_add_angle u₀ u v
  have t2 := angle_le_angle_add_angle u u₀ v
  rw [angle_comm u u₀] at t2
  have h3 : (angle u v - angle u₀ v) ^ 2 ≤ angle u₀ u ^ 2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  have h4 := hf (angle u v)
  have h5 : a * Real.cos (angle u₀ u) ≤ a * (1 - angle u₀ u ^ 2 / 8) :=
    mul_le_mul_of_nonneg_left hc (by linarith)
  have h6 : ε * (20 * (angle u v - angle u₀ v) ^ 2) ≤ 1 / 160 * (20 * angle u₀ u ^ 2) :=
    mul_le_mul hε' (by linarith) (by positivity) (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sq_nonneg (angle u₀ u))]

/-- The size of the tilt at scale `n`. -/
noncomputable def tilt (ε : ℝ) (n : ℕ) : ℝ := ε * r n ^ 2 / 2000

/-- The directions `cos (2 r n) e₁ ± sin (2 r n) e₂`. -/
noncomputable def wedgeDir (e₁ e₂ : V) (n : ℕ) (σ : ℝ) : V :=
  Real.cos (2 * r n) • e₁ + (σ * Real.sin (2 * r n)) • e₂

/-- The convex set of the counterexample. -/
def container (ε : ℝ) (e₁ e₂ e₃ : V) : Set V :=
  {y | ‖y‖ ≤ 3 ∧ -1 ≤ ⟪y, e₁⟫ ∧ ∀ n : ℕ, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    ⟪y, wedgeDir e₁ e₂ n σ + ((-1) ^ n * tilt ε n) • e₃⟫ ≤
      1 + ε * (1 - r n ^ 2 + Real.cos (2 * r n) * (r n ^ 2 / 200)) - tilt ε n / 2}

lemma container_eq (ε : ℝ) (e₁ e₂ e₃ : V) : container ε e₁ e₂ e₃ =
    Metric.closedBall 0 3 ∩ ({y | ⟪y, -e₁⟫ ≤ 1} ∩ ⋂ n : ℕ, ⋂ σ : ℝ, ⋂ _ : σ = 1 ∨ σ = -1,
      {y | ⟪y, wedgeDir e₁ e₂ n σ + ((-1) ^ n * tilt ε n) • e₃⟫ ≤
      1 + ε * (1 - r n ^ 2 + Real.cos (2 * r n) * (r n ^ 2 / 200)) - tilt ε n / 2}) := by
  ext y
  simp only [container, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_zero_iff,
    Set.mem_iInter, inner_neg_right]
  rw [neg_le]

lemma isClosed_container (ε : ℝ) (e₁ e₂ e₃ : V) : IsClosed (container ε e₁ e₂ e₃) := by
  rw [container_eq]
  refine Metric.isClosed_closedBall.inter ((isClosed_le (by fun_prop) continuous_const).inter ?_)
  exact isClosed_iInter fun n => isClosed_iInter fun σ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

lemma convex_container (ε : ℝ) (e₁ e₂ e₃ : V) : Convex ℝ (container ε e₁ e₂ e₃) := by
  rw [container_eq]
  refine (convex_closedBall _ _).inter ((convex_halfspace _ _).inter ?_)
  exact convex_iInter fun n => convex_iInter fun σ => convex_iInter fun _ => convex_halfspace _ _

/-- Three orthogonal unit vectors. -/
structure Frame (e₁ e₂ e₃ : V) : Prop where
  n1 : ‖e₁‖ = 1
  n2 : ‖e₂‖ = 1
  n3 : ‖e₃‖ = 1
  o12 : ⟪e₁, e₂⟫ = 0
  o13 : ⟪e₁, e₃⟫ = 0
  o23 : ⟪e₂, e₃⟫ = 0

variable {e₁ e₂ e₃ : V} (F : Frame e₁ e₂ e₃)
include F

lemma norm_wedgeDir (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ‖wedgeDir e₁ e₂ n σ‖ = 1 := by
  have h2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have : ‖wedgeDir e₁ e₂ n σ‖ ^ 2 = 1 := by
    rw [wedgeDir, norm_add_sq_real, norm_smul, norm_smul, F.n1, F.n2, real_inner_smul_left,
      real_inner_smul_right, F.o12]
    simp only [mul_one, Real.norm_eq_abs, sq_abs, mul_zero, add_zero, mul_pow, h2, one_mul]
    exact Real.cos_sq_add_sin_sq _
  nlinarith [norm_nonneg (wedgeDir e₁ e₂ n σ)]

lemma angle_wedgeDir (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    angle (wedgeDir e₁ e₂ n σ) e₁ = 2 * r n := by
  have : ⟪wedgeDir e₁ e₂ n σ, e₁⟫ = Real.cos (2 * r n) := by
    rw [wedgeDir, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, F.n1, real_inner_comm, F.o12]
    ring
  rw [angle, this, norm_wedgeDir F n hσ, F.n1, mul_one, div_one, Real.arccos_cos]
  · linarith [r_pos n]
  · linarith [r_le n, Real.pi_gt_d2]

lemma inner_wedgeDir_e₃ (n : ℕ) (σ : ℝ) : ⟪wedgeDir e₁ e₂ n σ, e₃⟫ = 0 := by
  rw [wedgeDir, inner_add_left, real_inner_smul_left, real_inner_smul_left, F.o13, F.o23]; ring

/-- The angle conditions of the key inequality. -/
lemma key_vec (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : V) :
    0 ≤ f (angle (wedgeDir e₁ e₂ n σ) v) + Real.cos (2 * r n) *
        (f (Real.pi - angle e₁ v) + r n ^ 2 / 200) - r n ^ 2 + 1 ∧
      (angle e₁ v ≤ r n / 2 ∨ 2 * r n ≤ angle e₁ v → r n ^ 2 / 1000 ≤
        f (angle (wedgeDir e₁ e₂ n σ) v) + Real.cos (2 * r n) *
          (f (Real.pi - angle e₁ v) + r n ^ 2 / 200) - r n ^ 2 + 1) := by
  have a := angle_wedgeDir F n hσ
  have t1 := angle_le_angle_add_angle e₁ (wedgeDir e₁ e₂ n σ) v
  have t2 := angle_le_angle_add_angle (wedgeDir e₁ e₂ n σ) v e₁
  have t3 := angle_le_angle_add_angle (wedgeDir e₁ e₂ n σ) e₁ v
  have t4 := angle_le_angle_add_angle e₁ (-v) (wedgeDir e₁ e₂ n σ)
  rw [angle_neg_right, angle_neg_left] at t4
  rw [angle_comm v e₁] at t2
  rw [angle_comm e₁ (wedgeDir _ _ _ _)] at t1 t4
  rw [angle_comm v (wedgeDir _ _ _ _)] at t4
  exact key_inequality n (angle_nonneg _ _) (angle_le_pi _ _) (angle_nonneg _ _) (angle_le_pi _ _)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- A copy at angle `r n` from `e₁` is low for even `n` and high for odd `n`. -/
theorem barrier {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4000) (n : ℕ) {v w : V}
    (hv : angle e₁ v = r n) (h : ∀ y ∈ body ε v, y + w ∈ container ε e₁ e₂ e₃) :
    (-1) ^ n * ⟪w, e₃⟫ ≤ -(1 / 2) := by
  have hr := r_pos n
  have hr' := r_le n
  have hr2 : r n ^ 2 ≤ 1 := by nlinarith
  have hw1 : ε * (r n ^ 2 / 200) ≤ ⟪w, e₁⟫ := by
    have hm : (1 + ε * (r n ^ 2 / 200)) • (-e₁) ∈ body ε v := by
      refine contact (by linarith) (by nlinarith [mul_pos hε (pow_pos hr 2)])
        (by rw [norm_neg, F.n1]) fun α => ?_
      rw [angle_neg_left, hv]
      have := mul_le_mul_of_nonneg_left (f_le_qq n α) hε.le
      unfold qq at this
      nlinarith
    have := (h _ hm).2.1
    rw [inner_add_left, real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq, F.n1]
      at this
    linarith
  have hs : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      1 + ε * (1 - r n ^ 2) + Real.cos (2 * r n) * ⟪w, e₁⟫ + σ * Real.sin (2 * r n) * ⟪w, e₂⟫
        + (-1) ^ n * tilt ε n * ⟪w, e₃⟫ ≤
      1 + ε * (1 - r n ^ 2 + Real.cos (2 * r n) * (r n ^ 2 / 200)) - tilt ε n / 2 := by
    intro σ hσ
    have a := angle_wedgeDir F n hσ
    have t1 := angle_le_angle_add_angle (wedgeDir e₁ e₂ n σ) e₁ v
    have hm : (1 + ε * (1 - r n ^ 2)) • wedgeDir e₁ e₂ n σ ∈ body ε v := by
      refine contact (by linarith) (by nlinarith) (norm_wedgeDir F n hσ) fun α => ?_
      have h1 := mul_le_mul_of_nonneg_left (f_le_pp n α) hε.le
      have h2 : (max 0 (α - 3 * r n)) ^ 2 ≤ (α - angle (wedgeDir e₁ e₂ n σ) v) ^ 2 := by
        rcases le_total (α - 3 * r n) 0 with h | h
        · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [max_eq_right h]
          exact pow_le_pow_left₀ h (by linarith) 2
      have h3 := mul_le_mul_of_nonneg_left h2 hε.le
      unfold pp at h1
      nlinarith [mul_nonneg hε.le (sq_nonneg (α - angle (wedgeDir e₁ e₂ n σ) v))]
    have := (h _ hm).2.2 n σ hσ
    rw [inner_add_left, real_inner_smul_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, norm_wedgeDir F n hσ, real_inner_smul_right, inner_wedgeDir_e₃ F,
      real_inner_smul_right] at this
    have e : ⟪w, wedgeDir e₁ e₂ n σ⟫ =
        Real.cos (2 * r n) * ⟪w, e₁⟫ + σ * Real.sin (2 * r n) * ⟪w, e₂⟫ := by
      rw [wedgeDir, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [e] at this
    linarith
  have h1 := hs 1 (Or.inl rfl)
  have h2 := hs (-1) (Or.inr rfl)
  have ht : 0 < tilt ε n := by unfold tilt; positivity
  have hc : 0 < Real.cos (2 * r n) := by linarith [(cos_facts n).1]
  have h3 := mul_le_mul_of_nonneg_left hw1 hc.le
  have : tilt ε n * ((-1) ^ n * ⟪w, e₃⟫) ≤ tilt ε n * (-(1 / 2)) := by nlinarith
  exact le_of_mul_le_mul_left this ht

/-- The bound for one tilted half-space. -/
lemma tilted_bound {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4000) (n : ℕ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {v y : V} (hy : y ∈ body ε v) :
    ⟪y, wedgeDir e₁ e₂ n σ + ((-1) ^ n * tilt ε n) • e₃⟫ ≤
      1 - ε * f (angle (wedgeDir e₁ e₂ n σ) v) + tilt ε n / 4 := by
  set u := wedgeDir e₁ e₂ n σ with hu
  set k := tilt ε n with hk
  have hr := r_pos n
  have hr' := r_le n
  have hk0 : 0 < k := by rw [hk]; unfold tilt; positivity
  have hk1 : k ≤ 1 / 100 := by
    rw [hk]; unfold tilt
    have : r n ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hs : |(-1 : ℝ) ^ n * k| = k := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hk0]
  have hn : ‖((-1 : ℝ) ^ n * k) • e₃‖ = k := by rw [norm_smul, F.n3, mul_one, Real.norm_eq_abs, hs]
  have ho : ⟪u, ((-1 : ℝ) ^ n * k) • e₃⟫ = 0 := by
    rw [real_inner_smul_right, inner_wedgeDir_e₃ F, mul_zero]
  have hu1 : ‖u‖ = 1 := norm_wedgeDir F n hσ
  have hang : angle u (u + ((-1 : ℝ) ^ n * k) • e₃) ≤ k := by
    rw [angle_add_eq_arctan_of_inner_eq_zero ho (by rw [← norm_ne_zero_iff, hu1]; norm_num),
      hn, hu1, div_one]
    exact Real.arctan_le_self hk0.le
  set U := u + ((-1 : ℝ) ^ n * k) • e₃
  have hU2 : ‖U‖ ^ 2 = 1 + k ^ 2 := by
    rw [norm_add_sq_real, ho, hn, hu1]; ring
  have hU1 : 1 ≤ ‖U‖ := by nlinarith [norm_nonneg U]
  have hU3 : ‖U‖ ≤ 1 + k ^ 2 / 2 := by nlinarith [norm_nonneg U, sq_nonneg (k ^ 2)]
  have hy' := hy (‖U‖⁻¹ • U) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)])
  rw [real_inner_smul_right, angle_smul_left_of_pos _ _ (by positivity),
    inv_mul_le_iff₀ (by linarith)] at hy'
  have t1 := angle_le_angle_add_angle u U v
  have t2 := angle_le_angle_add_angle U u v
  rw [angle_comm U u] at t2
  have hl := f_lip (angle_nonneg u v) (angle_le_pi u v) (angle_nonneg U v) (angle_le_pi U v)
  have hd : |angle u v - angle U v| ≤ k := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : 1 - ε * f (angle U v) ≤ 1 - ε * f (angle u v) + k / 20 := by
    have : ε * f (angle u v) ≤ ε * (f (angle U v) + 200 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    nlinarith
  have h2 : 1 - ε * f (angle u v) ≤ 2 := by nlinarith [neg_one_le_f (angle u v)]
  have h3 : 0 ≤ 1 - ε * f (angle u v) + k / 20 := by
    nlinarith [f_le (angle_le_pi u v)]
  calc ⟪y, U⟫ ≤ ‖U‖ * (1 - ε * f (angle U v)) := hy'
    _ ≤ ‖U‖ * (1 - ε * f (angle u v) + k / 20) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ (1 + k ^ 2 / 2) * (1 - ε * f (angle u v) + k / 20) := mul_le_mul_of_nonneg_right hU3 h3
    _ ≤ 1 - ε * f (angle u v) + k / 4 := by nlinarith

/-- The container holds a translate of the body for every axis. -/
theorem exists_translate {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4000) (v : V) :
    ∃ w : V, ∀ y ∈ body ε v, y + w ∈ container ε e₁ e₂ e₃ := by
  set R := angle e₁ v with hR
  obtain ⟨ζ, hζ1, hζ⟩ : ∃ ζ : ℝ, |ζ| ≤ 1 ∧
      ∀ n, r n / 2 < R → R < 2 * r n → (-1) ^ n * ζ = -1 := by
    by_cases h : ∃ m, r m / 2 < R ∧ R < 2 * r m
    · obtain ⟨m, h1, h2⟩ := h
      refine ⟨-(-1) ^ m, by simp, fun n h3 h4 => ?_⟩
      have : n = m := by
        rcases lt_trichotomy n m with h | h | h
        · linarith [r_lt_step h, r_pos n]
        · exact h
        · linarith [r_lt_step h, r_pos m]
      subst this
      rw [mul_neg, ← mul_pow]; norm_num
    · exact ⟨0, by simp, fun n h1 h2 => (h ⟨n, h1, h2⟩).elim⟩
  have hf0 := neg_one_le_f (Real.pi - R)
  have hf1 := f_le (t := Real.pi - R) (by linarith [angle_nonneg e₁ v])
  refine ⟨(-(ε * f (Real.pi - R))) • e₁ + ζ • e₃, fun y hy => ⟨?_, ?_, fun n σ hσ => ?_⟩⟩
  · have h1 := norm_le_of_mem_body hε.le hy
    have h2 : |ε * f (Real.pi - R)| ≤ 1 / 10 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    calc _ ≤ ‖y‖ + (‖(-(ε * f (Real.pi - R))) • e₁‖ + ‖ζ • e₃‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = ‖y‖ + (|ε * f (Real.pi - R)| + |ζ|) := by
          rw [norm_smul, norm_smul, F.n1, F.n3, mul_one, mul_one, Real.norm_eq_abs, abs_neg,
            Real.norm_eq_abs]
      _ ≤ 3 := by linarith
  · have h := hy (-e₁) (by rw [norm_neg, F.n1])
    rw [angle_neg_left, inner_neg_right] at h
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, F.n1, real_inner_comm e₁ e₃, F.o13]
    linarith
  · have h1 := tilted_bound F hε hε' n hσ hy
    obtain ⟨k1, k2⟩ := key_vec F n hσ v
    have e : ⟪(-(ε * f (Real.pi - R))) • e₁ + ζ • e₃,
        wedgeDir e₁ e₂ n σ + ((-1) ^ n * tilt ε n) • e₃⟫ =
        -(ε * f (Real.pi - R)) * Real.cos (2 * r n) + ((-1) ^ n * ζ) * tilt ε n := by
      have a1 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm, F.o13]
      have a2 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm, F.o23]
      simp only [wedgeDir, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, F.n1, F.n3, F.o12, F.o13, a1, a2]
      ring
    rw [inner_add_left, e]
    have ht : tilt ε n = ε * (r n ^ 2 / 1000) / 2 := by unfold tilt; ring
    have ht0 : 0 < tilt ε n := by have := r_pos n; unfold tilt; positivity
    by_cases hin : r n / 2 < R ∧ R < 2 * r n
    · rw [hζ n hin.1 hin.2]
      nlinarith [mul_nonneg hε.le k1]
    · have h3 : R ≤ r n / 2 ∨ 2 * r n ≤ R := by
        by_contra hc
        push Not at hc
        exact hin hc
      have h4 := mul_le_mul_of_nonneg_left (k2 h3) hε.le
      have h5 : (-1) ^ n * ζ ≤ 1 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hζ1
      have h6 := mul_le_mul_of_nonneg_right h5 ht0.le
      nlinarith

/-- A continuous motion inside the container that starts at the axis `e₁` keeps that axis. -/
theorem axis_fixed {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4000) {v w : ℝ → V} (hv : Continuous v)
    (hw : Continuous w) (hv1 : ∀ t, ‖v t‖ = 1) (h0 : v 0 = e₁)
    (h : ∀ t, ∀ y ∈ body ε (v t), y + w t ∈ container ε e₁ e₂ e₃) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    v t₁ = e₁ := by
  have e0 : e₁ ≠ 0 := by rw [← norm_ne_zero_iff, F.n1]; norm_num
  have v0 : ∀ t, v t ≠ 0 := fun t => by rw [← norm_ne_zero_iff, hv1]; norm_num
  set R : ℝ → ℝ := fun t => angle e₁ (v t) with hR
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun t =>
    (continuousAt_angle (x := (e₁, v t)) e0 (v0 t)).comp (f := fun s => (e₁, v s))
      (by fun_prop)
  by_contra hne
  have hpos : 0 < R t₁ := by
    refine lt_of_le_of_ne (angle_nonneg _ _) fun h' => hne ?_
    exact (eq_of_angle_eq_zero_of_norm_eq h'.symm (by rw [F.n1, hv1])).symm
  have hcomp : IsCompact (Set.Icc 0 t₁ ∩ {t | R t = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hRc continuous_const)
  obtain ⟨t₀, ⟨ht₀, hz⟩, hmax⟩ := hcomp.exists_isGreatest
    ⟨0, ⟨le_rfl, ht₁⟩, by change angle e₁ (v 0) = 0; rw [h0]; exact angle_self e0⟩
  have hlt : t₀ < t₁ := lt_of_le_of_ne ht₀.2 fun h' => by
    rw [← h'] at hpos; exact hpos.ne' hz
  have hw3 : ContinuousAt (fun t => ⟪w t, e₃⟫) t₀ := by fun_prop
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hw3 (1 / 2) (by norm_num)
  set t₂ := min (t₀ + η / 2) t₁
  have ht2 : t₀ < t₂ := lt_min (by linarith) hlt
  have ht2' : t₂ ≤ t₁ := min_le_right _ _
  have hp2 : 0 < R t₂ := by
    refine lt_of_le_of_ne (angle_nonneg _ _) fun h' => ?_
    exact absurd (hmax ⟨⟨ht₀.1.trans ht2.le, ht2'⟩, h'.symm⟩) (not_le.2 ht2)
  have hit : ∀ n, r n < R t₂ → (-1) ^ n * ⟪w t₀, e₃⟫ < 0 := by
    intro n hn
    obtain ⟨t, ht, htR⟩ := intermediate_value_Icc ht2.le hRc.continuousOn
      ⟨by rw [show R t₀ = 0 from hz]; exact (r_pos n).le, hn.le⟩
    have b := barrier F hε hε' n htR (h t)
    have d := hη' (x := t) (by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [ht.1]
      · linarith [ht.2, min_le_left (t₀ + η / 2) t₁])
    rw [Real.dist_eq, abs_lt] at d
    rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e] at b ⊢ <;> linarith [d.1, d.2]
  obtain ⟨n, hn⟩ : ∃ n, r n < R t₂ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp2 (by norm_num : (1 : ℝ) / 16 < 1)
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    unfold r
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  have a1 := hit n hn
  have a2 := hit (n + 1) (by linarith [r_lt_step (Nat.lt_succ_self n), r_pos n])
  rw [pow_succ] at a2
  linarith

end CroftRotation
