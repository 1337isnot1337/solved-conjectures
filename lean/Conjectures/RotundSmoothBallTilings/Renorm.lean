import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Mul

/-!
# Adding smooth convex penalties to a norm

Let `N` be a seminorm on a real vector space, let `lam p` be linear functionals with
`|lam p z| ≤ 3 * N z`, and let `c p ≥ 0`. This file constructs the seminorm `N'` whose closed unit
ball is the set of all `z` with `N z ^ 2 + ∑ p, c p * (|lam p z| - 1)₊ ^ 2 ≤ 1`. The infinite sum
is expressed by the condition that every finite partial sum is at most `1`. If only
finitely many penalties are active on a subspace `W`, then rotundity and smoothness of `N` give the
corresponding property of `N'` for vectors in `W`.
-/

open Set Filter Topology

namespace RotundSmoothBallTilings

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Rotundity of a seminorm: the unit sphere contains no segment midpoint. -/
def RotN (N : Seminorm ℝ E) : Prop :=
  ∀ x y, N x = 1 → N y = 1 → N ((1 / 2 : ℝ) • (x + y)) = 1 → x = y

/-- Smoothness of a seminorm: all two-sided directional derivatives exist where it is not zero. -/
def SmN (N : Seminorm ℝ E) : Prop :=
  ∀ z w, N z ≠ 0 → ∃ l : ℝ, HasDerivAt (fun t : ℝ ↦ N (z + t • w)) l 0

lemma seminorm_smul_nonneg (N : Seminorm ℝ E) {r : ℝ} (hr : 0 ≤ r) (z : E) :
    N (r • z) = r * N z := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hr]

/-- A seminorm is determined by the multiples of a vector in its unit ball. -/
lemma le_of_ball {p q : Seminorm ℝ E} {z : E}
    (h : ∀ r : ℝ, 0 < r → p (r • z) ≤ 1 → q (r • z) ≤ 1) : q z ≤ p z := by
  refine le_of_forall_gt fun r hr ↦ ?_
  have key : q z ≤ p z + (r - p z) / 2 := by
    have h0 : 0 < p z + (r - p z) / 2 := by have := apply_nonneg p z; linarith
    have h1 := h _ (inv_pos.2 h0) (by
      rw [seminorm_smul_nonneg _ (inv_pos.2 h0).le, inv_mul_le_iff₀ h0]; linarith)
    rwa [seminorm_smul_nonneg _ (inv_pos.2 h0).le, inv_mul_le_iff₀ h0, mul_one] at h1
  linarith

/-! ### The penalty function -/

/-- The function `t ↦ (|t| - 1)₊ ^ 2`. -/
noncomputable def hinge (t : ℝ) : ℝ := max (|t| - 1) 0 ^ 2

lemma hinge_nonneg (t : ℝ) : 0 ≤ hinge t := sq_nonneg _

lemma hinge_neg (t : ℝ) : hinge (-t) = hinge t := by simp [hinge]

lemma hinge_eq_zero {t : ℝ} (h : |t| ≤ 1) : hinge t = 0 := by
  simp [hinge, max_eq_right (sub_nonpos.2 h)]

lemma continuous_hinge : Continuous hinge := by unfold hinge; fun_prop

lemma convexOn_hinge : ConvexOn ℝ univ hinge := by
  have h : ConvexOn ℝ univ fun t : ℝ ↦ max (|t| - 1) 0 := by
    refine ConvexOn.sup ?_ (convexOn_const 0 convex_univ)
    have := (convexOn_norm (E := ℝ) convex_univ).add_const (-1)
    exact this
  exact h.pow (fun _ _ ↦ le_max_right _ _) 2

lemma hasDerivAt_sq_max (s : ℝ) : HasDerivAt (fun x : ℝ ↦ max x 0 ^ 2) (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    simp [max_eq_right (le_of_lt (mem_Iio.1 hx))]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h2 : (fun h : ℝ ↦ h ^ 2) =o[𝓝 0] fun h : ℝ ↦ h := by
      simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound 1 (.of_forall fun x ↦ ?_)) h2
    simp only [zero_add, max_self, smul_eq_mul, mul_zero, sub_zero, one_mul, norm_pow,
      Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)) 2
  · rw [max_eq_left h.le]
    have := hasDerivAt_pow 2 s
    refine HasDerivAt.congr_of_eventuallyEq (f := fun x : ℝ ↦ x ^ 2) (by simpa using this) ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    simp [max_eq_left (le_of_lt (mem_Ioi.1 hx))]

lemma exists_hasDerivAt_hinge (t : ℝ) : ∃ d, HasDerivAt hinge d t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ max (x - 1) 0 ^ 2) _ t :=
    HasDerivAt.comp t (h₂ := fun x : ℝ ↦ max x 0 ^ 2) (hasDerivAt_sq_max (t - 1))
      ((hasDerivAt_id t).sub_const 1)
  have h2 : HasDerivAt (fun x : ℝ ↦ max (-x - 1) 0 ^ 2) _ t :=
    HasDerivAt.comp t (h₂ := fun x : ℝ ↦ max x 0 ^ 2) (hasDerivAt_sq_max (-t - 1))
      ((hasDerivAt_neg t).sub_const 1)
  refine ⟨_, (h1.add h2).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)⟩
  simp only [hinge, Pi.add_apply]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_right (a := -x - 1) (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right (a := x - 1) (by linarith)]; ring

/-! ### Finite penalty sums -/

variable {Q : Type*}

/-- The square of `N` plus finitely many penalties. -/
noncomputable def psi (N : Seminorm ℝ E) (lam : Q → E →ₗ[ℝ] ℝ) (c : Q → ℝ) (A : Finset Q)
    (z : E) : ℝ :=
  N z ^ 2 + ∑ p ∈ A, c p * hinge (lam p z)

section
variable {N : Seminorm ℝ E} {lam : Q → E →ₗ[ℝ] ℝ} {c : Q → ℝ}

lemma sq_le_psi (hc : ∀ p, 0 ≤ c p) (A : Finset Q) (z : E) : N z ^ 2 ≤ psi N lam c A z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hc p) (hinge_nonneg _))

lemma psi_neg (A : Finset Q) (z : E) : psi N lam c A (-z) = psi N lam c A z := by
  simp [psi, hinge_neg]

lemma psi_zero (A : Finset Q) : psi N lam c A 0 = 0 := by
  simp [psi, hinge_eq_zero]

lemma convexOn_sq (N : Seminorm ℝ E) : ConvexOn ℝ univ fun z ↦ N z ^ 2 :=
  N.convexOn.pow (fun _ _ ↦ apply_nonneg N _) 2

lemma convexOn_penalties (hc : ∀ p, 0 ≤ c p) (A : Finset Q) :
    ConvexOn ℝ univ fun z ↦ ∑ p ∈ A, c p * hinge (lam p z) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((convexOn_hinge.comp_linearMap (lam a)).smul (hc a)).add ih

lemma convexOn_psi (hc : ∀ p, 0 ≤ c p) (A : Finset Q) : ConvexOn ℝ univ (psi N lam c A) :=
  (convexOn_sq N).add (convexOn_penalties hc A)

lemma continuous_psi_smul (A : Finset Q) (z : E) :
    Continuous fun t : ℝ ↦ psi N lam c A (t • z) := by
  have := continuous_hinge
  simp only [psi, map_smul_eq_mul, map_smul, smul_eq_mul]
  fun_prop

/-- The square of a smooth seminorm is differentiable along every line. -/
lemma exists_hasDerivAt_sq (hN : SmN N) (z w : E) :
    ∃ l, HasDerivAt (fun t : ℝ ↦ N (z + t • w) ^ 2) l 0 := by
  by_cases hz : N z = 0
  · refine ⟨0, ?_⟩
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h2 : (fun h : ℝ ↦ h ^ 2) =o[𝓝 0] fun h : ℝ ↦ h := by
      simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound (N w ^ 2) (.of_forall fun x ↦ ?_)) h2
    have h1 : N (z + x • w) ≤ |x| * N w := by
      simpa [hz, map_smul_eq_mul] using map_add_le_add N z (x • w)
    simp only [zero_add, zero_smul, add_zero, hz, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, norm_pow, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg N _)]
    calc _ ≤ (|x| * N w) ^ 2 := pow_le_pow_left₀ (apply_nonneg N _) h1 2
      _ = _ := by ring
  · obtain ⟨l, hl⟩ := hN z w hz
    exact ⟨_, hl.pow 2⟩

lemma exists_hasDerivAt_psi (hN : SmN N) (A : Finset Q) (z w : E) :
    ∃ l, HasDerivAt (fun t : ℝ ↦ psi N lam c A (z + t • w)) l 0 := by
  classical
  obtain ⟨l, hl⟩ := exists_hasDerivAt_sq hN z w
  have h : ∀ p, ∃ d, HasDerivAt (fun t : ℝ ↦ c p * hinge (lam p (z + t • w))) d 0 := by
    intro p
    obtain ⟨d, hd⟩ := exists_hasDerivAt_hinge (lam p (z + (0 : ℝ) • w))
    have h1 : HasDerivAt (fun t : ℝ ↦ lam p (z + t • w)) (lam p w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (lam p w)).const_add (lam p z)
    exact ⟨_, (HasDerivAt.comp (0 : ℝ) (h₂ := hinge) hd h1).const_mul (c p)⟩
  choose d hd using h
  exact ⟨_, hl.add (HasDerivAt.fun_sum (u := A) fun p _ ↦ hd p)⟩

end

/-! ### Directional derivatives of convex functions -/

/-- If a convex function has a derivative along every line through `x`, then these derivatives are
additive in the direction. -/
lemma deriv_add_of_convex {G : E → ℝ} (hG : ConvexOn ℝ univ G) {x v w : E} {a b d : ℝ}
    (ha : HasDerivAt (fun t : ℝ ↦ G (x + t • v)) a 0)
    (hb : HasDerivAt (fun t : ℝ ↦ G (x + t • w)) b 0)
    (hd : HasDerivAt (fun t : ℝ ↦ G (x + t • (v + w))) d 0) : d = a + b := by
  have key : ∀ {u : E} {l : ℝ}, HasDerivAt (fun t : ℝ ↦ G (x + t • u)) l 0 →
      HasDerivAt (fun t : ℝ ↦ G (x + (t * 2) • u)) (l * 2) 0 := by
    intro u l h
    have h2 : HasDerivAt (fun t : ℝ ↦ t * 2) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const 2
    exact HasDerivAt.comp (0 : ℝ) (h₂ := fun t : ℝ ↦ G (x + t • u)) (by simpa using h) h2
  have h := (((key ha).const_mul (1 / 2)).add ((key hb).const_mul (1 / 2))).sub hd
  have hmin : IsLocalMin ((((fun t : ℝ ↦ 1 / 2 * G (x + (t * 2) • v)) +
      fun t : ℝ ↦ 1 / 2 * G (x + (t * 2) • w))) - fun t : ℝ ↦ G (x + t • (v + w))) 0 := by
    refine .of_forall fun t ↦ ?_
    have := hG.2 (mem_univ (x + (t * 2) • v)) (mem_univ (x + (t * 2) • w))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : (1 / 2 : ℝ) • (x + (t * 2) • v) + (1 / 2 : ℝ) • (x + (t * 2) • w)
        = x + t • (v + w) := by module
    rw [e] at this
    simp only [Pi.sub_apply, Pi.add_apply, smul_eq_mul, zero_mul, zero_smul, add_zero] at this ⊢
    linarith
  have := hmin.hasDerivAt_eq_zero h
  linarith

lemma hasDerivAt_smul_dir {G : E → ℝ} {x v : E} {a : ℝ}
    (ha : HasDerivAt (fun t : ℝ ↦ G (x + t • v)) a 0) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ G (x + t • (r • v))) (a * r) 0 := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t * r) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
  have := HasDerivAt.comp (0 : ℝ) (h₂ := fun t : ℝ ↦ G (x + t • v)) (by simpa using ha) h2
  simpa [Function.comp_def, smul_smul] using this

/-! ### The new seminorm -/

/-- The seminorm whose closed unit ball is `{z | Ψ z ≤ 1}`. -/
theorem exists_renorm (N : Seminorm ℝ E) (lam : Q → E →ₗ[ℝ] ℝ) (c : Q → ℝ)
    (hc : ∀ p, 0 ≤ c p) (h3 : ∀ p z, |lam p z| ≤ 3 * N z) :
    ∃ N' : Seminorm ℝ E, ∀ z, N' z ≤ 1 ↔ ∀ A : Finset Q, psi N lam c A z ≤ 1 := by
  set C : Set E := {z | ∀ A : Finset Q, psi N lam c A z ≤ 1} with hC
  have hconv : Convex ℝ C := by
    have : C = ⋂ A : Finset Q, {z | z ∈ univ ∧ psi N lam c A z ≤ 1} := by ext; simp [hC]
    rw [this]
    exact convex_iInter fun A ↦ (convexOn_psi hc A).convex_le 1
  have hbal : Balanced ℝ C :=
    (balanced_iff_neg_mem hconv).2 fun x hx A ↦ by rw [psi_neg]; exact hx A
  have hsmall : ∀ z, N z ≤ 1 / 3 → z ∈ C := by
    intro z hz A
    have h0 := apply_nonneg N z
    rw [psi, Finset.sum_eq_zero fun p _ ↦ by
      rw [hinge_eq_zero ((h3 p z).trans (by linarith)), mul_zero]]
    nlinarith
  have habs : Absorbent ℝ C := by
    refine (N.absorbent_closedBall_zero (r := 1 / 3) (by norm_num)).mono fun z hz ↦ hsmall z ?_
    simpa [Seminorm.mem_closedBall_zero] using hz
  refine ⟨gaugeSeminorm hbal hconv habs, fun z ↦ ⟨fun hz A ↦ ?_, fun hz ↦ gauge_le_one_of_mem hz⟩⟩
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, psi N lam c A (t • z) ≤ 1 := by
    intro t ht
    refine setOfPred_gauge_lt_one_subset_self hconv habs.zero_mem habs ?_ A
    have : gaugeSeminorm hbal hconv habs (t • z) < 1 := by
      rw [seminorm_smul_nonneg _ ht.1.le]
      nlinarith [ht.1, ht.2]
    exact this
  have h2 := ((continuous_psi_smul (N := N) (lam := lam) (c := c) A z).tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Iio 1))
  rw [one_smul] at h2
  exact le_of_tendsto h2 (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using h1 t ht)

section local_lemmas
variable {N N' : Seminorm ℝ E} {lam : Q → E →ₗ[ℝ] ℝ} {c : Q → ℝ}

/-- If all penalties outside `A` vanish on the part of the ball of `N` inside `W`, then on `W`
the unit ball of `N'` is given by the finite sum over `A`. -/
lemma ball_iff_finite (hc : ∀ p, 0 ≤ c p)
    (h : ∀ z, N' z ≤ 1 ↔ ∀ A : Finset Q, psi N lam c A z ≤ 1) {A : Finset Q} {z : E}
    (hA : N z ≤ 1 → ∀ p ∉ A, |lam p z| ≤ 1) : N' z ≤ 1 ↔ psi N lam c A z ≤ 1 := by
  classical
  refine (h z).trans ⟨fun H ↦ H A, fun H B ↦ le_trans ?_ H⟩
  have h1 : N z ≤ 1 := by
    have := (sq_le_psi hc A z).trans H
    exact (sq_le_one_iff₀ (apply_nonneg N z)).1 this
  refine add_le_add_right ?_ _
  calc ∑ p ∈ B, c p * hinge (lam p z) ≤ ∑ p ∈ A ∪ B, c p * hinge (lam p z) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun p _ _ ↦ mul_nonneg (hc p) (hinge_nonneg _)
    _ = ∑ p ∈ A, c p * hinge (lam p z) := by
        refine (Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ ?_).symm
        rw [hinge_eq_zero (hA h1 p hp), mul_zero]

variable {A : Finset Q} {W : Submodule ℝ E}

lemma lt_one_of_psi_lt_one (hW : ∀ z ∈ W, (N' z ≤ 1 ↔ psi N lam c A z ≤ 1)) {z : E} (hz : z ∈ W)
    (h : psi N lam c A z < 1) : N' z < 1 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 1, psi N lam c A (t • z) < 1 :=
    (continuous_psi_smul A z).continuousAt.eventually_lt continuousAt_const (by simpa using h)
  obtain ⟨t, ht, ht1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
  have h2 := (hW _ (W.smul_mem t hz)).2 ht.le
  rw [seminorm_smul_nonneg _ ht0.le] at h2
  by_contra h3
  have : (1 : ℝ) < t := ht1
  nlinarith [not_lt.1 h3]

/-- A rotund norm has a strictly convex square. -/
lemma sq_midpoint_lt (hN : RotN N) (h0 : ∀ z, N z = 0 → z = 0) {x y : E} (hxy : x ≠ y) :
    N ((1 / 2 : ℝ) • (x + y)) ^ 2 < (N x ^ 2 + N y ^ 2) / 2 := by
  have h1 : N ((1 / 2 : ℝ) • (x + y)) ≤ (N x + N y) / 2 := by
    rw [seminorm_smul_nonneg _ (by norm_num)]
    linarith [map_add_le_add N x y]
  have hp := apply_nonneg N ((1 / 2 : ℝ) • (x + y))
  by_cases hab : N x = N y
  · have hx0 : N x ≠ 0 := fun h ↦ hxy ((h0 x h).trans (h0 y (hab ▸ h)).symm)
    have hx : 0 < N x := lt_of_le_of_ne (apply_nonneg N x) hx0.symm
    have hne : N ((1 / 2 : ℝ) • (x + y)) ≠ N x := by
      intro h
      have hi := (inv_pos.2 hx).le
      have := hN ((N x)⁻¹ • x) ((N x)⁻¹ • y)
        (by rw [seminorm_smul_nonneg _ hi, inv_mul_cancel₀ hx0])
        (by rw [seminorm_smul_nonneg _ hi, ← hab, inv_mul_cancel₀ hx0])
        (by rw [← smul_add, smul_comm, seminorm_smul_nonneg _ hi, h, inv_mul_cancel₀ hx0])
      exact hxy (smul_right_injective E (inv_ne_zero hx0) this)
    have hlt : N ((1 / 2 : ℝ) • (x + y)) < N x := lt_of_le_of_ne (by linarith) hne
    rw [← hab]
    nlinarith
  · have : 0 < (N x - N y) ^ 2 := by positivity [sub_ne_zero.2 hab]
    nlinarith

lemma rot_local (hc : ∀ p, 0 ≤ c p) (hN : RotN N) (h0 : ∀ z, N z = 0 → z = 0)
    (hW : ∀ z ∈ W, (N' z ≤ 1 ↔ psi N lam c A z ≤ 1)) {x y : E} (hx : x ∈ W) (hy : y ∈ W)
    (hx1 : N' x = 1) (hy1 : N' y = 1) (h : N' ((1 / 2 : ℝ) • (x + y)) = 1) : x = y := by
  by_contra hxy
  refine (lt_one_of_psi_lt_one hW (W.smul_mem _ (W.add_mem hx hy)) ?_).ne h
  have h1 := sq_midpoint_lt hN h0 hxy
  have h2 := (convexOn_penalties (lam := lam) hc A).2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h3 := (hW x hx).1 hx1.le
  have h4 := (hW y hy).1 hy1.le
  rw [← smul_add] at h2
  simp only [smul_eq_mul, psi] at h2 h3 h4 ⊢
  linarith

/-- One-sided upper estimate for the new norm along a line. -/
lemma upper_estimate (hc : ∀ p, 0 ≤ c p) (hN : SmN N)
    (hW : ∀ z ∈ W, (N' z ≤ 1 ↔ psi N lam c A z ≤ 1)) {z w : E} (hz : z ∈ W) (hw : w ∈ W)
    (hz1 : psi N lam c A z ≤ 1) {a l : ℝ} (ha : 0 < a)
    (hda : HasDerivAt (fun t : ℝ ↦ psi N lam c A (z + t • z)) a 0)
    (hdl : HasDerivAt (fun t : ℝ ↦ psi N lam c A (z + t • w)) l 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, N' (z + t • w) ≤ 1 + t * (l / a + ε) := by
  set β := l / a + ε with hβ
  obtain ⟨d, hd⟩ := exists_hasDerivAt_psi (lam := lam) (c := c) hN A z (w + (-β) • z)
  have hdval : d = -(ε * a) := by
    rw [deriv_add_of_convex (convexOn_psi hc A) hdl (hasDerivAt_smul_dir hda (-β)) hd, hβ]
    field_simp; ring
  have hneg : d < 0 := by rw [hdval]; nlinarith [mul_pos hε ha]
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, psi N lam c A (z + s • (w + (-β) • z)) < 1 := by
    have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (fun s hs ↦ (mem_Ioi.1 hs).ne'))
    filter_upwards [h2.eventually_lt_const hneg, self_mem_nhdsWithin] with s hs hs0
    have hs0' : (0 : ℝ) < s := hs0
    rw [slope_def_field, sub_zero, div_lt_iff₀ hs0', zero_mul, zero_smul, add_zero] at hs
    linarith
  have hφ : Tendsto (fun t : ℝ ↦ t / (1 + t * β)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ ↦ t / (1 + t * β)) 0 :=
        continuousAt_id.div (by fun_prop) (by simp)
      have h := this.tendsto
      simp only [zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · have : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * β :=
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 + t * β) 0).eventually_const_lt (by simp)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      exact div_pos ht0 ht
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 1 + t * β :=
    ((by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 + t * β) 0).eventually_const_lt
      (by simp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hφ.eventually h1, hpos] with t ht ht1
  have hmem : z + (t / (1 + t * β)) • (w + (-β) • z) ∈ W :=
    W.add_mem hz (W.smul_mem _ (W.add_mem hw (W.smul_mem _ hz)))
  have h2 := (hW _ hmem).2 ht.le
  have e : z + t • w = (1 + t * β) • (z + (t / (1 + t * β)) • (w + (-β) • z)) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ht1.ne']
    module
  rw [e, seminorm_smul_nonneg _ ht1.le]
  nlinarith

/-- Smoothness at a unit vector, from the finite description of the ball on `W`. -/
lemma smooth_local_unit (hc : ∀ p, 0 ≤ c p) (hN : SmN N)
    (hW : ∀ z ∈ W, (N' z ≤ 1 ↔ psi N lam c A z ≤ 1)) {z w : E} (hz : z ∈ W) (hw : w ∈ W)
    (hz1 : N' z = 1) : ∃ l : ℝ, HasDerivAt (fun t : ℝ ↦ N' (z + t • w)) l 0 := by
  have hle := (hW z hz).1 hz1.le
  have hge : 1 ≤ psi N lam c A z := by
    by_contra h
    exact (lt_one_of_psi_lt_one hW hz (not_le.1 h)).ne hz1
  obtain ⟨a, hda⟩ := exists_hasDerivAt_psi (lam := lam) (c := c) hN A z z
  obtain ⟨l, hdl⟩ := exists_hasDerivAt_psi (lam := lam) (c := c) hN A z w
  have hdl' : HasDerivAt (fun t : ℝ ↦ psi N lam c A (z + t • (-w))) (-l) 0 := by
    simpa using hasDerivAt_smul_dir hdl (-1)
  -- the derivative in the direction `z` is at least `1`
  have ha : 1 ≤ a := by
    have h2 := (hasDerivAt_iff_tendsto_slope.1 hda).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Iio 0) (fun s hs ↦ (mem_Iio.1 hs).ne))
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with s hs
    have h3 := (convexOn_psi (N := N) (lam := lam) hc A).2 (mem_univ z) (mem_univ 0)
      (by linarith [hs.1] : 0 ≤ 1 + s) (by linarith [hs.2] : 0 ≤ -s) (by ring)
    rw [smul_zero, add_zero, psi_zero, add_smul, one_smul, smul_zero, add_zero, smul_eq_mul] at h3
    rw [slope_def_field, sub_zero, zero_smul, add_zero, le_div_iff_of_neg hs.2]
    nlinarith [hs.2]
  have ha0 : 0 < a := by linarith
  refine ⟨l / a, ?_⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hp := upper_estimate hc hN hW hz hw hle ha0 hda hdl hε
  have hm := upper_estimate hc hN hW hz (W.neg_mem hw) hle ha0 hda hdl' hε
  have hmid : ∀ t : ℝ, 2 ≤ N' (z + t • w) + N' (z + t • (-w)) := by
    intro t
    have h1 := map_add_le_add N' (z + t • w) (z + t • (-w))
    have e : z + t • w + (z + t • (-w)) = (2 : ℝ) • z := by module
    rw [e, seminorm_smul_nonneg _ (by norm_num), hz1] at h1
    linarith
  rw [eventually_nhdsWithin_iff] at hp hm
  have hm' := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hm
  have hp' := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hp
  filter_upwards [hp, hm, hp', hm'] with t h1 h2 h3 h4
  simp only [zero_add, zero_smul, add_zero, hz1, smul_eq_mul, Real.norm_eq_abs]
  have hneg : -l / a = -(l / a) := neg_div _ _
  rw [hneg] at h2 h4
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h3 := h3 (by simpa using ht)
    have h4 := h4 (by simpa using ht)
    have h5 := hmid t
    have e : (-t) • (-w) = t • w := by module
    have e' : (-t) • w = t • (-w) := by module
    rw [e] at h4
    rw [e'] at h3
    rw [abs_of_neg ht, abs_le]
    constructor <;> nlinarith
  · simp [hz1]
  · have h1 := h1 ht
    have h2 := h2 ht
    have h5 := hmid t
    rw [abs_of_pos ht, abs_le]
    constructor <;> nlinarith

lemma smooth_local (hc : ∀ p, 0 ≤ c p) (hN : SmN N)
    (hW : ∀ z ∈ W, (N' z ≤ 1 ↔ psi N lam c A z ≤ 1)) {z w : E} (hz : z ∈ W) (hw : w ∈ W)
    (hz1 : N' z ≠ 0) : ∃ l : ℝ, HasDerivAt (fun t : ℝ ↦ N' (z + t • w)) l 0 := by
  have hpos : 0 < N' z := lt_of_le_of_ne (apply_nonneg N' z) hz1.symm
  have hi := (inv_pos.2 hpos).le
  obtain ⟨l, hl⟩ := smooth_local_unit hc hN hW (W.smul_mem (N' z)⁻¹ hz)
    (W.smul_mem (N' z)⁻¹ hw) (by rw [seminorm_smul_nonneg _ hi, inv_mul_cancel₀ hz1])
  refine ⟨N' z * l, (hl.const_mul (N' z)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)⟩
  have e : (N' z)⁻¹ • z + t • (N' z)⁻¹ • w = (N' z)⁻¹ • (z + t • w) := by module
  simp only [e, seminorm_smul_nonneg _ hi]
  field_simp

end local_lemmas

end RotundSmoothBallTilings
