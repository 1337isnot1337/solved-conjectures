import Conjectures.KrooRateSmoothBodies.Chebyshev
import Conjectures.KrooRateSmoothBodies.Boundary
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Pointwise estimates for the kernel

For a boundary point `x` and a point `z ≠ 0` put `a = ν (z / p z) x`, where `p` is the gauge of `K`.
The kernel is `a ^ e * (a ^ (2 m) * D (‖x / a - z‖ / R)) ^ j`, written without division. In contrast
to the written proof the second variable `z` runs through the shell `1/2 ≤ p z ≤ 3/2` and not only
through the boundary. The integral of the kernel over the shell is then compared with an integral
over the whole space that does not depend on `x`, and no parametrisation of the boundary is needed.
-/

open Set Metric

namespace KrooRateSmoothBodies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The data attached to a body: normal functionals and constants comparing gauge and norm. -/
structure IsBody (K : Set E) (ν : E → E →L[ℝ] ℝ) (L ρ B : ℝ) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  symm : -K = K
  zero_mem : (0 : E) ∈ interior K
  normal : IsNormal K ν L
  L_nonneg : 0 ≤ L
  ρ_pos : 0 < ρ
  B_pos : 0 < B
  norm_le : ∀ x, ‖x‖ ≤ ρ * gauge K x
  gauge_le : ∀ x, gauge K x ≤ B * ‖x‖

lemma exists_isBody {K : Set E} (hc : Convex ℝ K) (hcomp : IsCompact K) (hsymm : -K = K)
    (h0 : (0 : E) ∈ interior K) (hK : HasC11Boundary K) : ∃ ν L ρ B, IsBody K ν L ρ B := by
  obtain ⟨ν, L, hL, hν⟩ := exists_isNormal hc hcomp hsymm h0 hK
  obtain ⟨ρ, hρ, hρK⟩ := hcomp.isBounded.subset_closedBall_lt 0 0
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h0)
  refine ⟨ν, L, ρ, δ⁻¹, hc, hcomp, hsymm, h0, hν, hL, hρ, by positivity, fun x ↦ ?_, fun x ↦ ?_⟩
  · have := gauge_mono habs hρK x
    rw [gauge_closedBall hρ.le, div_le_iff₀ hρ] at this
    linarith
  · have := gauge_mono (absorbent_ball_zero hδ) hδK x
    rw [gauge_ball hδ.le] at this
    rwa [inv_mul_eq_div]

namespace IsBody

variable {K : Set E} {ν : E → E →L[ℝ] ℝ} {L ρ B : ℝ} (h : IsBody K ν L ρ B)
include h

lemma nhds : K ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.1 h.zero_mem

lemma absorbent : Absorbent ℝ K := absorbent_nhds_zero h.nhds

lemma mem_frontier {x : E} : x ∈ frontier K ↔ gauge K x = 1 :=
  (gauge_eq_one_iff_mem_frontier h.convex h.nhds).symm

lemma gauge_neg' (x : E) : gauge K (-x) = gauge K x :=
  gauge_neg (fun y hy ↦ by rw [← h.symm]; simpa using hy) x

lemma gauge_add (x y : E) : gauge K (x + y) ≤ gauge K x + gauge K y :=
  gauge_add_le h.convex h.absorbent x y

lemma abs_gauge_sub (x y : E) : |gauge K x - gauge K y| ≤ B * ‖x - y‖ := by
  have h1 := h.gauge_add (x - y) y
  have h2 := h.gauge_add (y - x) x
  rw [sub_add_cancel] at h1 h2
  have h3 := h.gauge_le (x - y)
  rw [← neg_sub x y, h.gauge_neg'] at h2
  rw [abs_le]; constructor <;> linarith

lemma gauge_smul_abs (t : ℝ) (x : E) : gauge K (t • x) = |t| * gauge K x := by
  rcases le_total 0 t with ht | ht
  · rw [gauge_smul_of_nonneg ht, abs_of_nonneg ht, smul_eq_mul]
  · rw [← h.gauge_neg', ← neg_smul, gauge_smul_of_nonneg (neg_nonneg.2 ht), abs_of_nonpos ht,
      smul_eq_mul]

lemma proj_mem {z : E} (hz : 0 < gauge K z) : (gauge K z)⁻¹ • z ∈ frontier K := by
  rw [h.mem_frontier, h.gauge_smul_abs, abs_of_pos (inv_pos.2 hz), inv_mul_cancel₀ hz.ne']

lemma abs_normal_le {y : E} (hy : y ∈ frontier K) (x : E) : |ν y x| ≤ gauge K x := by
  have key : ∀ x, ν y x ≤ gauge K x := by
    intro x
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    obtain ⟨r, hr0, hrb, v, hv, rfl⟩ := exists_lt_of_gauge_lt h.absorbent hb
    simp only [map_smul, smul_eq_mul]
    nlinarith [h.normal.le y hy v hv]
  rw [abs_le]
  refine ⟨?_, key x⟩
  have := key (-x)
  rw [map_neg, h.gauge_neg'] at this
  linarith

lemma normal_self {z : E} (hz : 0 < gauge K z) : ν ((gauge K z)⁻¹ • z) z = gauge K z := by
  have := h.normal.one _ (h.proj_mem hz)
  rw [map_smul, smul_eq_mul] at this
  rwa [inv_mul_eq_one₀ hz.ne', eq_comm] at this

end IsBody

/-- The number `a = ν (z / p z) x`. -/
noncomputable def coef (K : Set E) (ν : E → E →L[ℝ] ℝ) (x z : E) : ℝ :=
  ν ((gauge K z)⁻¹ • z) x

/-- The kernel. It is a homogeneous polynomial of degree `e + 2 m j` in `x`. -/
noncomputable def kernel (K : Set E) (ν : E → E →L[ℝ] ℝ) (R : ℝ) (e j m : ℕ) (x z : E) : ℝ :=
  coef K ν x z ^ e *
    (cheb (‖x - coef K ν x z • z‖ ^ 2 / R ^ 2) (coef K ν x z ^ 2) m / (2 * m + 1)) ^ j

section kernel

variable {K : Set E} {ν : E → E →L[ℝ] ℝ} {R : ℝ} {e j m : ℕ} {x z : E}

lemma kernel_neg (he : Even e) : kernel K ν R e j m (-x) z = kernel K ν R e j m x z := by
  have h1 : coef K ν (-x) z = -coef K ν x z := by simp [coef]
  rw [kernel, kernel, h1, he.neg_pow, neg_sq, neg_smul, neg_sub_neg, norm_sub_rev]

lemma kernel_eq (ha : coef K ν x z ≠ 0) : kernel K ν R e j m x z =
    coef K ν x z ^ (e + 2 * m * j) * ker m (‖(coef K ν x z)⁻¹ • x - z‖ / R) ^ j := by
  set a := coef K ν x z with ha'
  have h1 : ‖x - a • z‖ ^ 2 / R ^ 2 = a ^ 2 * (‖a⁻¹ • x - z‖ / R) ^ 2 := by
    have : x - a • z = a • (a⁻¹ • x - z) := by rw [smul_sub, smul_inv_smul₀ ha]
    rw [this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h2 := cheb_mul (a ^ 2) ((‖a⁻¹ • x - z‖ / R) ^ 2) 1 m
  rw [mul_one] at h2
  rw [kernel, ← ha', h1, h2, ker]
  ring

lemma kernel_eq_zero (ha : coef K ν x z = 0) (he : e ≠ 0) : kernel K ν R e j m x z = 0 := by
  rw [kernel, ha, zero_pow he, zero_mul]

variable {L ρ B : ℝ} (h : IsBody K ν L ρ B)
include h

lemma abs_coef_le (hx : gauge K x = 1) (hz : 0 < gauge K z) : |coef K ν x z| ≤ 1 :=
  hx ▸ h.abs_normal_le (h.proj_mem hz) x

/-- If `x / a` is close to `z`, then `x` is close to `z` or to `-z`. -/
lemma min_dist_le (hx : gauge K x = 1) (hz : 0 < gauge K z) (ha : coef K ν x z ≠ 0) :
    min ‖x - z‖ ‖x + z‖ ≤ (1 + 2 * B * ρ) * ‖(coef K ν x z)⁻¹ • x - z‖ := by
  set a := coef K ν x z with ha'
  set u := a⁻¹ • x - z with hu
  have hB := h.B_pos
  have hρ := h.ρ_pos
  have h1 : |1 - gauge K z| ≤ B * ‖u‖ := by
    have e1 : ν ((gauge K z)⁻¹ • z) u = 1 - gauge K z := by
      rw [hu, map_sub, map_smul, h.normal_self hz, smul_eq_mul]
      change a⁻¹ * a - _ = _
      rw [inv_mul_cancel₀ ha]
    rw [← e1]
    exact (h.abs_normal_le (h.proj_mem hz) u).trans (h.gauge_le u)
  have h2 : |a|⁻¹ = gauge K (z + u) := by
    rw [hu, add_sub_cancel, h.gauge_smul_abs, hx, mul_one, abs_inv]
  have h3 : |a|⁻¹ ≤ 1 + 2 * B * ‖u‖ := by
    rw [h2]
    have := h.gauge_add z u
    have := h.gauge_le u
    have := (abs_le.1 h1).1
    linarith
  have hxρ : ‖x‖ ≤ ρ := by simpa [hx] using h.norm_le x
  have h4 : 1 ≤ |a|⁻¹ := (one_le_inv₀ (abs_pos.2 ha)).2 (abs_coef_le h hx hz)
  have h5 : ‖|a|⁻¹ • x - x‖ ≤ 2 * B * ρ * ‖u‖ := by
    have : |a|⁻¹ • x - x = (|a|⁻¹ - 1) • x := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    calc _ ≤ (2 * B * ‖u‖) * ρ := by gcongr; linarith
      _ = _ := by ring
  rcases lt_or_gt_of_ne ha with han | hap
  · refine (min_le_right _ _).trans ?_
    have e2 : x + z = -u - (|a|⁻¹ • x - x) := by
      rw [abs_of_neg han, hu, inv_neg, neg_smul]; abel
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]; linarith
  · refine (min_le_left _ _).trans ?_
    have e2 : x - z = u - (|a|⁻¹ • x - x) := by
      rw [abs_of_pos hap, hu]; abel
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    linarith

/-- The bound for the kernel in the whole shell. -/
lemma kernel_bound (hx : gauge K x = 1) (hz : 0 < gauge K z) (hz' : gauge K z ≤ 3 / 2)
    (hje : j ≤ e) (hj : j ≠ 0) :
    |kernel K ν (4 * ρ) e j m x z| ≤
      ((1 + 4 * ρ * (1 + 2 * B * ρ)) / (1 + (2 * m + 1) * min ‖x - z‖ ‖x + z‖)) ^ j := by
  have hB := h.B_pos
  have hρ := h.ρ_pos
  have hμ : 0 ≤ min ‖x - z‖ ‖x + z‖ := le_min (norm_nonneg _) (norm_nonneg _)
  have hM : (1 : ℝ) ≤ 2 * m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  by_cases ha : coef K ν x z = 0
  · rw [kernel_eq_zero ha (by lia), abs_zero]; positivity
  have hmin := min_dist_le h hx hz ha
  have ha1 := abs_coef_le h hx hz
  rw [kernel_eq ha]
  set a := coef K ν x z with ha'
  set u := a⁻¹ • x - z with hu
  set s := ‖u‖ / (4 * ρ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hus : ‖u‖ = 4 * ρ * s := by rw [hs]; field_simp
  have hapos : 0 < |a| := abs_pos.2 ha
  have key : (2 * m + 1) * s * (|a| ^ (2 * m + 1) * |ker m s|) ≤ 1 ∧
      |a| ^ (2 * m + 1) * |ker m s| ≤ 1 := by
    rcases le_total s 1 with h1 | h1
    · have e1 := mul_abs_ker_le hs0 h1 m
      have e2 := abs_ker_le_one hs0 h1 m
      have e3 : |a| ^ (2 * m + 1) ≤ 1 := pow_le_one₀ hapos.le ha1
      constructor
      · calc _ = |a| ^ (2 * m + 1) * ((2 * m + 1) * s * |ker m s|) := by ring
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      · calc _ ≤ (1 : ℝ) * 1 := by gcongr
          _ = 1 := one_mul 1
    · have e1 : 1 = |a| * gauge K (z + u) := by
        rw [hu, add_sub_cancel, h.gauge_smul_abs, hx, mul_one, abs_inv,
          mul_inv_cancel₀ hapos.ne']
      have e2 : 4 * s ≤ gauge K u := by
        have := h.norm_le u
        rw [hus] at this
        exact le_of_mul_le_mul_left (by linarith) hρ
      have e3 : gauge K u ≤ gauge K (z + u) + gauge K z := by
        have := h.gauge_add (z + u) (-z)
        rwa [h.gauge_neg', add_neg_cancel_comm] at this
      have e4 : 2 * s * |a| ≤ 1 := by
        rw [e1, mul_comm]; gcongr; linarith
      have e5 := pow_mul_ker_le h1 hapos.le e4 m
      refine ⟨e5, le_trans ?_ e5⟩
      have : 1 ≤ (2 * m + 1) * s := one_le_mul_of_one_le_of_one_le hM h1
      exact le_mul_of_one_le_left (by positivity) this
  set D := |a| ^ (2 * m + 1) * |ker m s| with hD
  have hD0 : 0 ≤ D := by positivity
  calc |a ^ (e + 2 * m * j) * ker m s ^ j| = |a| ^ (e + 2 * m * j) * |ker m s| ^ j := by
        rw [abs_mul, abs_pow, abs_pow]
    _ ≤ |a| ^ ((2 * m + 1) * j) * |ker m s| ^ j := by
        gcongr ?_ * _
        exact pow_le_pow_of_le_one hapos.le ha1 (by linarith)
    _ = D ^ j := by rw [hD, mul_pow, pow_mul]
    _ ≤ _ := by
        gcongr
        rw [le_div_iff₀ (by positivity)]
        have e6 : (2 * m + 1) * min ‖x - z‖ ‖x + z‖ ≤
            4 * ρ * (1 + 2 * B * ρ) * ((2 * m + 1) * s) := by
          calc _ ≤ (2 * m + 1) * ((1 + 2 * B * ρ) * ‖u‖) := by gcongr
            _ = _ := by rw [hus]; ring
        calc D * (1 + (2 * m + 1) * min ‖x - z‖ ‖x + z‖)
            ≤ D * (1 + 4 * ρ * (1 + 2 * B * ρ) * ((2 * m + 1) * s)) := by gcongr
          _ = D + 4 * ρ * (1 + 2 * B * ρ) * ((2 * m + 1) * s * D) := by ring
          _ ≤ 1 + 4 * ρ * (1 + 2 * B * ρ) * 1 := by gcongr; exacts [key.2, key.1]
          _ = _ := by ring

end kernel

end KrooRateSmoothBodies
