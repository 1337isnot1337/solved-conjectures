import Conjectures.ErdosPurdyStrausAreas.Lines
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Local estimates of the written proofs

The corner bounds `e ≥ p+q-1` and (5) of EQUALITY.md, the enclosing square behind (6), the
chord estimate used for (7) (not (7) itself), estimate (8), the pentagon bound `A/T ≤ √5` in barycentric coordinates, and the last step for
seven boundary points. They are not assembled into the case analysis for general `n`.
-/

namespace ErdosPurdyStrausAreas

open MeasureTheory Set Real

/-- **The corner bounds.** Two sides of a corner triangle, taken as the coordinate unit
vectors, carry the points with coordinates in `X` and in `Y`, with `p` and `q` intervals.
`e` is the area of the corner triangle in units of a lower bound for the positive areas: the
two hypotheses say that the triangles with two vertices on one side and one on the other
have area at least one unit. -/
theorem corner_bounds {X Y : Finset ℝ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hXc : X.card = p + 1) (hYc : Y.card = q + 1) (hX : ∀ x ∈ X, x ∈ Icc (0 : ℝ) 1)
    (hY : ∀ y ∈ Y, y ∈ Icc (0 : ℝ) 1) (X0 : (0 : ℝ) ∈ X) (X1 : (1 : ℝ) ∈ X)
    (Y0 : (0 : ℝ) ∈ Y) (Y1 : (1 : ℝ) ∈ Y) {e : ℝ} (he : 0 < e)
    (onX : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, x < x' → 0 < y → 1 ≤ e * ((x' - x) * y))
    (onY : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ x ∈ X, y < y' → 0 < x → 1 ≤ e * ((y' - y) * x)) :
    (p : ℝ) + q - 1 ≤ e ∧
      (2 ≤ p → 2 ≤ q → (√((p : ℝ) - 1) + √((q : ℝ) - 1)) ^ 2 ≤ e) := by
  have pos : ∀ (Z : Finset ℝ), (∀ z ∈ Z, z ∈ Icc (0 : ℝ) 1) → (1 : ℝ) ∈ Z → ∀ n : ℕ,
      Z.card = n + 1 → (0 : ℝ) ∈ Z → 1 ≤ n →
      ∃ z₁ ∈ Z, 0 < z₁ ∧ z₁ ≤ 1 ∧ (Z.erase 0).card = (n - 1) + 1 ∧
        ∀ z ∈ Z.erase 0, z₁ ≤ z := by
    intro Z hZ h1 n hc h0 hn
    have hne : (Z.erase 0).Nonempty := ⟨1, Finset.mem_erase.2 ⟨one_ne_zero, h1⟩⟩
    have hm := (Z.erase 0).min'_mem hne
    obtain ⟨n0, nZ⟩ := Finset.mem_erase.1 hm
    refine ⟨_, nZ, lt_of_le_of_ne (hZ _ nZ).1 (Ne.symm n0), (hZ _ nZ).2, ?_,
      fun z hz => Finset.min'_le _ _ hz⟩
    rw [Finset.card_erase_of_mem h0]; omega
  obtain ⟨x, xm, x0, x1, xc, xmin⟩ := pos X hX X1 p hXc X0 hp
  obtain ⟨y, ym, y0, y1, yc, ymin⟩ := pos Y hY Y1 q hYc Y0 hq
  -- `m` intervals of length at least `1 / c` between `a` and `1`
  have count : ∀ (T : Finset ℝ) (m : ℕ) (a c : ℝ), T.card = m + 1 → 0 < c →
      (∀ t ∈ T, a ≤ t ∧ t ≤ 1) → (∀ t ∈ T, ∀ t' ∈ T, t < t' → 1 ≤ (t' - t) * c) →
      (m : ℝ) ≤ c * (1 - a) := by
    intro T m a c hc c0 hr hg
    obtain ⟨lo, hlo, hi, hhi, h, _⟩ := spread hc (g := c⁻¹) (fun t ht t' ht' htt => by
      rw [inv_eq_one_div, div_le_iff₀ c0]; exact hg t ht t' ht' htt)
    have := h.trans (sub_le_sub (hr hi hhi).2 (hr lo hlo).1)
    rw [mul_inv_le_iff₀ c0] at this
    linarith
  have gx : ∀ y' ∈ Y, 0 < y' → ∀ t ∈ X, ∀ t' ∈ X, t < t' → 1 ≤ (t' - t) * (e * y') := by
    intro y' hy' h0 t ht t' ht' htt
    have := onX t ht t' ht' y' hy' htt h0
    linarith [show e * ((t' - t) * y') = (t' - t) * (e * y') by ring]
  have gy : ∀ x' ∈ X, 0 < x' → ∀ t ∈ Y, ∀ t' ∈ Y, t < t' → 1 ≤ (t' - t) * (e * x') := by
    intro x' hx' h0 t ht t' ht' htt
    have := onY t ht t' ht' x' hx' htt h0
    linarith [show e * ((t' - t) * x') = (t' - t) * (e * x') by ring]
  have rX : ∀ t ∈ X.erase 0, x ≤ t ∧ t ≤ 1 := fun t ht =>
    ⟨xmin t ht, (hX t (Finset.mem_of_mem_erase ht)).2⟩
  have rY : ∀ t ∈ Y.erase 0, y ≤ t ∧ t ≤ 1 := fun t ht =>
    ⟨ymin t ht, (hY t (Finset.mem_of_mem_erase ht)).2⟩
  have bx := count (X.erase 0) (p - 1) x (e * y) xc (mul_pos he y0) rX
    (fun t ht t' ht' => gx y ym y0 t (Finset.mem_of_mem_erase ht) t'
      (Finset.mem_of_mem_erase ht'))
  have by' := count (Y.erase 0) (q - 1) y (e * x) yc (mul_pos he x0) rY
    (fun t ht t' ht' => gy x xm x0 t (Finset.mem_of_mem_erase ht) t'
      (Finset.mem_of_mem_erase ht'))
  rw [Nat.cast_sub hp, Nat.cast_one] at bx
  rw [Nat.cast_sub hq, Nat.cast_one] at by'
  constructor
  · have all := count X p 0 (e * y) hXc (mul_pos he y0) (fun t ht => hX t ht) (gx y ym y0)
    have rest := count (Y.erase 0) (q - 1) y e yc he rY (fun t ht t' ht' htt => by
      have := gy 1 X1 one_pos t (Finset.mem_of_mem_erase ht) t'
        (Finset.mem_of_mem_erase ht') htt
      rwa [mul_one] at this)
    rw [Nat.cast_sub hq, Nat.cast_one] at rest
    nlinarith
  · intro _ _
    have a0 : 0 ≤ (1 - x) * y := mul_nonneg (by linarith) y0.le
    have b0 : 0 ≤ x * (1 - y) := mul_nonneg x0.le (by linarith)
    have h1 : √((p : ℝ) - 1) ≤ √e * √((1 - x) * y) := by
      rw [← sqrt_mul he.le]; exact sqrt_le_sqrt (by linarith)
    have h2 : √((q : ℝ) - 1) ≤ √e * √(x * (1 - y)) := by
      rw [← sqrt_mul he.le]; exact sqrt_le_sqrt (by linarith)
    have cs : √((1 - x) * y) + √(x * (1 - y)) ≤ 1 := by
      have s1 := sq_sqrt a0
      have s2 := sq_sqrt b0
      have m : √((1 - x) * y) * √(x * (1 - y)) = √((1 - x) * x) * √(y * (1 - y)) := by
        rw [← sqrt_mul a0, ← sqrt_mul (mul_nonneg (by linarith) x0.le)]
        congr 1; ring
      have s3 := sq_sqrt (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) x0.le)
      have s4 := sq_sqrt (mul_nonneg y0.le (by linarith : (0 : ℝ) ≤ 1 - y))
      have am : 2 * (√((1 - x) * y) * √(x * (1 - y))) ≤ (1 - x) * (1 - y) + x * y := by
        have u0 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
        have v0 : 0 ≤ x * y := mul_nonneg x0.le y0.le
        have prod : (√((1 - x) * y) * √(x * (1 - y))) ^ 2
            = ((1 - x) * (1 - y)) * (x * y) := by
          rw [mul_pow, s1, s2]; ring
        nlinarith [sq_nonneg ((1 - x) * (1 - y) - x * y),
          mul_nonneg (sqrt_nonneg ((1 - x) * y)) (sqrt_nonneg (x * (1 - y)))]
      have : (√((1 - x) * y) + √(x * (1 - y))) ^ 2 ≤ 1 := by nlinarith
      exact (sq_le_one_iff₀ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).1 this
    have : √((p : ℝ) - 1) + √((q : ℝ) - 1) ≤ √e := by
      calc _ ≤ √e * (√((1 - x) * y) + √(x * (1 - y))) := by rw [mul_add]; exact add_le_add h1 h2
        _ ≤ √e * 1 := mul_le_mul_of_nonneg_left cs (sqrt_nonneg _)
        _ = √e := mul_one _
    have := pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) this 2
    rwa [sq_sqrt he.le] at this

/-- The parallelogram bound behind (6): points with nonnegative coordinates whose triangles
with the two unit sides have determinant at most `M` lie in the square of side `M`. -/
theorem volume_hull_le_of_corner {S : Set Pt} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ |det2 (0, 0) (1, 0) p| ≤ M ∧ |det2 (0, 0) p (0, 1)| ≤ M) :
    volume (convexHull ℝ S) ≤ ENNReal.ofReal (M ^ 2) := by
  have sub : convexHull ℝ S ⊆ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M := by
    refine convexHull_min (fun p hp => ?_) ((convex_Icc _ _).prod (convex_Icc _ _))
    obtain ⟨a, b, c, d⟩ := h p hp
    have e1 : det2 (0, 0) (1, 0) p = p.2 := by simp [det2]
    have e2 : det2 (0, 0) p (0, 1) = p.1 := by simp [det2]
    rw [e1] at c; rw [e2] at d
    exact ⟨⟨a, (le_abs_self _).trans d⟩, ⟨b, (le_abs_self _).trans c⟩⟩
  refine (measure_mono sub).trans (le_of_eq ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul hM, sq]

/-- The chord estimate used for (7). -/
theorem cube_root_chord {M z : ℝ} (hM : 1 < M) (hz : 0 ≤ z) (hzM : z ≤ M - 1) :
    1 + z / (1 + M ^ (1 / 3 : ℝ) + (M ^ (1 / 3 : ℝ)) ^ 2) ≤ (1 + z) ^ (1 / 3 : ℝ) := by
  set x := M ^ (1 / 3 : ℝ) with hx
  have x0 : 0 ≤ x := rpow_nonneg (by linarith) _
  have x3 : x ^ 3 = M := by
    rw [hx, ← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have x1 : 1 < x := one_lt_rpow hM (by norm_num)
  set D := 1 + x + x ^ 2 with hD
  have D0 : 0 < D := by positivity
  set t := z / (M - 1) with ht
  have t0 : 0 ≤ t := div_nonneg hz (by linarith)
  have t1 : t ≤ 1 := (div_le_one (by linarith)).2 hzM
  have ez : z = t * (x ^ 3 - 1) := by
    rw [ht, x3, div_mul_cancel₀]; linarith
  have e : z / D = t * (x - 1) := by
    rw [div_eq_iff D0.ne', ez, hD]; ring
  have cube : (1 + z / D) ^ 3 ≤ 1 + z := by
    rw [e, ez]
    have h1 : 0 ≤ t * (1 - t) * (x - 1) ^ 2 * (3 + (1 + t) * (x - 1)) := by
      have : 0 ≤ 1 - t := by linarith
      have : 0 ≤ x - 1 := by linarith
      positivity
    nlinarith
  have w0 : 0 ≤ 1 + z / D := by positivity
  have := rpow_le_rpow (pow_nonneg w0 3) cube (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rwa [← rpow_natCast, ← rpow_mul w0, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
    rpow_one] at this

private lemma rpow_third_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ c ^ 3) :
    a ^ (1 / 3 : ℝ) ≤ c := by
  have := rpow_le_rpow ha h (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rwa [← rpow_natCast c, ← rpow_mul hc, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
    rpow_one] at this

private lemma le_rpow_third {a c : ℝ} (hc : 0 ≤ c) (h : c ^ 3 ≤ a) :
    c ≤ a ^ (1 / 3 : ℝ) := by
  have := rpow_le_rpow (pow_nonneg hc 3) h (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rwa [← rpow_natCast c, ← rpow_mul hc, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
    rpow_one] at this

/-- **Estimate (8)**: for counts between `1` and `5`, the corner bounds give
`e^(1/3) ≥ p^(1/3) + q^(1/3) - 1`. -/
theorem cube_root_corner {p q : ℕ} (hp : 1 ≤ p) (hp5 : p ≤ 5) (hq : 1 ≤ q) (hq5 : q ≤ 5)
    {e : ℝ} (h1 : (p : ℝ) + q - 1 ≤ e)
    (h2 : 2 ≤ p → 2 ≤ q → (√((p : ℝ) - 1) + √((q : ℝ) - 1)) ^ 2 ≤ e) :
    (p : ℝ) ^ (1 / 3 : ℝ) + (q : ℝ) ^ (1 / 3 : ℝ) - 1 ≤ e ^ (1 / 3 : ℝ) := by
  rcases hp.eq_or_lt with rfl | hp2
  · rw [Nat.cast_one, one_rpow, add_sub_cancel_left]
    refine rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
    rw [Nat.cast_one] at h1; linarith
  rcases hq.eq_or_lt with rfl | hq2
  · rw [Nat.cast_one, one_rpow, add_sub_cancel_right]
    refine rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
    rw [Nat.cast_one] at h1; linarith
  have h := h2 hp2 hq2
  have ha : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hb : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [add_sq, sq_sqrt ha, sq_sqrt hb, mul_assoc, ← sqrt_mul ha] at h
  have low : ∀ s : ℝ, s ^ 2 ≤ ((p : ℝ) - 1) * ((q : ℝ) - 1) →
      (p : ℝ) - 1 + 2 * s + ((q : ℝ) - 1) ≤ e := fun s hs => by
    have := le_sqrt_of_sq_le hs
    linarith
  have fin : ∀ u v s : ℝ, (p : ℝ) ≤ u ^ 3 → (q : ℝ) ≤ v ^ 3 → 1 ≤ u → 1 ≤ v →
      s ^ 2 ≤ ((p : ℝ) - 1) * ((q : ℝ) - 1) →
      (u + v - 1) ^ 3 ≤ (p : ℝ) - 1 + 2 * s + ((q : ℝ) - 1) →
      (p : ℝ) ^ (1 / 3 : ℝ) + (q : ℝ) ^ (1 / 3 : ℝ) - 1 ≤ e ^ (1 / 3 : ℝ) := by
    intro u v s hu hv u1 v1 hs hc
    have a := rpow_third_le (Nat.cast_nonneg p) (by linarith) hu
    have b := rpow_third_le (Nat.cast_nonneg q) (by linarith) hv
    have c := le_rpow_third (a := e) (c := u + v - 1) (by linarith) (hc.trans (low s hs))
    linarith
  have p2 : 2 ≤ p := hp2
  have q2 : 2 ≤ q := hq2
  interval_cases p <;> interval_cases q
  · exact fin 1.26 1.26 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.26 1.443 1.41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.26 1.588 1.73 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.26 1.71 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.443 1.26 1.41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.443 1.443 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.443 1.588 2.44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.443 1.71 2.82 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.588 1.26 1.73 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.588 1.443 2.44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.588 1.588 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.588 1.71 3.46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.71 1.26 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.71 1.443 2.82 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.71 1.588 3.46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact fin 1.71 1.71 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- **The pentagon bound** `A/T ≤ √5`. `UVW` is the standard triangle, of determinant `1`,
and `P`, `Q` have barycentric coordinates `(u, -e, 1+e-u)` and `(-f, v, 1+f-v)`. If no
triangle on the five points is larger than `UVW`, the area `1 + e + f` is at most `√5`. -/
theorem pentagon_area_le {e f u v : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f)
    (max : ∀ a ∈ ({(0, 0), (1, 0), (0, 1), (-e, 1 + e - u), (v, 1 + f - v)} : Set Pt),
      ∀ b ∈ ({(0, 0), (1, 0), (0, 1), (-e, 1 + e - u), (v, 1 + f - v)} : Set Pt),
      ∀ c ∈ ({(0, 0), (1, 0), (0, 1), (-e, 1 + e - u), (v, 1 + f - v)} : Set Pt),
        |det2 a b c| ≤ 1) :
    1 + e + f ≤ √5 := by
  have m := fun a b c ha hb hc => abs_le.1 (max a ha b hb c hc)
  have U : ((0, 0) : Pt) ∈ ({(0, 0), (1, 0), (0, 1), (-e, 1 + e - u), (v, 1 + f - v)} :
    Set Pt) := by simp
  have V : ((1, 0) : Pt) ∈ ({(0, 0), (1, 0), (0, 1), (-e, 1 + e - u), (v, 1 + f - v)} :
    Set Pt) := by simp
  have W : ((0, 1) : Pt) ∈ ({(0, 0), (1, 0), (0, 1), (-e, 1 + e - u), (v, 1 + f - v)} :
    Set Pt) := by simp
  have P : ((-e, 1 + e - u) : Pt) ∈ ({(0, 0), (1, 0), (0, 1), (-e, 1 + e - u), (v, 1 + f - v)} :
    Set Pt) := by simp
  have Q : ((v, 1 + f - v) : Pt) ∈ ({(0, 0), (1, 0), (0, 1), (-e, 1 + e - u), (v, 1 + f - v)} :
    Set Pt) := by simp
  have u1 := (m _ _ _ V W P).2
  have eu := (m _ _ _ U V P).2
  have v1 := (m _ _ _ W U Q).2
  have fv := (m _ _ _ U V Q).2
  have UPQ := (m _ _ _ U P Q).1
  have VPQ := (m _ _ _ V P Q).1
  simp only [det2] at u1 eu v1 fv UPQ VPQ
  have heu : e ≤ u := by linarith
  have hfv : f ≤ v := by linarith
  have hu : u ≤ 1 := by linarith
  have hv : v ≤ 1 := by linarith
  have A : e * (1 + f) + v * (1 - u) ≤ 1 := by nlinarith
  have B : f * (1 + e) + u * (1 - v) ≤ 1 := by nlinarith
  have key : ∀ e f : ℝ, 0 ≤ f → f ≤ e → e * (1 + f) ≤ 1 → 1 + e + f ≤ √5 := by
    intro e f f0 fe h
    apply le_sqrt_of_sq_le
    have f2 : f ^ 2 + f ≤ 1 := by nlinarith
    have s : (1 + e + f) * (1 + f) ≤ 1 + (1 + f) + f * (1 + f) := by nlinarith
    have t : (1 + e + f) ^ 2 * (1 + f) ^ 2 ≤ 5 * (1 + f) ^ 2 := by
      have s0 : 0 ≤ (1 + e + f) * (1 + f) := mul_nonneg (by linarith) (by linarith)
      have := pow_le_pow_left₀ s0 s 2
      rw [mul_pow] at this
      refine this.trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 f2) (show 0 ≤ f ^ 2 + 3 * f + 1 by positivity)]
    exact le_of_mul_le_mul_right t (by positivity)
  rcases le_total f e with h | h
  · exact key e f hf h (by nlinarith [mul_nonneg (hf.trans hfv) (sub_nonneg.2 hu)])
  · have := key f e he h (by nlinarith [mul_nonneg (he.trans heu) (sub_nonneg.2 hv)])
    linarith

/-- **The last step for seven boundary points.** With `A B` and `C D` the two sides carrying
three points, determinants in units of the largest one, and `E` the seventh point, the
stated values cannot all lie in `[2/3, 1]`. -/
theorem seven_boundary_false (A B C D E : Pt)
    (hp : det2 A B C ∈ Icc (2 / 3 : ℝ) 1) (hq : det2 C D A ∈ Icc (2 / 3 : ℝ) 1)
    (hGB : det2 C D B ∈ Icc (2 / 3 : ℝ) 1) (hFD : det2 A B D ∈ Icc (2 / 3 : ℝ) 1)
    (hFE : det2 A B E ∈ Icc (2 / 3 : ℝ) 1) (hGE : det2 C D E ∈ Icc (2 / 3 : ℝ) 1)
    (hACE : |det2 A C E| ≤ 1) : False := by
  have identity : det2 A B C * det2 C D E + det2 C D A * det2 A B E
      - det2 A B C * det2 C D A = (det2 C D A - det2 C D B) * det2 A C E := by
    simp only [det2]; ring
  have bil : det2 A B D - det2 A B C = det2 C D A - det2 C D B := by
    simp only [det2]; ring
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨q1, q2⟩ := hq
  obtain ⟨b1, b2⟩ := hGB
  obtain ⟨d1, d2⟩ := hFD
  set p := det2 A B C
  set q := det2 C D A
  have rhs : (q - det2 C D B) * det2 A C E ≤ |q - det2 C D B| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hACE
  have third : |q - det2 C D B| ≤ 1 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have m1 := mul_le_mul_of_nonneg_left hGE.1 (show (0 : ℝ) ≤ p by linarith)
  have m2 := mul_le_mul_of_nonneg_left hFE.1 (show (0 : ℝ) ≤ q by linarith)
  have prod : (p - 2 / 3) * (q - 2 / 3) ≤ 1 / 9 := by nlinarith
  have eqp : (p - 2 / 3) * (q - 2 / 3) = 1 / 9 := by nlinarith
  have hp1 : p = 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (show q - 2 / 3 ≤ 1 / 3 by linarith)
      (show 0 ≤ p - 2 / 3 by linarith)]
  have hq1 : q = 1 := by rw [hp1] at eqp; linarith
  have labs : (1 : ℝ) / 3 ≤ |q - det2 C D B| := by
    rw [hp1, hq1] at identity
    rw [hp1] at m1
    rw [hq1] at m2 rhs ⊢
    linarith
  have : det2 C D B = 2 / 3 := by
    rw [hq1, abs_of_nonneg (by linarith)] at labs
    linarith
  linarith

end ErdosPurdyStrausAreas
