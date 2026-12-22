import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic

/-!
# A strictly convex norm on five-space without polychromatic countable colorings

Frankl, Gehér, Sagdeev and Tóth asked, after Theorem 2.1 of *Monochromatic Infinite Sets in
Minkowski Planes*, whether for every strictly convex norm in finite dimension and every infinite
set there is a coloring with countably many colors in which every isometric copy of the set has
all colors.  This module proves that the answer is negative in dimension five.

The proof follows `results/frankl-geher-sagdeev-toth-strict-convexity/PROOF.md` with explicit
choices in place of compactness.

* The parameters are `t i = 100⁻¹ ^ (i + 1)`, and the arc attached to `t i` is
  `arc (t i) α` for `0 ≤ α ≤ t i ^ 3`.  The common distances are
  `r i k = |t i - t k| * (1 + (t i + t k) ^ 2 / 2)`.
* The supporting functionals `primFun` and `secFun` at the normalized differences are rational
  functions of the parameters.  `prim_identity` (primary vectors with a common first index) and
  `sec_identity` (secondary vectors) compute the support gaps exactly.  `prim_cross`, `prim_sec` and
  `sec_prim` bound the other pairs from coordinate estimates.
* `exists_strictNorm` replaces the gauge of a convex body.  The norm is a small multiple of the
  `ℓ⁴` norm plus the supremum of the absolute values of linear functionals, so it is a strictly
  convex norm by construction, and the support gaps absorb the tangent error of the `ℓ⁴` norm.

The main results are `strict_convex_counterexample` and `strictConvexSpace_counterexample`.
-/

namespace FranklGeherSagdeevTothStrictConvexity

open Finset
open scoped ENNReal

/-- Real five-space in coordinates. -/
abbrev Point := Fin 5 → ℝ

/-- A strictly convex norm: a nonnegative, definite, absolutely homogeneous and subadditive real
function for which the midpoint of two distinct unit vectors has norm less than one. -/
def StrictNorm (N : Point → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
  (∀ (a : ℝ) x, N (a • x) = |a| * N x) ∧
  (∀ x y, N (x + y) ≤ N x + N y) ∧
  (∀ x y, x ≠ y → N x = 1 → N y = 1 → N ((1 / 2 : ℝ) • (x + y)) < 1)

/-! ### The quartic norm -/

instance factOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Five-space with the `ℓ⁴` norm of Mathlib. -/
abbrev L4 := PiLp 4 (fun _ : Fin 5 => ℝ)

/-- The `ℓ⁴` norm on five-space. -/
noncomputable def n (X : Point) : ℝ := ‖(WithLp.toLp 4 X : L4)‖

lemma l4_pow (x : L4) : ‖x‖ ^ 4 = ∑ c, x c ^ 4 := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h : (0 : ℝ) ≤ ∑ c, ‖x c‖ ^ (4 : ℝ≥0∞).toReal := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num
  exact Finset.sum_congr rfl fun c _ => Even.pow_abs (by decide) _

lemma n_pow (X : Point) : n X ^ 4 = ∑ c, X c ^ 4 := l4_pow _

lemma n_nonneg (X : Point) : 0 ≤ n X := norm_nonneg _

lemma n_smul (a : ℝ) (X : Point) : n (a • X) = |a| * n X := by
  unfold n; rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma n_add (X Y : Point) : n (X + Y) ≤ n X + n Y := by
  unfold n; rw [WithLp.toLp_add]; exact norm_add_le _ _

lemma abs_le_n (X : Point) (c : Fin 5) : |X c| ≤ n X := by
  have := PiLp.norm_apply_le (WithLp.toLp 4 X : L4) c
  simpa [n] using this

instance strictConvexL4 : StrictConvexSpace ℝ L4 := by
  refine StrictConvexSpace.of_norm_combo_ne_one fun x y hx hy hxy => ?_
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, fun h => ?_⟩
  have hx4 := l4_pow x
  have hy4 := l4_pow y
  have h4 := l4_pow ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
  rw [hx] at hx4; rw [hy] at hy4; rw [h] at h4
  obtain ⟨c, hc⟩ : ∃ c, x c ≠ y c := by
    by_contra hcon
    push Not at hcon
    exact hxy (by ext c; exact hcon c)
  have key : ∀ a b : ℝ, (1 / 2 * a + 1 / 2 * b) ^ 4 + (a - b) ^ 4 / 16 ≤ (a ^ 4 + b ^ 4) / 2 := by
    intro a b; nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a * b), sq_nonneg (a - b),
      sq_nonneg (a ^ 2 + b ^ 2), mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (a + b))]
  have hlt : ∑ c, ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) c ^ 4 < ∑ c, (x c ^ 4 + y c ^ 4) / 2 := by
    refine Finset.sum_lt_sum (fun d _ => ?_) ⟨c, Finset.mem_univ _, ?_⟩
    · have := key (x d) (y d)
      have h0 : 0 ≤ (x d - y d) ^ 4 / 16 := by positivity
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    · have := key (x c) (y c)
      have h0 : 0 < (x c - y c) ^ 4 / 16 := by
        have := sub_ne_zero.mpr hc
        positivity
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  rw [← h4, ← Finset.sum_div, Finset.sum_add_distrib, ← hx4, ← hy4] at hlt
  norm_num at hlt

/-- Tangent estimate for the quartic norm away from the origin. -/
lemma n_remainder {z z' : Point} (hz : 1 / 2 ≤ n z) :
    n z' - (∑ c, z c ^ 3 * z' c) / n z ^ 3
      ≤ ∑ c, (z' c - z c) ^ 2 * (4 * z' c ^ 2 + 8 * z c ^ 2) := by
  have hpos : 0 < n z ^ 3 := by positivity
  have h8 : (1 : ℝ) / 8 ≤ n z ^ 3 := by
    calc (1 : ℝ) / 8 = (1 / 2) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hz 3
  have hn' := n_nonneg z'
  have amgm : 4 * n z ^ 3 * n z' ≤ n z' ^ 4 + 3 * n z ^ 4 := by
    nlinarith [sq_nonneg (n z' ^ 2 - n z ^ 2),
      mul_nonneg (sq_nonneg (n z' - n z)) (sq_nonneg (n z)),
      mul_nonneg (sq_nonneg (n z' - n z)) (sq_nonneg (n z + n z'))]
  set S := ∑ c, (z' c - z c) ^ 2 * (4 * z' c ^ 2 + 8 * z c ^ 2)
  have hS : 0 ≤ S := Finset.sum_nonneg fun c _ => by positivity
  have hpt : n z' ^ 4 + 3 * n z ^ 4 - 4 * ∑ c, z c ^ 3 * z' c ≤ S / 2 := by
    rw [n_pow, n_pow, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun c _ => ?_
    nlinarith [mul_nonneg (sq_nonneg (z' c - z c)) (sq_nonneg (z' c - z c))]
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right h8 hS]

lemma dual_bound {z : Point} (hz : 1 / 2 ≤ n z) (X : Point) :
    |(∑ c, z c ^ 3 * X c) / n z ^ 3| ≤ ∑ c, |X c| := by
  have hpos : 0 < n z ^ 3 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le_n z c) 3) (abs_nonneg _)

lemma n_le_sum (X : Point) : n X ≤ ∑ c, |X c| := by
  by_contra! h
  have h0 : ∀ c, |X c| ≤ n X := abs_le_n X
  have hS : 0 ≤ ∑ c, |X c| := by positivity
  have h1 : n X ^ 4 ≤ n X ^ 3 * ∑ c, |X c| := by
    rw [n_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    calc X c ^ 4 = |X c| ^ 4 := (Even.pow_abs (by decide) _).symm
      _ = |X c| ^ 3 * |X c| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h0 c) 3) (abs_nonneg _)
  have hp : 0 < n X ^ 3 := by have : 0 < n X := by linarith
                              positivity
  nlinarith [mul_lt_mul_of_pos_left h hp]

/-! ### One strictly convex norm with prescribed values -/

/-- Suppose every prescribed vector `z i` has a linear functional `G i` attaining the value `ψ i`,
and that the functionals satisfy a uniform gap against all prescribed vectors.  Then one strictly
convex norm takes all prescribed values. -/
theorem exists_strictNorm {ι : Type} [Nonempty ι] (z G : ι → Point) (ψ : ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hG : ∀ i c, |G i c| ≤ 2) (hz : ∀ i c, |z i c| ≤ 2)
    (hn : ∀ i, 1 / 2 ≤ n (z i)) (hself : ∀ i, ∑ c, G i c * z i c = ψ i)
    (hup : ∀ i j, ∑ c, G i c * z j c +
      ε * ∑ c, (z j c - z i c) ^ 2 * (4 * z j c ^ 2 + 8 * z i c ^ 2) ≤ ψ j)
    (hlow : ∀ i j, -(∑ c, G i c * z j c) + 20 * ε ≤ ψ j) :
    ∃ N : Point → ℝ, StrictNorm N ∧ ∀ i, N (z i) = ψ i := by
  classical
  let P : ι → Point → ℝ := fun i X => (∑ c, z i c ^ 3 * X c) / n (z i) ^ 3
  let L : ι → Point → ℝ := fun i X => ∑ c, G i c * X c - ε * P i X
  have Ladd : ∀ i X Y, L i (X + Y) = L i X + L i Y := by
    intro i X Y
    simp only [L, P, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]; ring
  have Lsmul : ∀ i (a : ℝ) X, L i (a • X) = a * L i X := by
    intro i a X
    have h1 : ∑ c, G i c * (a • X) c = a * ∑ c, G i c * X c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by simp; ring
    have h2 : ∑ c, z i c ^ 3 * (a • X) c = a * ∑ c, z i c ^ 3 * X c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by simp; ring
    simp only [L, P, h1, h2]; ring
  have Lbd : ∀ X, BddAbove (Set.range fun i => |L i X|) := by
    intro X
    refine ⟨(2 + ε) * ∑ c, |X c|, ?_⟩
    rintro _ ⟨i, rfl⟩
    have h1 : |∑ c, G i c * X c| ≤ 2 * ∑ c, |X c| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hG i c) (abs_nonneg _)
    have h2 := dual_bound (hn i) X
    calc |L i X| ≤ |∑ c, G i c * X c| + |ε * P i X| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_of_pos hε]; nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]
  let N : Point → ℝ := fun X => ε * n X + ⨆ i, |L i X|
  have supnn : ∀ X, 0 ≤ ⨆ i, |L i X| := fun X => Real.iSup_nonneg fun i => abs_nonneg _
  have supadd : ∀ X Y, (⨆ i, |L i (X + Y)|) ≤ (⨆ i, |L i X|) + ⨆ i, |L i Y| := by
    intro X Y
    refine ciSup_le fun i => ?_
    rw [Ladd]
    exact (abs_add_le _ _).trans (add_le_add (le_ciSup (Lbd X) i) (le_ciSup (Lbd Y) i))
  have Nsmul : ∀ (a : ℝ) X, N (a • X) = |a| * N X := by
    intro a X
    have : (⨆ i, |L i (a • X)|) = |a| * ⨆ i, |L i X| := by
      rw [Real.mul_iSup_of_nonneg (abs_nonneg a)]
      exact iSup_congr fun i => by rw [Lsmul, abs_mul]
    simp only [N, this, n_smul]; ring
  have nzero : ∀ X, n X = 0 → X = 0 := by
    intro X h
    ext c
    have := abs_le_n X c
    rw [h] at this
    simpa using abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have Nzero : ∀ X, N X = 0 → X = 0 := by
    intro X h
    refine nzero X ?_
    have h1 := n_nonneg X
    have h2 := supnn X
    have h3 : ε * n X + (⨆ i, |L i X|) = 0 := h
    have h4 : 0 ≤ ε * n X := by positivity
    have h5 : ε * n X = 0 := by linarith
    exact (mul_eq_zero.mp h5).resolve_left hε.ne'
  refine ⟨N, ⟨?_, ?_, Nsmul, ?_, ?_⟩, ?_⟩
  · intro X
    have := n_nonneg X; have := supnn X
    positivity
  · refine fun X => ⟨Nzero X, ?_⟩
    rintro rfl
    simpa using Nsmul 0 0
  · intro X Y
    have h1 := mul_le_mul_of_nonneg_left (n_add X Y) hε.le
    have h2 := supadd X Y
    simp only [N]; linarith
  · intro X Y hXY hX hY
    rw [Nsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := supadd X Y
    have hlt : n (X + Y) < n X + n Y := by
      refine lt_of_le_of_ne (n_add X Y) fun heq => hXY ?_
      have hray : SameRay ℝ (WithLp.toLp 4 X : L4) (WithLp.toLp 4 Y) := by
        rw [sameRay_iff_norm_add, ← WithLp.toLp_add]; exact heq
      have hX0 : X ≠ 0 := by
        rintro rfl
        have : N 0 = 0 := by simpa using Nsmul 0 0
        linarith
      have hX0' : (WithLp.toLp 4 X : L4) ≠ 0 := by
        intro h; exact hX0 (by simpa using h)
      obtain ⟨r, hr, hr'⟩ := hray.exists_nonneg_left hX0'
      have hYr : Y = r • X := by
        rw [← WithLp.toLp_smul] at hr'
        exact (WithLp.toLp_injective 4 hr').symm
      have : N Y = |r| * N X := by rw [hYr, Nsmul]
      rw [hX, hY, abs_of_nonneg hr, mul_one] at this
      rw [hYr, ← this, one_smul]
    have h1 := mul_lt_mul_of_pos_left hlt hε
    simp only [N] at hX hY ⊢; linarith
  · intro j
    have hnj := n_nonneg (z j)
    have h10 : n (z j) ≤ 10 := by
      refine (n_le_sum _).trans ((Finset.sum_le_sum fun c _ => hz j c).trans ?_)
      norm_num
    have hSj : ∑ c, |z j c| ≤ 10 := (Finset.sum_le_sum fun c _ => hz j c).trans (by norm_num)
    have hle : ∀ i, |L i (z j)| ≤ ψ j - ε * n (z j) := by
      intro i
      have h1 := mul_le_mul_of_nonneg_left (n_remainder (z' := z j) (hn i)) hε.le
      have h2 := (abs_le.mp ((dual_bound (hn i) (z j)).trans hSj)).2
      have h3 := hup i j
      have h4 := hlow i j
      have h5 := mul_le_mul_of_nonneg_left h2 hε.le
      have h6 := mul_le_mul_of_nonneg_left h10 hε.le
      rw [abs_le]
      constructor
      · simp only [L, P]; linarith
      · simp only [L, P]; linarith
    have heq : L j (z j) = ψ j - ε * n (z j) := by
      have hp : n (z j) ≠ 0 := by have := hn j; intro h; rw [h] at this; norm_num at this
      have : P j (z j) = n (z j) := by
        simp only [P]
        rw [div_eq_iff (pow_ne_zero 3 hp)]
        have := n_pow (z j)
        calc _ = ∑ c, z j c ^ 4 := Finset.sum_congr rfl fun c _ => by ring
          _ = n (z j) ^ 4 := this.symm
          _ = _ := by ring
      simp only [L, this, hself]
    have hsup : (⨆ i, |L i (z j)|) = ψ j - ε * n (z j) := by
      refine le_antisymm (ciSup_le hle) ?_
      rw [← heq]
      exact (le_abs_self _).trans (le_ciSup (Lbd (z j)) j)
    simp only [N, hsup]; ring

/-! ### Explicit vectors and functionals -/

/-- The point with parameter `α` on the arc attached to `t`. -/
noncomputable def arc (t α : ℝ) : Point :=
  ![t - 2 * t * α ^ 2, t ^ 2, α ^ 2, α * (1 - t ^ 2 / 2), α * t]

/-- The normalized primary difference `(arc T α - arc k β) / (T - k)`. -/
noncomputable def primVec (T k α β : ℝ) : Point :=
  ![1 - 2 * (T * (α * (α / (T - k))) - k * (β * (β / (T - k)))), T + k,
    α * (α / (T - k)) - β * (β / (T - k)),
    α / (T - k) * (1 - T ^ 2 / 2) - β / (T - k) * (1 - k ^ 2 / 2),
    α / (T - k) * T - β / (T - k) * k]

lemma arc_sub {T k : ℝ} (h : T - k ≠ 0) (α β : ℝ) :
    arc T α - arc k β = (T - k) • primVec T k α β := by
  ext c
  fin_cases c <;> simp [arc, primVec] <;> field_simp <;> ring

/-- The leading coefficient of the primary functional. -/
noncomputable def primCoeff (T k α β : ℝ) : ℝ :=
  (1 - (T + k) ^ 2 / 2) / (1 - 2 * k * (α * (α / (T - k))) + β ^ 2)

/-- The supporting functional at `primVec T k α β`. -/
noncomputable def primFun (T k α β : ℝ) : Point :=
  ![primCoeff T k α β, (T + k) - primCoeff T k α β * (α * (α / (T - k))),
    primCoeff T k α β * (T + k),
    -(2 * primCoeff T k α β * (α * k + β * T) / (1 + T * k / 2)),
    2 * primCoeff T k α β * (β * (1 - T ^ 2 / 2) + α * (1 - k ^ 2 / 2)) / (1 + T * k / 2)]

/-- The secondary vectors. -/
noncomputable def secVec (t h : ℝ) : Point := ![-(2 * t * h), 0, h, 1 - t ^ 2 / 2, t]

/-- The supporting functional at `secVec t h`. -/
noncomputable def secFun (t h : ℝ) : Point :=
  ![0, 0, h, (1 - h ^ 2 / 2) / (1 + t ^ 2 / 2), (1 - h ^ 2 / 2) / (1 + t ^ 2 / 2) * t]

/-- Admissible primary parameters. -/
structure PrimOK (T k α β : ℝ) : Prop where
  T_le : T ≤ 1 / 100
  k_pos : 0 < k
  k_le : k ≤ T / 100
  α_nonneg : 0 ≤ α
  α_le : α ≤ T ^ 3
  β_nonneg : 0 ≤ β
  β_le : β ≤ k ^ 3

section Bounds
variable {T k α β : ℝ}

lemma PrimOK.T_pos (H : PrimOK T k α β) : 0 < T := by linarith [H.k_pos, H.k_le]

lemma PrimOK.s_ge (H : PrimOK T k α β) : 99 / 100 * T ≤ T - k := by linarith [H.k_le]

lemma cube_le {x : ℝ} (h1 : x ≤ 1 / 100) : x ^ 3 ≤ x ^ 2 / 100 := by
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]

lemma PrimOK.a_bd (H : PrimOK T k α β) :
    0 ≤ α / (T - k) ∧ α / (T - k) ≤ 11 / 10 * T ^ 2 := by
  have hT := H.T_pos
  have hs := H.s_ge
  have hs0 : 0 < T - k := by linarith
  refine ⟨div_nonneg H.α_nonneg hs0.le, ?_⟩
  rw [div_le_iff₀ hs0]
  nlinarith [H.α_le, mul_le_mul_of_nonneg_left hs (sq_nonneg T), pow_pos hT 3]

lemma PrimOK.β_le' (H : PrimOK T k α β) : β ≤ T ^ 3 / 1000000 := by
  have hT := H.T_pos
  calc β ≤ k ^ 3 := H.β_le
    _ ≤ (T / 100) ^ 3 := pow_le_pow_left₀ H.k_pos.le H.k_le 3
    _ = _ := by ring

lemma PrimOK.b_bd (H : PrimOK T k α β) :
    0 ≤ β / (T - k) ∧ β / (T - k) ≤ T ^ 2 / 100000 := by
  have hT := H.T_pos
  have hs := H.s_ge
  have hs0 : 0 < T - k := by linarith
  refine ⟨div_nonneg H.β_nonneg hs0.le, ?_⟩
  rw [div_le_iff₀ hs0]
  nlinarith [H.β_le', mul_le_mul_of_nonneg_left hs (sq_nonneg T), pow_pos hT 3]

/-- `α * (α / s)` is tiny. -/
lemma PrimOK.aα_bd (H : PrimOK T k α β) :
    0 ≤ α * (α / (T - k)) ∧ α * (α / (T - k)) ≤ T ^ 4 / 50 := by
  have hT := H.T_pos
  obtain ⟨h0, h1⟩ := H.a_bd
  refine ⟨mul_nonneg H.α_nonneg h0, ?_⟩
  calc _ ≤ T ^ 3 * (11 / 10 * T ^ 2) := mul_le_mul H.α_le h1 h0 (by positivity)
    _ = 11 / 10 * T ^ 4 * T := by ring
    _ ≤ 11 / 10 * T ^ 4 * (1 / 100) := mul_le_mul_of_nonneg_left H.T_le (by positivity)
    _ ≤ _ := by nlinarith [pow_pos hT 4]

lemma PrimOK.bβ_bd (H : PrimOK T k α β) :
    0 ≤ β * (β / (T - k)) ∧ β * (β / (T - k)) ≤ T ^ 4 / 50 := by
  have hT := H.T_pos
  obtain ⟨h0, h1⟩ := H.b_bd
  refine ⟨mul_nonneg H.β_nonneg h0, ?_⟩
  calc _ ≤ T ^ 3 / 1000000 * (T ^ 2 / 100000) := mul_le_mul H.β_le' h1 h0 (by positivity)
    _ = T ^ 4 / 100000000000 * T := by ring
    _ ≤ T ^ 4 / 100000000000 * (1 / 100) := mul_le_mul_of_nonneg_left H.T_le (by positivity)
    _ ≤ _ := by nlinarith [pow_pos hT 4]

lemma PrimOK.T4 (H : PrimOK T k α β) : T ^ 4 ≤ T ^ 2 / 10000 := by
  have hT := H.T_pos
  calc T ^ 4 = T ^ 2 * T ^ 2 := by ring
    _ ≤ T ^ 2 * (1 / 100) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le H.T_le 2) (by positivity)
    _ = _ := by ring

lemma PrimOK.T2 (H : PrimOK T k α β) : T ^ 2 ≤ 1 / 10000 := by
  calc T ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ H.T_pos.le H.T_le 2
    _ = _ := by norm_num

/-- Size of the primary vectors. -/
lemma PrimOK.vec_bd (H : PrimOK T k α β) :
    |primVec T k α β 0 - 1| ≤ T ^ 2 / 1000 ∧ primVec T k α β 1 = T + k ∧
    |primVec T k α β 2| ≤ T ^ 2 / 1000 ∧ |primVec T k α β 3| ≤ 2 * T ^ 2 ∧
    |primVec T k α β 4| ≤ 2 * T ^ 2 := by
  have hT := H.T_pos
  obtain ⟨a0, a1⟩ := H.a_bd
  obtain ⟨b0, b1⟩ := H.b_bd
  obtain ⟨c0, c1⟩ := H.aα_bd
  obtain ⟨d0, d1⟩ := H.bβ_bd
  have h4 := H.T4
  have hk := H.k_pos
  have hkT : k ≤ 1 / 100 := by linarith [H.k_le, H.T_le]
  have hT1 := H.T_le
  have hT2 := H.T2
  have hk2 : k ^ 2 ≤ 1 := by nlinarith
  simp only [primVec, Matrix.cons_val]
  set a := α / (T - k)
  set b := β / (T - k)
  set c := α * a
  set d := β * b
  have e1 : T * c ≤ c := by nlinarith
  have e2 : k * d ≤ d := by nlinarith
  have e3 : 0 ≤ T * c := by positivity
  have e4 : 0 ≤ k * d := by positivity
  have e5 : 0 ≤ a * (1 - T ^ 2 / 2) := mul_nonneg a0 (by linarith)
  have e6 : a * (1 - T ^ 2 / 2) ≤ a := by nlinarith [mul_nonneg a0 (sq_nonneg T)]
  have e7 : 0 ≤ b * (1 - k ^ 2 / 2) := mul_nonneg b0 (by linarith)
  have e8 : b * (1 - k ^ 2 / 2) ≤ b := by nlinarith [mul_nonneg b0 (sq_nonneg k)]
  have e9 : 0 ≤ a * T := by positivity
  have e10 : a * T ≤ a := by nlinarith
  have e11 : 0 ≤ b * k := by positivity
  have e12 : b * k ≤ b := by nlinarith
  have hT2' : 0 < T ^ 2 := by positivity
  refine ⟨?_, trivial, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

lemma PrimOK.den_bd (H : PrimOK T k α β) :
    |2 * k * (α * (α / (T - k)))| ≤ T ^ 2 / 100000 ∧ β ^ 2 ≤ T ^ 2 / 100000 := by
  have hT := H.T_pos
  obtain ⟨c0, c1⟩ := H.aα_bd
  have h4 := H.T4
  have hk := H.k_pos
  have hkT : k ≤ 1 / 10000 := by linarith [H.k_le, H.T_le]
  have hT2' : 0 < T ^ 2 := by positivity
  constructor
  · rw [abs_of_nonneg (by positivity)]; nlinarith
  · have hb := H.β_le'
    have h3 := cube_le H.T_le
    have hT2 := H.T2
    have : β ≤ T ^ 2 / 100000000 := by linarith
    have : β ^ 2 ≤ (T ^ 2 / 100000000) ^ 2 := pow_le_pow_left₀ H.β_nonneg this 2
    nlinarith

lemma PrimOK.coeff_eq (H : PrimOK T k α β) :
    primCoeff T k α β * (1 - 2 * k * (α * (α / (T - k))) + β ^ 2) = 1 - (T + k) ^ 2 / 2 := by
  have h1 := (abs_le.mp H.den_bd.1).2
  have h2 := H.T2
  refine div_mul_cancel₀ _ ?_
  nlinarith [sq_nonneg β]

lemma PrimOK.coeff_bd (H : PrimOK T k α β) :
    |primCoeff T k α β - (1 - (T + k) ^ 2 / 2)| ≤ T ^ 2 / 1000 ∧
    9 / 10 ≤ primCoeff T k α β ∧ primCoeff T k α β ≤ 11 / 10 := by
  have hE := H.coeff_eq
  obtain ⟨h1, h1'⟩ := abs_le.mp H.den_bd.1
  have h2 := H.den_bd.2
  have hT2 := H.T2
  have hT := H.T_pos
  have hk := H.k_pos
  have hT2' : 0 < T ^ 2 := by positivity
  have hh : (T + k) ^ 2 ≤ 2 * T ^ 2 := by nlinarith [H.k_le]
  set γ := primCoeff T k α β
  set x := 2 * k * (α * (α / (T - k)))
  have hb := sq_nonneg β
  have hh0 := sq_nonneg (T + k)
  have hlow : 9 / 10 ≤ γ := by
    by_contra! h
    nlinarith
  have hup : γ ≤ 11 / 10 := by
    by_contra! h
    nlinarith
  refine ⟨?_, hlow, hup⟩
  have : γ - (1 - (T + k) ^ 2 / 2) = γ * (x - β ^ 2) := by linear_combination hE
  rw [this, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ γ)]
  have : |x - β ^ 2| ≤ T ^ 2 / 50000 := by rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (x - β ^ 2)]

/-- Size of the primary functionals. -/
lemma PrimOK.fun_bd (H : PrimOK T k α β) :
    |primFun T k α β 0 - (1 - (T + k) ^ 2 / 2)| ≤ T ^ 2 / 1000 ∧
    |primFun T k α β 1 - (T + k)| ≤ T ^ 2 / 1000 ∧
    |primFun T k α β 2| ≤ 2 * T ∧ |primFun T k α β 3| ≤ T ^ 2 / 10 ∧
    |primFun T k α β 4| ≤ T ^ 2 / 10 := by
  obtain ⟨g1, g2, g3⟩ := H.coeff_bd
  obtain ⟨c0, c1⟩ := H.aα_bd
  have h4 := H.T4
  have hT := H.T_pos
  have hk := H.k_pos
  have hkT := H.k_le
  have hT1 := H.T_le
  have hT2 := H.T2
  have hT2' : 0 < T ^ 2 := by positivity
  have h3 := cube_le H.T_le
  have hb := H.β_le'
  have hα := H.α_le
  have hα0 := H.α_nonneg
  have hβ0 := H.β_nonneg
  simp only [primFun, Matrix.cons_val]
  set γ := primCoeff T k α β
  have hE : 1 ≤ 1 + T * k / 2 := by nlinarith [mul_pos hT hk]
  have hk2 : k ^ 2 ≤ 1 := by nlinarith
  refine ⟨g1, ?_, ?_, ?_, ?_⟩
  · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  · rw [abs_of_nonneg (by positivity)]; nlinarith
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    refine (div_le_self (by positivity) hE).trans ?_
    have : α * k + β * T ≤ T ^ 2 / 100 := by nlinarith
    have h0 : 0 ≤ α * k + β * T := by positivity
    nlinarith
  · have e1 : 0 ≤ β * (1 - T ^ 2 / 2) := mul_nonneg hβ0 (by linarith)
    have e2 : 0 ≤ α * (1 - k ^ 2 / 2) := mul_nonneg hα0 (by linarith)
    have e3 : β * (1 - T ^ 2 / 2) ≤ β := by nlinarith [mul_nonneg hβ0 (sq_nonneg T)]
    have e4 : α * (1 - k ^ 2 / 2) ≤ α := by nlinarith [mul_nonneg hα0 (sq_nonneg k)]
    have e5 : 0 ≤ β * (1 - T ^ 2 / 2) + α * (1 - k ^ 2 / 2) := by linarith
    rw [abs_of_nonneg (by positivity)]
    refine (div_le_self (by positivity) hE).trans ?_
    have : β * (1 - T ^ 2 / 2) + α * (1 - k ^ 2 / 2) ≤ T ^ 2 / 50 := by linarith
    nlinarith

end Bounds

/-! ### Support identities -/

/-- The exact support identity for two primary vectors with the same first index. -/
lemma prim_identity {T k α β m α' β' : ℝ} (H : PrimOK T k α β) (H' : PrimOK T m α' β') :
    (T - m) * (1 + (T + m) ^ 2 / 2 - ∑ c, primFun T k α β c * primVec T m α' β' c) =
      (m - k) ^ 2 * ((T - m) / 2 - primCoeff T k α β * (α * (α / (T - k)))) +
      (T - m) * (primCoeff T k α β * β ^ 2) +
      primCoeff T k α β * ((T - k) * (α' - α) ^ 2 + β' ^ 2 * (T + k - 2 * m) +
        2 * β' * (α * (m - k) * (1 + k * m / 2) - β * (T - m) * (1 + T * m / 2)) /
          (1 + T * k / 2)) := by
  have hE := H.coeff_eq
  have hT := H.T_pos
  have hs : T - k ≠ 0 := by have := H.s_ge; intro h; linarith
  have hs' : T - m ≠ 0 := by have := H'.s_ge; intro h; linarith
  have hD : 1 + T * k / 2 ≠ 0 := by have := mul_pos hT H.k_pos; positivity
  have hD' : 2 + T * k ≠ 0 := by have := mul_pos hT H.k_pos; positivity
  simp only [Fin.sum_univ_five, primFun, primVec, Matrix.cons_val]
  set γ := primCoeff T k α β
  rw [← sub_eq_zero]
  trans -(T - m) * (γ * (1 - 2 * k * (α * (α / (T - k))) + β ^ 2) - (1 - (T + k) ^ 2 / 2))
  · field_simp
    ring
  · rw [hE]; ring

lemma PrimOK.self_eq {T k α β : ℝ} (H : PrimOK T k α β) :
    ∑ c, primFun T k α β c * primVec T k α β c = 1 + (T + k) ^ 2 / 2 := by
  have h := prim_identity H H
  have hT := H.T_pos
  have hs : T - k ≠ 0 := by have := H.s_ge; intro h; linarith
  have hD : 1 + T * k / 2 ≠ 0 := by have := mul_pos hT H.k_pos; positivity
  have h0 : (T - k) * (1 + (T + k) ^ 2 / 2 -
      ∑ c, primFun T k α β c * primVec T k α β c) = 0 := by
    have e : 2 * β * (α * (k - k) * (1 + k * k / 2) - β * (T - k) * (1 + T * k / 2)) /
        (1 + T * k / 2) = -(2 * β * β * (T - k)) := by rw [div_eq_iff hD]; ring
    rw [h, e]; ring
  linarith [(mul_eq_zero.mp h0).resolve_left hs]

lemma cross_term {T k m α β β' δ : ℝ} (hk : 0 < k) (hm : 0 < m) (hk1 : k ≤ 1 / 10000)
    (hm1 : m ≤ 1 / 10000) (hT : 0 < T) (hT1 : T ≤ 1 / 100) (hα0 : 0 ≤ α)
    (hβ0 : 0 ≤ β) (hβ'0 : 0 ≤ β') (hδ : 0 ≤ δ) (hαδ : -(α * δ) ≤ α * (m - k))
    (hαT : α ≤ T / 10000) (hβ : β ≤ δ / 10000) (hβ' : β' ≤ δ / 10000) :
    -(T * δ ^ 2 / 1000) ≤
      2 * β' * (α * (m - k) * (1 + k * m / 2) - β * (T - m) * (1 + T * m / 2)) /
        (1 + T * k / 2) := by
  have hkm : 0 < k * m := mul_pos hk hm
  have hkm1 : k * m / 2 ≤ 1 := by nlinarith
  have hTm : 0 < T * m := mul_pos hT hm
  have hTm1 : T * m / 2 ≤ 1 := by nlinarith
  have hTk : 0 < T * k := mul_pos hT hk
  have hαδ0 : 0 ≤ α * δ := by positivity
  have hβT0 : 0 ≤ β * T := by positivity
  have hTδ : 0 ≤ T * δ := by positivity
  have e1 : -(2 * (α * δ)) ≤ α * (m - k) * (1 + k * m / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hαδ (by linarith : (0 : ℝ) ≤ 1 + k * m / 2)
    have h2 := mul_le_mul_of_nonneg_left hkm1 hαδ0
    linarith
  have e2 : β * (T - m) * (1 + T * m / 2) ≤ 2 * (β * T) := by
    have h1 : β * (T - m) ≤ β * T := mul_le_mul_of_nonneg_left (by linarith) hβ0
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + T * m / 2)
    have h3 := mul_le_mul_of_nonneg_left hTm1 hβT0
    linarith
  have e3 : α * δ ≤ T / 10000 * δ := mul_le_mul_of_nonneg_right hαT hδ
  have e4 : β * T ≤ δ / 10000 * T := mul_le_mul_of_nonneg_right hβ hT.le
  have e5 : -(T * δ / 2500) ≤
      α * (m - k) * (1 + k * m / 2) - β * (T - m) * (1 + T * m / 2) := by linarith
  have e6 : β' * (T * δ) ≤ δ / 10000 * (T * δ) := mul_le_mul_of_nonneg_right hβ' hTδ
  have e7 : 0 ≤ T * δ ^ 2 := by positivity
  have e8 := mul_le_mul_of_nonneg_left e5 hβ'0
  have e9 : 0 ≤ T * δ ^ 2 * (T * k) := by positivity
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Combining the terms of the support identity. -/
lemma gap_combine {T s S γ c δ A B X Y : ℝ} (hT : 0 < T) (hs : 99 / 100 * T ≤ s)
    (hS : 99 / 100 * T ≤ S) (hST : S ≤ T) (hγ0 : 9 / 10 ≤ γ) (hγ1 : γ ≤ 11 / 10)
    (hc : c ≤ T / 100) (hB : B ^ 2 ≤ δ ^ 2 / 10000) (hX : -(T * δ ^ 2 / 1000) ≤ X)
    (hY : 0 ≤ Y) :
    S * ((δ ^ 2 + A ^ 2 + B ^ 2) / 10) ≤
      δ ^ 2 * (S / 2 - c) + S * (γ * Y) + γ * (s * A ^ 2 + X) := by
  have hA := sq_nonneg A
  have hd := sq_nonneg δ
  have hTd : 0 ≤ T * δ ^ 2 := by positivity
  have hTA : 0 ≤ T * A ^ 2 := by positivity
  have f1 : δ ^ 2 * (99 / 100 * T / 2 - T / 100) ≤ δ ^ 2 * (S / 2 - c) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  have f2 : 0 ≤ S * (γ * Y) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) hY)
  have f3 : 99 / 100 * T * A ^ 2 ≤ s * A ^ 2 := mul_le_mul_of_nonneg_right hs hA
  have f4 := mul_le_mul_of_nonneg_left (add_le_add f3 hX) (by linarith : (0 : ℝ) ≤ γ)
  have f5 := mul_le_mul_of_nonneg_right hγ0 hTA
  have f6 := mul_le_mul_of_nonneg_right hγ1 hTd
  have g1 : S * ((δ ^ 2 + A ^ 2 + B ^ 2) / 10) ≤ T * ((δ ^ 2 + A ^ 2 + δ ^ 2 / 10000) / 10) :=
    mul_le_mul hST (by linarith) (by positivity) hT.le
  linarith

lemma PrimOK.coeff_mul_bd {T k α β : ℝ} (H : PrimOK T k α β) :
    primCoeff T k α β * (α * (α / (T - k))) ≤ T / 100 := by
  obtain ⟨-, g2, g3⟩ := H.coeff_bd
  obtain ⟨c0, c1⟩ := H.aα_bd
  have h4 := H.T4
  have h1 := H.T_le
  have hT := H.T_pos
  have h5 := mul_le_mul_of_nonneg_right g3 c0
  nlinarith

/-- Quantitative support gap for primary vectors with the same first index. -/
lemma prim_gap {T k α β m α' β' : ℝ} (H : PrimOK T k α β) (H' : PrimOK T m α' β')
    (hsep : m = k ∨ m ≤ k / 100 ∨ k ≤ m / 100) :
    ∑ c, primFun T k α β c * primVec T m α' β' c
      + ((m - k) ^ 2 + (α' - α) ^ 2 + (β' - β) ^ 2) / 10 ≤ 1 + (T + m) ^ 2 / 2 := by
  have hid := prim_identity H H'
  have hT := H.T_pos
  have hs := H.s_ge
  have hs' := H'.s_ge
  obtain ⟨-, hγ0, hγ1⟩ := H.coeff_bd
  obtain ⟨c0, c1⟩ := H.aα_bd
  set γ := primCoeff T k α β
  set Q := ∑ c, primFun T k α β c * primVec T m α' β' c
  have hTk := mul_pos hT H.k_pos
  have hE : 1 ≤ 1 + T * k / 2 := by linarith
  rcases eq_or_ne m k with rfl | hne
  · have h0 : (T - m) * (1 + (T + m) ^ 2 / 2 - Q) =
        (T - m) * (γ * ((α' - α) ^ 2 + (β' - β) ^ 2)) := by
      have hD : 1 + T * m / 2 ≠ 0 := by positivity
      have e : 2 * β' * (α * (m - m) * (1 + m * m / 2) - β * (T - m) * (1 + T * m / 2)) /
          (1 + T * m / 2) = -(2 * β' * β * (T - m)) := by rw [div_eq_iff hD]; ring
      rw [hid, e]; ring
    have h1 := mul_left_cancel₀ (by intro h; linarith) h0
    nlinarith [sq_nonneg (α' - α), sq_nonneg (β' - β)]
  · have hsep' : m ≤ k / 100 ∨ k ≤ m / 100 := hsep.resolve_left hne
    have hk := H.k_pos
    have hm := H'.k_pos
    obtain ⟨hm1, hk1⟩ : m ≤ 102 / 100 * |m - k| ∧ k ≤ 102 / 100 * |m - k| := by
      rcases hsep' with h | h
      · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
      · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
    have hδ : 0 ≤ |m - k| := abs_nonneg _
    have hsq : |m - k| ^ 2 = (m - k) ^ 2 := sq_abs _
    have hαβ : α * (m - k) ≤ α * |m - k| ∧ -(α * |m - k|) ≤ α * (m - k) := by
      constructor
      · exact mul_le_mul_of_nonneg_left (le_abs_self _) H.α_nonneg
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) H.α_nonneg
    set δ := |m - k|
    have hm100 : m ≤ 1 / 10000 := by linarith [H'.k_le, H.T_le]
    have hk100 : k ≤ 1 / 10000 := by linarith [H.k_le, H.T_le]
    have small : ∀ x y : ℝ, 0 < x → x ≤ 1 / 10000 → x ≤ 102 / 100 * δ → 0 ≤ y → y ≤ x ^ 3 →
        y ≤ δ / 10000 := by
      intro x y hx hx1 hx2 _ hy
      have := cube_le (x := x) (by linarith)
      nlinarith
    have hβ' := small m β' hm hm100 hm1 H'.β_nonneg H'.β_le
    have hβ := small k β hk hk100 hk1 H.β_nonneg H.β_le
    have hβ0 := H.β_nonneg
    have hβ'0 := H'.β_nonneg
    have hα0 := H.α_nonneg
    have hαT : α ≤ T / 10000 := by
      have h1 := H.α_le
      have h2 := cube_le H.T_le
      nlinarith [H.T_le]
    -- the cross term
    have hX := cross_term hk hm hk100 hm100 H.T_pos H.T_le hα0 hβ0 hβ'0 hδ
      hαβ.2 hαT hβ hβ'
    have hB : (β' - β) ^ 2 ≤ δ ^ 2 / 10000 := by
      rw [show δ ^ 2 / 10000 = (δ / 100) ^ 2 by ring]
      exact sq_le_sq' (by linarith) (by linarith)
    have hcT : γ * (α * (α / (T - k))) ≤ T / 100 := H.coeff_mul_bd
    have hsign : 0 ≤ β' ^ 2 * (T + k - 2 * m) :=
      mul_nonneg (sq_nonneg _) (by linarith [H'.k_le])
    have hS : 0 < T - m := by linarith
    refine le_of_mul_le_mul_left ?_ hS
    have hfin : (T - m) * (((m - k) ^ 2 + (α' - α) ^ 2 + (β' - β) ^ 2) / 10) ≤
        (T - m) * (1 + (T + m) ^ 2 / 2 - Q) := by
      rw [hid, ← hsq]
      revert hX
      generalize 2 * β' * (α * (m - k) * (1 + k * m / 2) - β * (T - m) * (1 + T * m / 2)) /
        (1 + T * k / 2) = E
      intro hX
      have hG := gap_combine (c := γ * (α * (α / (T - k)))) (X := β' ^ 2 * (T + k - 2 * m) + E)
        (A := α' - α) (Y := β ^ 2) hT hs hs' (by linarith) hγ0 hγ1 hcT hB (by linarith)
        (sq_nonneg _)
      rwa [← add_assoc] at hG
    linarith

lemma abs_mul_sub_mul_le (x x' y y' X Y P Q : ℝ) (h1 : |x' - x| ≤ X) (h2 : |y' - y| ≤ Y)
    (h3 : |x'| ≤ P) (h4 : |y| ≤ Q) : |x' * y' - x * y| ≤ P * Y + Q * X := by
  have e : x' * y' - x * y = x' * (y' - y) + y * (x' - x) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3))
    (mul_le_mul h4 h1 (abs_nonneg _) ((abs_nonneg _).trans h4))

lemma quot_diff {T k m x x' D : ℝ} (hT : 0 < T) (hT2 : T ^ 2 ≤ 1 / 10000)
    (hs : 99 / 100 * T ≤ T - k) (hs' : 99 / 100 * T ≤ T - m)
    (h0 : 0 ≤ x' / (T - m)) (h1 : x' / (T - m) ≤ 11 / 10 * T ^ 2) (hx : |x' - x| ≤ D)
    (hm : |m - k| ≤ D) : |x' / (T - m) - x / (T - k)| ≤ 11 / 10 * D / T := by
  have hs0 : 0 < T - k := by linarith
  have hs0' : 0 < T - m := by linarith
  have hD : 0 ≤ D := (abs_nonneg _).trans hx
  have e : x' / (T - m) - x / (T - k) =
      ((x' - x) + x' / (T - m) * (m - k)) / (T - k) := by
    have := hs0.ne'
    have := hs0'.ne'
    field_simp; ring
  rw [e, abs_div, abs_of_pos hs0, div_le_div_iff₀ hs0 hT]
  have h2 : |x' / (T - m) * (m - k)| ≤ 1 / 1000 * D := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul (by linarith) hm (abs_nonneg _) (by norm_num)
  have h3 := abs_add_le (x' - x) (x' / (T - m) * (m - k))
  have h4 : |x' - x + x' / (T - m) * (m - k)| ≤ 1001 / 1000 * D := by linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hT.le
  have h6 := mul_le_mul_of_nonneg_left hs hD
  have h7 := mul_nonneg hD hT.le
  linarith

lemma term_le {x y p X Y : ℝ} (h1 : |p| ≤ X) (h2 : |x| ≤ Y) (h3 : |y| ≤ Y) :
    p ^ 2 * (4 * x ^ 2 + 8 * y ^ 2) ≤ X ^ 2 * (12 * Y ^ 2) := by
  have h1' : p ^ 2 ≤ X ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have h2' : x ^ 2 ≤ Y ^ 2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  have h3' : y ^ 2 ≤ Y ^ 2 := sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
  exact mul_le_mul h1' (by linarith) (by positivity) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Variation of the primary vectors with a fixed first index. -/
lemma prim_variation {T k α β m α' β' : ℝ} (H : PrimOK T k α β) (H' : PrimOK T m α' β') :
    ∑ c, (primVec T m α' β' c - primVec T k α β c) ^ 2 *
        (4 * primVec T m α' β' c ^ 2 + 8 * primVec T k α β c ^ 2) ≤
      10000 * ((m - k) ^ 2 + (α' - α) ^ 2 + (β' - β) ^ 2) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := H.vec_bd
  obtain ⟨w0, w1, w2, w3, w4⟩ := H'.vec_bd
  have hT := H.T_pos
  have hs := H.s_ge
  have hs' := H'.s_ge
  have hT1 := H.T_le
  have hT2 := H.T2
  have hk := H.k_pos
  have hm := H'.k_pos
  have hkT := H.k_le
  have hmT := H'.k_le
  have hs0 : 0 < T - k := by linarith
  have hs0' : 0 < T - m := by linarith
  set D := |m - k| + |α' - α| + |β' - β| with hDdef
  have dk := abs_nonneg (m - k)
  have dα := abs_nonneg (α' - α)
  have dβ := abs_nonneg (β' - β)
  have hD : 0 ≤ D := by positivity
  have hDsq : D ^ 2 ≤ 3 * ((m - k) ^ 2 + (α' - α) ^ 2 + (β' - β) ^ 2) := by
    rw [← sq_abs (m - k), ← sq_abs (α' - α), ← sq_abs (β' - β), hDdef]
    nlinarith [sq_nonneg (|m - k| - |α' - α|), sq_nonneg (|m - k| - |β' - β|),
      sq_nonneg (|α' - α| - |β' - β|)]
  obtain ⟨a0, a1⟩ := H.a_bd
  obtain ⟨a0', a1'⟩ := H'.a_bd
  obtain ⟨b0, b1⟩ := H.b_bd
  obtain ⟨b0', b1'⟩ := H'.b_bd
  have hT2' : 0 < T ^ 2 := by positivity
  have qa := quot_diff (x := α) (x' := α') hT hT2 hs hs' a0' a1' (by linarith) (by linarith : _ ≤ D)
  have qb := quot_diff (x := β) (x' := β') hT hT2 hs hs' b0' (by linarith)
    (by linarith) (by linarith : _ ≤ D)
  set a := α / (T - k)
  set a' := α' / (T - m)
  set b := β / (T - k)
  set b' := β' / (T - m)
  set K := D / T with hK
  have hKT : K * T = D := by rw [hK]; field_simp
  have hK0 : 0 ≤ K := by positivity
  have hDK : D ≤ K / 100 := by
    rw [← hKT]
    have := mul_le_mul_of_nonneg_left hT1 hK0
    linarith
  rw [mul_div_assoc, ← hK] at qa qb
  have hα1 : α' ≤ T ^ 2 / 100 := H'.α_le.trans (cube_le hT1)
  have hα0 := H'.α_nonneg
  have hβ1 : β' ≤ T ^ 2 / 100 := by
    have h1 := H'.β_le'
    have h2 := cube_le hT1
    linarith
  have hβ0 := H'.β_nonneg
  have hTK : T ^ 2 * K = T * D := by rw [← hKT]; ring
  have hTD : T * D ≤ 1 / 100 * D := mul_le_mul_of_nonneg_right hT1 hD
  have hT2D : T ^ 2 * D ≤ 1 / 10000 * D := mul_le_mul_of_nonneg_right hT2 hD
  have hTD0 : 0 ≤ T * D := by positivity
  have pa : |α' * a' - α * a| ≤ D / 10 := by
    have := abs_mul_sub_mul_le α α' a a' D (11 / 10 * K) (T ^ 2 / 100) (11 / 10 * T ^ 2)
      (by linarith) qa
      (by rwa [abs_of_nonneg hα0]) (by rwa [abs_of_nonneg a0])
    linarith
  have pb : |β' * b' - β * b| ≤ D / 10 := by
    have := abs_mul_sub_mul_le β β' b b' D (11 / 10 * K) (T ^ 2 / 100) (11 / 10 * T ^ 2)
      (by linarith) qb
      (by rwa [abs_of_nonneg hβ0]) (by rw [abs_of_nonneg b0]; linarith)
    linarith
  obtain ⟨d0, d1⟩ := H'.bβ_bd
  have pkb : |m * (β' * b') - k * (β * b)| ≤ D / 10 := by
    have h4 := H'.T4
    obtain ⟨d2, d3⟩ := H.bβ_bd
    have := abs_mul_sub_mul_le k m (β * b) (β' * b') D (D / 10) (1 / 100) (1 / 100) (by linarith) pb
      (by rw [abs_of_pos hm]; linarith) (by rw [abs_of_nonneg d2]; linarith)
    linarith
  have pu : |(1 - m ^ 2 / 2) - (1 - k ^ 2 / 2)| ≤ D := by
    have e : (1 - m ^ 2 / 2) - (1 - k ^ 2 / 2) = -((m + k) / 2) * (m - k) := by ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    have := mul_le_mul_of_nonneg_right (by linarith : (m + k) / 2 ≤ 1) dk
    linarith
  have hu : ∀ t : ℝ, 0 < t → t ≤ 1 / 100 → |1 - t ^ 2 / 2| ≤ 1 := by
    intro t h0 h1
    rw [abs_le]; constructor <;> nlinarith
  have puT : |(1 - T ^ 2 / 2) - (1 - T ^ 2 / 2)| ≤ 0 := by simp
  have pTT : |T - T| ≤ (0 : ℝ) := by simp
  have r3a := abs_mul_sub_mul_le a a' _ _ _ _ (11 / 10 * T ^ 2) 1 qa puT
    (by rwa [abs_of_nonneg a0']) (hu T hT hT1)
  have r3b := abs_mul_sub_mul_le b b' _ _ _ _ (11 / 10 * T ^ 2) 1 qb pu
    (by rw [abs_of_nonneg b0']; linarith) (hu k hk (by linarith))
  have r4a := abs_mul_sub_mul_le a a' _ _ _ _ (11 / 10 * T ^ 2) 1 qa pTT
    (by rwa [abs_of_nonneg a0'])
    (by rw [abs_of_pos hT]; linarith)
  have r4b := abs_mul_sub_mul_le b b' k m _ D (11 / 10 * T ^ 2) 1 qb (by linarith)
    (by rw [abs_of_nonneg b0']; linarith) (by rw [abs_of_pos hk]; linarith)
  -- coordinate differences
  have x0 : |primVec T m α' β' 0 - primVec T k α β 0| ≤ D := by
    simp only [primVec, Matrix.cons_val]
    have e : |T * (α' * a' - α * a)| ≤ D / 10 := by
      rw [abs_mul, abs_of_pos hT]
      have := mul_le_mul hT1 pa (abs_nonneg _) (by norm_num)
      linarith
    rw [abs_le] at e pkb ⊢
    constructor <;> linarith [e.1, e.2, pkb.1, pkb.2]
  have x1 : |primVec T m α' β' 1 - primVec T k α β 1| ≤ D := by
    rw [v1, w1, add_sub_add_left_eq_sub]; linarith
  have x2 : |primVec T m α' β' 2 - primVec T k α β 2| ≤ D := by
    simp only [primVec, Matrix.cons_val]
    rw [abs_le] at pa pb ⊢
    constructor <;> linarith [pa.1, pa.2, pb.1, pb.2]
  have x3 : |primVec T m α' β' 3 - primVec T k α β 3| ≤ 3 * K := by
    simp only [primVec, Matrix.cons_val]
    rw [abs_le] at r3a r3b ⊢
    constructor <;> linarith [r3a.1, r3a.2, r3b.1, r3b.2]
  have x4 : |primVec T m α' β' 4 - primVec T k α β 4| ≤ 3 * K := by
    simp only [primVec, Matrix.cons_val]
    rw [abs_le] at r4a r4b ⊢
    constructor <;> linarith [r4a.1, r4a.2, r4b.1, r4b.2]
  have big : ∀ x : ℝ, |x - 1| ≤ T ^ 2 / 1000 → |x| ≤ 2 := by
    intro x hx; rw [abs_le] at hx ⊢; constructor <;> linarith [hx.1, hx.2]
  have t0 := term_le (X := D) (Y := 2) x0 (big _ w0) (big _ v0)
  have t1 := term_le (x := primVec T m α' β' 1) (y := primVec T k α β 1) (X := D) (Y := 2)
    x1 (by rw [w1, abs_of_pos (by linarith)]; linarith)
    (by rw [v1, abs_of_pos (by linarith)]; linarith)
  have t2 := term_le (x := primVec T m α' β' 2) (y := primVec T k α β 2) (X := D) (Y := 2)
    x2 (by linarith) (by linarith)
  have t3 := term_le (X := 3 * K) (Y := 2 * T ^ 2) x3 w3 v3
  have t4 := term_le (X := 3 * K) (Y := 2 * T ^ 2) x4 w4 v4
  have hfin : (3 * K) ^ 2 * (12 * (2 * T ^ 2) ^ 2) ≤ D ^ 2 := by
    have : (3 * K) ^ 2 * (12 * (2 * T ^ 2) ^ 2) = 432 * T ^ 2 * D ^ 2 := by rw [← hKT]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hT2 (sq_nonneg D)
    linarith [sq_nonneg D]
  rw [Fin.sum_univ_five]
  linarith [sq_nonneg (m - k), sq_nonneg (α' - α), sq_nonneg (β' - β)]

/-! ### Support gaps between different families -/

lemma rem_le {x y : Point} {X Y : ℝ} (h1 : ∀ c, |x c - y c| ≤ X) (h2 : ∀ c, |x c| ≤ Y)
    (h3 : ∀ c, |y c| ≤ Y) :
    ∑ c, (x c - y c) ^ 2 * (4 * x c ^ 2 + 8 * y c ^ 2) ≤ 60 * X ^ 2 * Y ^ 2 := by
  refine (Finset.sum_le_sum fun c _ => term_le (h1 c) (h2 c) (h3 c)).trans (le_of_eq ?_)
  simp; ring

lemma abs_mul_le' {x y X Y : ℝ} (h1 : |x| ≤ X) (h2 : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

lemma PrimOK.vec_le_two {T k α β : ℝ} (H : PrimOK T k α β) (c : Fin 5) :
    |primVec T k α β c| ≤ 2 := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := H.vec_bd
  have h1 := H.T_le
  have h2 := H.T2
  have hk := H.k_pos
  have hkT := H.k_le
  rw [abs_le] at v0
  fin_cases c
  · simp only [Fin.zero_eta]; rw [abs_le]; constructor <;> linarith [v0.1, v0.2]
  · simp only [Fin.mk_one, v1]; rw [abs_of_pos (by linarith)]; linarith
  · exact v2.trans (by linarith)
  · exact v3.trans (by linarith)
  · exact v4.trans (by linarith)

lemma prim_diff {T k α β T' m α' β' M : ℝ} (H : PrimOK T k α β) (H' : PrimOK T' m α' β')
    (h1 : T ≤ M) (h2 : T' ≤ M) (hM : M ≤ 1 / 100) (c : Fin 5) :
    |primVec T' m α' β' c - primVec T k α β c| ≤ 2 * M := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := H.vec_bd
  obtain ⟨w0, w1, w2, w3, w4⟩ := H'.vec_bd
  have hT := H.T_pos
  have hT' := H'.T_pos
  have hk := H.k_pos
  have hm := H'.k_pos
  have hkT := H.k_le
  have hmT := H'.k_le
  have hT2 : T ^ 2 ≤ 1 / 100 * M := by
    rw [sq]; exact mul_le_mul (h1.trans hM) h1 hT.le (by norm_num)
  have hT2' : T' ^ 2 ≤ 1 / 100 * M := by
    rw [sq]; exact mul_le_mul (h2.trans hM) h2 hT'.le (by norm_num)
  have tri : ∀ x y e X Y : ℝ, |x - e| ≤ X → |y - e| ≤ Y → X + Y ≤ 2 * M → |x - y| ≤ 2 * M := by
    intro x y e X Y hx hy h
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  fin_cases c
  · exact tri _ _ 1 _ _ w0 v0 (by linarith)
  · simp only [Fin.mk_one, v1, w1]; rw [abs_le]; constructor <;> linarith
  · exact tri _ _ 0 _ _ (by simpa using w2) (by simpa using v2) (by linarith)
  · exact tri _ _ 0 _ _ (by simpa using w3) (by simpa using v3) (by linarith)
  · exact tri _ _ 0 _ _ (by simpa using w4) (by simpa using v4) (by linarith)

/-- Two primary vectors with different first indices. -/
lemma prim_cross {T k α β T' m α' β' M : ℝ} (H : PrimOK T k α β) (H' : PrimOK T' m α' β')
    (h1 : T ≤ M) (h2 : T' ≤ M) (hM : M ≤ 1 / 100)
    (hsep : 98 / 100 * M ≤ |(T' + m) - (T + k)|) :
    ∑ c, primFun T k α β c * primVec T' m α' β' c + 1 / 1000000 *
      ∑ c, (primVec T' m α' β' c - primVec T k α β c) ^ 2 *
        (4 * primVec T' m α' β' c ^ 2 + 8 * primVec T k α β c ^ 2) ≤ 1 + (T' + m) ^ 2 / 2 := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := H.vec_bd
  obtain ⟨w0, w1, w2, w3, w4⟩ := H'.vec_bd
  obtain ⟨g0, g1, g2, g3, g4⟩ := H.fun_bd
  have hT := H.T_pos
  have hT' := H'.T_pos
  have hk := H.k_pos
  have hm := H'.k_pos
  have hkT := H.k_le
  have hmT := H'.k_le
  have hT2 : T ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hT.le h1 2
  have hT2' : T' ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hT'.le h2 2
  have hM0 : 0 < M := by linarith
  have hM2 : M ^ 2 ≤ 1 / 100 * M := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hM hM0.le
  have hR := rem_le (x := primVec T' m α' β') (y := primVec T k α β) (X := 2 * M) (Y := 2)
    (prim_diff H H' h1 h2 hM) H'.vec_le_two H.vec_le_two
  have hsq : (98 / 100 * M) ^ 2 ≤ ((T' + m) - (T + k)) ^ 2 := by
    rw [← sq_abs ((T' + m) - (T + k))]
    exact pow_le_pow_left₀ (by linarith) hsep 2
  have hh : |T' + m| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hhk : (T + k) ^ 2 ≤ 1 := by nlinarith
  have w0' : |primVec T' m α' β' 0| ≤ 2 := H'.vec_le_two 0
  have p0 := (abs_le.mp (abs_mul_le' g0 w0')).2
  have p0' := (abs_le.mp (abs_mul_le' (x := 1 - (T + k) ^ 2 / 2) (X := 1)
    (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (T + k)]) w0)).2
  have p1 := (abs_le.mp (abs_mul_le' g1 hh)).2
  have p2 := (abs_le.mp (abs_mul_le' (g2.trans (by linarith : 2 * T ≤ 1)) w2)).2
  have p3 := (abs_le.mp (abs_mul_le' g3 (w3.trans (by linarith : 2 * T' ^ 2 ≤ 1 / 10)))).2
  have p4 := (abs_le.mp (abs_mul_le' g4 (w4.trans (by linarith : 2 * T' ^ 2 ≤ 1 / 10)))).2
  rw [Fin.sum_univ_five, w1]
  linarith [pow_pos hM0 2]

/-- The exact gap between two secondary vectors. -/
lemma sec_identity (t h t' h' : ℝ) :
    ∑ c, secFun t h c * secVec t' h' c = 1 + h' ^ 2 / 2 - (h' - h) ^ 2 / 2 -
      (1 - h ^ 2 / 2) * (t' - t) ^ 2 / (2 + t ^ 2) := by
  have h0 : 1 + t ^ 2 / 2 ≠ 0 := by positivity
  have h1 : 2 + t ^ 2 ≠ 0 := by positivity
  simp only [Fin.sum_univ_five, secFun, secVec, Matrix.cons_val]
  field_simp
  ring

/-- Admissible secondary parameters. -/
structure SecOK (t h : ℝ) : Prop where
  t_nonneg : 0 ≤ t
  t_le : t ≤ 1 / 100
  h_nonneg : 0 ≤ h
  h_le : h ≤ 1 / 50

lemma SecOK.vec_bd {t h : ℝ} (H : SecOK t h) :
    |secVec t h 0| ≤ 1 / 20 ∧ secVec t h 1 = 0 ∧ |secVec t h 2| ≤ 1 / 20 ∧
      |secVec t h 3 - 1| ≤ 1 / 20 ∧ |secVec t h 4| ≤ 1 / 20 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have h5 : 0 ≤ t * h := by positivity
  have h6 : t * h ≤ 1 / 100 := by nlinarith
  have h7 : t ^ 2 ≤ 1 / 100 := by nlinarith
  have h8 : 0 ≤ t ^ 2 := by positivity
  simp only [secVec, Matrix.cons_val]
  refine ⟨?_, trivial, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

lemma SecOK.fun_bd {t h : ℝ} (H : SecOK t h) :
    secFun t h 0 = 0 ∧ secFun t h 1 = 0 ∧ |secFun t h 2| ≤ 1 / 20 ∧
      |secFun t h 3 - 1| ≤ 1 / 20 ∧ |secFun t h 4| ≤ 1 / 20 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have h7 : t ^ 2 ≤ 1 / 100 := by nlinarith
  have h8 : 0 ≤ t ^ 2 := by positivity
  have h9 : h ^ 2 ≤ 1 / 100 := by nlinarith
  have h10 : 0 ≤ h ^ 2 := by positivity
  simp only [secFun, Matrix.cons_val]
  have q1 : (1 - h ^ 2 / 2) / (1 + t ^ 2 / 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have q2 : 19 / 20 ≤ (1 - h ^ 2 / 2) / (1 + t ^ 2 / 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

lemma SecOK.vec_le_two {t h : ℝ} (H : SecOK t h) (c : Fin 5) : |secVec t h c| ≤ 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := H.vec_bd
  rw [abs_le] at h3
  fin_cases c
  · exact h0.trans (by norm_num)
  · simp [h1]
  · exact h2.trans (by norm_num)
  · simp only [Fin.reduceFinMk]; rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
  · exact h4.trans (by norm_num)

lemma SecOK.fun_le_two {t h : ℝ} (H : SecOK t h) (c : Fin 5) : |secFun t h c| ≤ 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := H.fun_bd
  rw [abs_le] at h3
  fin_cases c
  · simp [h0]
  · simp [h1]
  · exact h2.trans (by norm_num)
  · simp only [Fin.reduceFinMk]; rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
  · exact h4.trans (by norm_num)

lemma sec_gap {t h t' h' : ℝ} (H : SecOK t h) (H' : SecOK t' h') :
    ∑ c, secFun t h c * secVec t' h' c + 1 / 1000000 *
      ∑ c, (secVec t' h' c - secVec t h c) ^ 2 *
        (4 * secVec t' h' c ^ 2 + 8 * secVec t h c ^ 2) ≤ 1 + h' ^ 2 / 2 := by
  set D := |h' - h| + |t' - t| with hD
  have hR := rem_le (x := secVec t' h') (y := secVec t h) (X := D) (Y := 2) (by
    intro c
    obtain ⟨h1, h2, h3, h4⟩ := H
    obtain ⟨h1', h2', h3', h4'⟩ := H'
    have a1 := abs_nonneg (h' - h)
    have a2 := abs_nonneg (t' - t)
    fin_cases c <;> simp only [secVec, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have e : -(2 * t' * h') - -(2 * t * h) = -(2 * t') * (h' - h) + -(2 * h) * (t' - t) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * t'),
        abs_of_nonneg (by linarith : 0 ≤ 2 * h)]
      have := mul_le_mul_of_nonneg_right (by linarith : 2 * t' ≤ 1) a1
      have := mul_le_mul_of_nonneg_right (by linarith : 2 * h ≤ 1) a2
      linarith
    · simp; positivity
    · linarith
    · have e : 1 - t' ^ 2 / 2 - (1 - t ^ 2 / 2) = -((t' + t) / 2) * (t' - t) := by ring
      rw [e, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_right (by linarith : (t' + t) / 2 ≤ 1) a2
      linarith
    · linarith) H'.vec_le_two H.vec_le_two
  have hD2 : D ^ 2 ≤ 2 * ((h' - h) ^ 2 + (t' - t) ^ 2) := by
    rw [← sq_abs (h' - h), ← sq_abs (t' - t), hD]
    nlinarith [sq_nonneg (|h' - h| - |t' - t|)]
  have hq : (t' - t) ^ 2 / 4 ≤ (1 - h ^ 2 / 2) * (t' - t) ^ 2 / (2 + t ^ 2) := by
    obtain ⟨h1, h2, h3, h4⟩ := H
    rw [le_div_iff₀ (by positivity)]
    have h5 : t ^ 2 ≤ 1 / 100 := by nlinarith
    have h6 : h ^ 2 ≤ 1 / 100 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (t' - t))
    have h8 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (t' - t))
    linarith [sq_nonneg (t' - t)]
  rw [sec_identity]
  linarith [sq_nonneg (t' - t), sq_nonneg (h' - h)]

/-- Crude size bounds for the primary data. -/
lemma PrimOK.crude {T k α β : ℝ} (H : PrimOK T k α β) :
    |primVec T k α β 0 - 1| ≤ 1 / 20 ∧ |primVec T k α β 1| ≤ 1 / 20 ∧
    |primVec T k α β 2| ≤ 1 / 20 ∧ |primVec T k α β 3| ≤ 1 / 20 ∧
    |primVec T k α β 4| ≤ 1 / 20 ∧
    |primFun T k α β 0 - 1| ≤ 1 / 20 ∧ |primFun T k α β 1| ≤ 1 / 20 ∧
    |primFun T k α β 2| ≤ 1 / 20 ∧ |primFun T k α β 3| ≤ 1 / 20 ∧
    |primFun T k α β 4| ≤ 1 / 20 := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := H.vec_bd
  obtain ⟨g0, g1, g2, g3, g4⟩ := H.fun_bd
  have h1 := H.T_le
  have h2 := H.T2
  have hk := H.k_pos
  have hkT := H.k_le
  have hh : (T + k) ^ 2 ≤ 1 / 100 := by nlinarith
  have hh0 := sq_nonneg (T + k)
  rw [abs_le] at g0 g1
  refine ⟨by linarith, ?_, by linarith, by linarith, by linarith, ?_, ?_, by linarith,
    by linarith, by linarith⟩
  · rw [v1, abs_of_pos (by linarith)]; linarith
  · rw [abs_le]; constructor <;> linarith [g0.1, g0.2]
  · rw [abs_le]; constructor <;> linarith [g1.1, g1.2]

lemma PrimOK.fun_le_two {T k α β : ℝ} (H : PrimOK T k α β) (c : Fin 5) :
    |primFun T k α β c| ≤ 2 := by
  obtain ⟨-, -, -, -, -, h0, h1, h2, h3, h4⟩ := H.crude
  rw [abs_le] at h0
  fin_cases c
  · simp only [Fin.zero_eta]; rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
  · exact h1.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h3.trans (by norm_num)
  · exact h4.trans (by norm_num)

lemma dot_mixed {x y : Point} (x3 : |x 3| ≤ 1 / 20) (y0 : |y 0| ≤ 1 / 20)
    (x0 : |x 0| ≤ 2) (x1 : |x 1| ≤ 1 / 20) (x2 : |x 2| ≤ 1 / 20) (x4 : |x 4| ≤ 1 / 20)
    (y1 : |y 1| ≤ 1 / 20) (y2 : |y 2| ≤ 1 / 20) (y3 : |y 3| ≤ 2) (y4 : |y 4| ≤ 1 / 20) :
    |∑ c, x c * y c| ≤ 1 / 2 := by
  have p0 := abs_le.mp (abs_mul_le' x0 y0)
  have p1 := abs_le.mp (abs_mul_le' x1 y1)
  have p2 := abs_le.mp (abs_mul_le' x2 y2)
  have p3 := abs_le.mp (abs_mul_le' x3 y3)
  have p4 := abs_le.mp (abs_mul_le' x4 y4)
  rw [Fin.sum_univ_five, abs_le]
  constructor <;> linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2]

lemma prim_sec {T k α β t h : ℝ} (H : PrimOK T k α β) (H' : SecOK t h) :
    |∑ c, primFun T k α β c * secVec t h c| ≤ 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, h4⟩ := H.crude
  obtain ⟨g0, g1, g2, -, g4⟩ := H'.vec_bd
  exact dot_mixed h3 g0 (H.fun_le_two 0) h1 h2 h4 (by rw [g1]; norm_num) g2 (H'.vec_le_two 3) g4

lemma sec_prim {T k α β t h : ℝ} (H : PrimOK T k α β) (H' : SecOK t h) :
    |∑ c, secFun t h c * primVec T k α β c| ≤ 1 / 2 := by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := H.crude
  obtain ⟨g0, g1, g2, -, g4⟩ := H'.fun_bd
  rw [Finset.sum_congr rfl fun c _ => mul_comm (secFun t h c) (primVec T k α β c)]
  exact dot_mixed h3 (by rw [g0]; norm_num) (H.vec_le_two 0) h1 h2 h4 (by rw [g1]; norm_num) g2
    (H'.fun_le_two 3) g4

lemma prim_prim_low {T k α β T' m α' β' : ℝ} (H : PrimOK T k α β) (H' : PrimOK T' m α' β') :
    0 ≤ ∑ c, primFun T k α β c * primVec T' m α' β' c := by
  obtain ⟨-, -, -, -, -, h0, h1, h2, h3, h4⟩ := H.crude
  obtain ⟨g0, g1, g2, g3, g4, -⟩ := H'.crude
  rw [abs_le] at h0 g0
  have p0 : (1 : ℝ) / 2 ≤ primFun T k α β 0 * primVec T' m α' β' 0 := by nlinarith [h0.1, g0.1]
  have p1 := abs_le.mp (abs_mul_le' h1 g1)
  have p2 := abs_le.mp (abs_mul_le' h2 g2)
  have p3 := abs_le.mp (abs_mul_le' h3 g3)
  have p4 := abs_le.mp (abs_mul_le' h4 g4)
  rw [Fin.sum_univ_five]
  linarith [p1.1, p2.1, p3.1, p4.1]

lemma sec_sec_low {t h t' h' : ℝ} (H : SecOK t h) (H' : SecOK t' h') :
    0 ≤ ∑ c, secFun t h c * secVec t' h' c := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := H.fun_bd
  obtain ⟨g0, g1, g2, g3, g4⟩ := H'.vec_bd
  rw [abs_le] at h3 g3
  have p3 : (1 : ℝ) / 2 ≤ secFun t h 3 * secVec t' h' 3 := by nlinarith [h3.1, g3.1]
  have p2 := abs_le.mp (abs_mul_le' h2 g2)
  have p4 := abs_le.mp (abs_mul_le' h4 g4)
  rw [Fin.sum_univ_five, h0, h1]
  linarith [p2.1, p4.1]

/-! ### The parameter sequence and the prescribed vectors -/

/-- The rapidly decreasing parameters. -/
noncomputable def t (i : ℕ) : ℝ := (1 / 100) ^ (i + 1)

lemma t_pos (i : ℕ) : 0 < t i := by unfold t; positivity

lemma t_le (i : ℕ) : t i ≤ 1 / 100 := by
  unfold t; rw [pow_succ]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

lemma t_lt {i k : ℕ} (h : i < k) : t k ≤ t i / 100 := by
  have h1 : t k ≤ (1 / 100 : ℝ) ^ (i + 1 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (1 / 100 : ℝ) ^ (i + 1 + 1) = t i / 100 := by unfold t; ring
  linarith

lemma t_eventually {w : ℝ} (hw : 0 < w) : ∃ I, ∀ i ≥ I, t i ≤ w := by
  obtain ⟨I, hI⟩ := exists_pow_lt_of_lt_one hw (by norm_num : (1 / 100 : ℝ) < 1)
  exact ⟨I, fun i hi => (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hI.le⟩

/-- Labels of the prescribed directions: independent pairs on two primary arcs, and secondary
directions. -/
inductive Label : Type
  | prim (i k : ℕ) (α β : ℝ) (hik : i < k) (hα : 0 ≤ α ∧ α ≤ t i ^ 3) (hβ : 0 ≤ β ∧ β ≤ t k ^ 3)
  | sec (j : ℕ) (h : ℝ) (hh : 0 ≤ h ∧ h ≤ 1 / 50)

/-- The prescribed direction. -/
noncomputable def Label.vec : Label → Point
  | .prim i k α β _ _ _ => primVec (t i) (t k) α β
  | .sec j h _ => secVec (t j) h

/-- The supporting functional at the prescribed direction. -/
noncomputable def Label.normal : Label → Point
  | .prim i k α β _ _ _ => primFun (t i) (t k) α β
  | .sec j h _ => secFun (t j) h

/-- The prescribed norm of the direction. -/
noncomputable def Label.value : Label → ℝ
  | .prim i k _ _ _ _ _ => 1 + (t i + t k) ^ 2 / 2
  | .sec _ h _ => 1 + h ^ 2 / 2

lemma primOK_t {i k : ℕ} {α β : ℝ} (hik : i < k) (hα : 0 ≤ α ∧ α ≤ t i ^ 3)
    (hβ : 0 ≤ β ∧ β ≤ t k ^ 3) : PrimOK (t i) (t k) α β :=
  ⟨t_le i, t_pos k, t_lt hik, hα.1, hα.2, hβ.1, hβ.2⟩

lemma secOK_t (j : ℕ) {h : ℝ} (hh : 0 ≤ h ∧ h ≤ 1 / 50) : SecOK (t j) h :=
  ⟨(t_pos j).le, t_le j, hh.1, hh.2⟩

lemma value_ge (a : Label) : 1 ≤ a.value := by
  cases a <;> simp only [Label.value, le_add_iff_nonneg_right] <;> positivity

lemma vec_le_two (a : Label) (c : Fin 5) : |a.vec c| ≤ 2 := by
  cases a with
  | prim i k α β hik hα hβ => exact (primOK_t hik hα hβ).vec_le_two c
  | sec j h hh => exact (secOK_t j hh).vec_le_two c

lemma normal_le_two (a : Label) (c : Fin 5) : |a.normal c| ≤ 2 := by
  cases a with
  | prim i k α β hik hα hβ => exact (primOK_t hik hα hβ).fun_le_two c
  | sec j h hh => exact (secOK_t j hh).fun_le_two c

lemma half_le_n (a : Label) : 1 / 2 ≤ n a.vec := by
  cases a with
  | prim i k α β hik hα hβ =>
    refine le_trans ?_ (abs_le_n _ 0)
    have h := (abs_le.mp (primOK_t hik hα hβ).crude.1).1
    exact le_trans (by simp only [Label.vec]; linarith) (le_abs_self _)
  | sec j h hh =>
    refine le_trans ?_ (abs_le_n _ 3)
    have h := (abs_le.mp (secOK_t j hh).vec_bd.2.2.2.1).1
    exact le_trans (by simp only [Label.vec]; linarith) (le_abs_self _)

lemma normal_self (a : Label) : ∑ c, a.normal c * a.vec c = a.value := by
  cases a with
  | prim i k α β hik hα hβ => exact (primOK_t hik hα hβ).self_eq
  | sec j h hh => simp only [Label.normal, Label.vec, Label.value, sec_identity]; ring

lemma mixed_rem (a b : Label) :
    ∑ c, (b.vec c - a.vec c) ^ 2 * (4 * b.vec c ^ 2 + 8 * a.vec c ^ 2) ≤ 10000 := by
  refine (rem_le (X := 4) (Y := 2) (fun c => ?_) (vec_le_two b) (vec_le_two a)).trans (by norm_num)
  have h1 := abs_le.mp (vec_le_two a c)
  have h2 := abs_le.mp (vec_le_two b c)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma support_upper (a b : Label) :
    ∑ c, a.normal c * b.vec c + 1 / 1000000 *
      ∑ c, (b.vec c - a.vec c) ^ 2 * (4 * b.vec c ^ 2 + 8 * a.vec c ^ 2) ≤ b.value := by
  have hR := mixed_rem a b
  have hv := value_ge b
  cases a with
  | prim i k α β hik hα hβ =>
    have H := primOK_t hik hα hβ
    cases b with
    | prim l m α' β' hlm hα' hβ' =>
      have H' := primOK_t hlm hα' hβ'
      simp only [Label.normal, Label.vec, Label.value]
      rcases lt_trichotomy i l with hil | rfl | hil
      · refine prim_cross (M := t i) H H' le_rfl ?_ (t_le i) ?_
        · linarith [t_lt hil, t_pos i]
        · rw [abs_of_nonpos] <;> linarith [t_lt hil, t_pos i, t_pos k, H'.k_le]
      · have hgap := prim_gap H H' (by
          rcases lt_trichotomy k m with h | rfl | h
          · exact Or.inr (Or.inl (t_lt h))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (t_lt h)))
        have hvar := prim_variation H H'
        linarith [sq_nonneg (t m - t k), sq_nonneg (α' - α), sq_nonneg (β' - β)]
      · refine prim_cross (M := t l) H H' ?_ le_rfl (t_le l) ?_
        · linarith [t_lt hil, t_pos l]
        · rw [abs_of_nonneg] <;> linarith [t_lt hil, t_pos l, t_pos m, H.k_le]
    | sec j h hh =>
      have := (abs_le.mp (prim_sec H (secOK_t j hh))).2
      simp only [Label.normal, Label.vec] at hR ⊢
      linarith
  | sec j h hh =>
    cases b with
    | prim l m α' β' hlm hα' hβ' =>
      have := (abs_le.mp (sec_prim (primOK_t hlm hα' hβ') (secOK_t j hh))).2
      simp only [Label.normal, Label.vec] at hR ⊢
      linarith
    | sec j' h' hh' => exact sec_gap (secOK_t j hh) (secOK_t j' hh')

lemma support_lower (a b : Label) :
    -(∑ c, a.normal c * b.vec c) + 20 * (1 / 1000000 : ℝ) ≤ b.value := by
  have hv := value_ge b
  have key : -(1 / 2 : ℝ) ≤ ∑ c, a.normal c * b.vec c := by
    cases a with
    | prim i k α β hik hα hβ =>
      have H := primOK_t hik hα hβ
      cases b with
      | prim l m α' β' hlm hα' hβ' =>
        exact le_trans (by norm_num) (prim_prim_low H (primOK_t hlm hα' hβ'))
      | sec j h hh => exact (abs_le.mp (prim_sec H (secOK_t j hh))).1
    | sec j h hh =>
      cases b with
      | prim l m α' β' hlm hα' hβ' =>
        exact (abs_le.mp (sec_prim (primOK_t hlm hα' hβ') (secOK_t j hh))).1
      | sec j' h' hh' => exact le_trans (by norm_num) (sec_sec_low (secOK_t j hh) (secOK_t j' hh'))
  linarith

/-- The common distance between the points with indices `i` and `k`. -/
noncomputable def r (i k : ℕ) : ℝ := |t i - t k| * (1 + (t i + t k) ^ 2 / 2)

lemma r_comm (i k : ℕ) : r i k = r k i := by unfold r; rw [abs_sub_comm, add_comm (t i)]

lemma arc_sub_same (T x y : ℝ) : arc T x - arc T y = (x - y) • secVec T (x + y) := by
  ext c
  fin_cases c <;> simp [arc, secVec] <;> ring

/-- One strictly convex norm realizes the same distance matrix on every independent selection from
the arcs, and on every single arc sampled at the parameters `t i`. -/
theorem exists_arc_norm : ∃ N : Point → ℝ, StrictNorm N ∧
    (∀ α : ℕ → ℝ, (∀ i, 0 ≤ α i ∧ α i ≤ t i ^ 3) → ∀ i k,
      N (arc (t i) (α i) - arc (t k) (α k)) = r i k) ∧
    (∀ j i k, N (arc (t j) (t i) - arc (t j) (t k)) = r i k) := by
  have : Nonempty Label := ⟨.sec 0 0 (by norm_num)⟩
  obtain ⟨N, hN, hval⟩ := exists_strictNorm Label.vec Label.normal Label.value
    (ε := 1 / 1000000) (by norm_num) normal_le_two vec_le_two half_le_n normal_self
    support_upper support_lower
  obtain ⟨-, hzero, hsmul, -, -⟩ := id hN
  have hN0 : N 0 = 0 := (hzero 0).mpr rfl
  have hneg : ∀ X Y, N (X - Y) = N (Y - X) := by
    intro X Y
    have := hsmul (-1) (Y - X)
    simpa using this
  have symm : ∀ (y : ℕ → Point), (∀ i k, i < k → N (y i - y k) = r i k) →
      ∀ i k, N (y i - y k) = r i k := by
    intro y h i k
    rcases lt_trichotomy i k with hik | rfl | hik
    · exact h i k hik
    · simp [r, hN0]
    · rw [hneg, r_comm]; exact h k i hik
  have tpos : ∀ {i k : ℕ}, i < k → 0 < t i - t k := by
    intro i k h; linarith [t_lt h, t_pos i]
  refine ⟨N, hN, fun α hα => symm _ fun i k hik => ?_, fun j => symm _ fun i k hik => ?_⟩
  · have h := hval (.prim i k (α i) (α k) hik (hα i) (hα k))
    rw [arc_sub (tpos hik).ne', hsmul]
    simp only [Label.vec, Label.value] at h
    rw [h, r]
  · have h := hval (.sec j (t i + t k)
      ⟨by linarith [t_pos i, t_pos k], by linarith [t_le i, t_le k]⟩)
    rw [arc_sub_same, hsmul]
    simp only [Label.vec, Label.value] at h
    rw [h, r]

/-! ### The coloring argument -/

/-- **Main theorem.** A strictly convex norm on five-space and an injectively enumerated bounded
sequence such that every coloring with natural-number colors has an isometric copy of the sequence
that misses a color. -/
theorem strict_convex_counterexample :
    ∃ (norm : Point → ℝ) (x : ℕ → Point),
      StrictNorm norm ∧ Function.Injective x ∧ (∃ R : ℝ, ∀ i, norm (x i) ≤ R) ∧
      ∀ c : Point → ℕ, ∃ (y : ℕ → Point) (k : ℕ),
        (∀ i j, norm (y i - y j) = norm (x i - x j)) ∧ (∀ i, c (y i) ≠ k) := by
  obtain ⟨N, hN, hprim, hsec⟩ := exists_arc_norm
  have hx := hprim (fun _ => 0) fun i => ⟨le_rfl, by have := t_pos i; positivity⟩
  refine ⟨N, fun i => arc (t i) 0, hN, ?_, ⟨1 + N (arc (t 0) 0), fun i => ?_⟩, fun c => ?_⟩
  · intro i k hik
    have h0 := congrFun hik 0
    simp only [arc, Matrix.cons_val] at h0
    have h1 : t i = t k := by linarith
    rcases lt_trichotomy i k with h | h | h
    · linarith [t_lt h, t_pos i]
    · exact h
    · linarith [t_lt h, t_pos k]
  · have h1 := hN.2.2.2.1 (arc (t i) 0 - arc (t 0) 0) (arc (t 0) 0)
    rw [sub_add_cancel, hx] at h1
    refine h1.trans (add_le_add_left ?_ _)
    have a1 := t_pos i; have a2 := t_le i; have a3 := t_pos 0; have a4 := t_le 0
    have b1 : |t i - t 0| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have b2 : (t i + t 0) ^ 2 ≤ 1 := by nlinarith
    calc r i 0 ≤ 1 / 2 * 2 :=
          mul_le_mul b1 (by linarith) (by positivity) (by norm_num)
      _ = 1 := by norm_num
  · by_cases hmono : ∃ j, ∀ α, 0 ≤ α ∧ α ≤ t j ^ 3 → c (arc (t j) α) = 0
    · obtain ⟨j, hj⟩ := hmono
      obtain ⟨I, hI⟩ := t_eventually (pow_pos (t_pos j) 3)
      obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
        (insert 0 ((Finset.range I).image fun i => c (arc (t j) (t i))))
      refine ⟨fun i => arc (t j) (t i), k, fun i l => by rw [hsec, hx], fun i hi => hk ?_⟩
      rcases lt_or_ge i I with h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, hi⟩)
      · rw [← hi, hj _ ⟨(t_pos i).le, hI i h⟩]; exact Finset.mem_insert_self _ _
    · push Not at hmono
      choose α hα hc using hmono
      exact ⟨fun i => arc (t i) (α i), 0, fun i l => by rw [hprim α hα, hx], hc⟩

/-! ### The same theorem for Mathlib's strictly convex spaces -/

/-- Five-space as a bare real vector space, without its usual norm. -/
def Space : Type := Point

noncomputable instance : AddCommGroup Space := inferInstanceAs (AddCommGroup Point)
noncomputable instance : Module ℝ Space := inferInstanceAs (Module ℝ Point)

/-- There are a strictly convex real normed space of dimension five and a bounded countably
infinite set `M` in it such that every coloring with natural-number colors has an isometric copy of
`M` that misses a color. -/
theorem strictConvexSpace_counterexample :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      StrictConvexSpace ℝ E ∧ Module.finrank ℝ E = 5 ∧
      ∃ M : Set E, M.Infinite ∧ M.Countable ∧ Bornology.IsBounded M ∧
        ∀ c : E → ℕ, ∃ f : M → E, Isometry f ∧ ∃ k, ∀ x, c (f x) ≠ k := by
  obtain ⟨N, x, ⟨h0, hz, hs, ha, hm⟩, hinj, ⟨R, hR⟩, hc⟩ := strict_convex_counterexample
  let : Norm Space := ⟨N⟩
  have core : NormedSpace.Core ℝ Space :=
    { norm_nonneg := h0
      norm_smul := hs
      norm_triangle := ha
      norm_eq_zero_iff := hz }
  let i1 : NormedAddCommGroup Space := NormedAddCommGroup.ofCore core
  let i2 : NormedSpace ℝ Space := NormedSpace.ofCore core
  refine ⟨Space, i1, i2, ?_, ?_, Set.range x, Set.infinite_range_of_injective hinj,
    Set.countable_range x, ?_, fun c => ?_⟩
  · refine StrictConvexSpace.of_norm_combo_ne_one fun u v hu hv huv => ?_
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add]
    exact (hm u v huv hu hv).ne
  · exact (Module.finrank_fin_fun ℝ : Module.finrank ℝ (Fin 5 → ℝ) = 5)
  · refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hR i
  · obtain ⟨y, k, hy, hk⟩ := hc c
    refine ⟨fun p => y p.2.choose, ?_, k, fun p => hk _⟩
    refine Isometry.of_dist_eq fun p q => ?_
    refine (dist_eq_norm (E := Space) _ _).trans
      (Eq.trans ?_ (dist_eq_norm (E := Space) (p : Space) q).symm)
    exact (hy _ _).trans (congrArg₂ (fun u v : Point => N (u - v)) p.2.choose_spec q.2.choose_spec)


end FranklGeherSagdeevTothStrictConvexity
