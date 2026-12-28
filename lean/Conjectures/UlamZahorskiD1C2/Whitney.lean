import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Whitney's extension theorem for `C²` functions and compact subsets of the line

Let `K` be a compact set of real numbers. If `g₀, g₁, g₂` satisfy Whitney's condition of order two
on `K`, then there is a `C²` function `f` on the line with `f = g₀`, `f' = g₁` and `f'' = g₂` on
`K` (`whitney_extension`).

On each gap of `K` we choose a cubic polynomial with the right boundary values and the right first
two moments. Together with `g₂` on `K` this gives a continuous function `h`, and `f` is obtained
by integrating `h` twice.
-/

open Set Filter Topology

namespace UlamZahorskiD1C2

/-- Whitney's condition of order two on a set `K` of real numbers: the Taylor remainders of `g₀`
and `g₁` are `o(|y - x|²)` and `o(|y - x|)`, uniformly for `x, y ∈ K` as `|y - x| → 0`. -/
def WhitneyCondition (K : Set ℝ) (g₀ g₁ g₂ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, |y - x| < δ →
    |g₀ y - g₀ x - g₁ x * (y - x) - g₂ x / 2 * (y - x) ^ 2| ≤ ε * (y - x) ^ 2 ∧
    |g₁ y - g₁ x - g₂ x * (y - x)| ≤ ε * |y - x|

/-- Whitney's condition implies that `g₂` is uniformly continuous on `K`. -/
lemma WhitneyCondition.second_close {K : Set ℝ} {g₀ g₁ g₂ : ℝ → ℝ}
    {ε δ : ℝ} (h : ∀ x ∈ K, ∀ y ∈ K, |y - x| < δ →
      |g₀ y - g₀ x - g₁ x * (y - x) - g₂ x / 2 * (y - x) ^ 2| ≤ ε * (y - x) ^ 2 ∧
      |g₁ y - g₁ x - g₂ x * (y - x)| ≤ ε * |y - x|)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : |y - x| < δ) (hε : 0 ≤ ε) :
    |g₂ y - g₂ x| ≤ 2 * ε := by
  rcases eq_or_ne x y with rfl | hne
  · simpa using hε
  have h1 := (h x hx y hy hxy).2
  have h2 := (h y hy x hx (by rwa [abs_sub_comm])).2
  have hpos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hne.symm)
  rw [abs_sub_comm x y] at h2
  have h3 : |(g₂ y - g₂ x) * (y - x)| ≤ 2 * ε * |y - x| := by
    have : (g₂ y - g₂ x) * (y - x) =
      (g₁ y - g₁ x - g₂ x * (y - x)) + (g₁ x - g₁ y - g₂ y * (x - y)) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  rw [abs_mul] at h3
  exact le_of_mul_le_mul_right h3 hpos

/-! ### The neighbours of a point in a compact set -/

/-- The largest point of `K` that is at most `t`. -/
noncomputable def lo (K : Set ℝ) (t : ℝ) : ℝ := sSup (K ∩ Iic t)

/-- The smallest point of `K` that is at least `t`. -/
noncomputable def hi (K : Set ℝ) (t : ℝ) : ℝ := sInf (K ∩ Ici t)

section neighbours

variable {K : Set ℝ} {m M t : ℝ}

lemma lo_isGreatest (hK : IsCompact K) (hm : m ∈ K) (ht : m ≤ t) :
    IsGreatest (K ∩ Iic t) (lo K t) :=
  (hK.inter_right isClosed_Iic).isGreatest_sSup ⟨m, hm, ht⟩

lemma hi_isLeast (hK : IsCompact K) (hM : M ∈ K) (ht : t ≤ M) :
    IsLeast (K ∩ Ici t) (hi K t) :=
  (hK.inter_right isClosed_Ici).isLeast_sInf ⟨M, hM, ht⟩

lemma lo_of_mem (ht : t ∈ K) : lo K t = t :=
  IsGreatest.csSup_eq ⟨⟨ht, mem_Iic.2 le_rfl⟩, fun _ h => h.2⟩

lemma hi_of_mem (ht : t ∈ K) : hi K t = t :=
  IsLeast.csInf_eq ⟨⟨ht, mem_Ici.2 le_rfl⟩, fun _ h => h.2⟩

lemma lo_of_gap {a b : ℝ} (ha : a ∈ K) (hgap : ∀ x ∈ Ioo a b, x ∉ K) (ht : t ∈ Ioo a b) :
    lo K t = a :=
  IsGreatest.csSup_eq ⟨⟨ha, ht.1.le⟩, fun x h => by
    by_contra hx
    exact hgap x ⟨not_le.1 hx, h.2.trans_lt ht.2⟩ h.1⟩

lemma hi_of_gap {a b : ℝ} (hb : b ∈ K) (hgap : ∀ x ∈ Ioo a b, x ∉ K) (ht : t ∈ Ioo a b) :
    hi K t = b :=
  IsLeast.csInf_eq ⟨⟨hb, ht.2.le⟩, fun x h => by
    by_contra hx
    exact hgap x ⟨ht.1.trans_le h.2, not_le.1 hx⟩ h.1⟩

/-- A point of `[m, M]` outside `K` lies in a gap of `K`. -/
lemma exists_gap (hK : IsCompact K) (hm : m ∈ K) (hM : M ∈ K) (ht : t ∈ Icc m M) (htK : t ∉ K) :
    ∃ a ∈ K, ∃ b ∈ K, t ∈ Ioo a b ∧ ∀ x ∈ Ioo a b, x ∉ K := by
  have h1 := lo_isGreatest hK hm ht.1
  have h2 := hi_isLeast hK hM ht.2
  refine ⟨_, h1.1.1, _, h2.1.1, ⟨lt_of_le_of_ne h1.1.2 fun h => htK (h ▸ h1.1.1),
    lt_of_le_of_ne h2.1.2 fun h => htK (h ▸ h2.1.1)⟩, fun x hx hxK => ?_⟩
  rcases le_total x t with h | h
  · exact absurd (h1.2 ⟨hxK, h⟩) (not_le.2 hx.1)
  · exact absurd (h2.2 ⟨hxK, h⟩) (not_le.2 hx.2)

end neighbours

/-- A function on a compact set `K` with derivative zero within `K` and with equal values at the
two ends of every gap is constant. -/
lemma constant_of_gaps {K : Set ℝ} (hK : IsCompact K) {m M : ℝ} (hm : m ∈ K) (hM : M ∈ K)
    (hKm : K ⊆ Icc m M) {w : ℝ → ℝ} (hw : ∀ x ∈ K, HasDerivWithinAt w 0 K x)
    (hgap : ∀ a ∈ K, ∀ b ∈ K, a < b → (∀ x ∈ Ioo a b, x ∉ K) → w b = w a) :
    ∀ x ∈ K, w x = w m := by
  have key : ∀ x ∈ Icc m M, HasDerivWithinAt (fun t => w (lo K t)) 0 (Icc m M) x := by
    intro x hx
    by_cases hxK : x ∈ K
    · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      have h := (hasDerivWithinAt_iff_isLittleO.1 (hw x hxK)).bound hc
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
      obtain ⟨δ, hδ, h⟩ := h
      refine ⟨δ, hδ, fun t htx ht => ?_⟩
      simp only [lo_of_mem hxK, smul_zero, sub_zero, Real.norm_eq_abs, Real.dist_eq] at h htx ⊢
      rcases le_total x t with hxt | hxt
      · have h1 := lo_isGreatest hK hm ht.1
        have h2 : x ≤ lo K t := h1.2 ⟨hxK, hxt⟩
        have h3 : lo K t ≤ t := h1.1.2
        rw [abs_of_nonneg (by linarith : 0 ≤ t - x)] at htx ⊢
        have := h (y := lo K t) (by rw [abs_of_nonneg (by linarith)]; linarith) h1.1.1
        rw [abs_of_nonneg (by linarith : 0 ≤ lo K t - x)] at this
        exact this.trans (by gcongr)
      · have h1 := hi_isLeast hK hM ht.2
        have h2 : hi K t ≤ x := h1.2 ⟨hxK, hxt⟩
        have h3 : t ≤ hi K t := h1.1.2
        have h4 : w (lo K t) = w (hi K t) := by
          by_cases htK : t ∈ K
          · rw [lo_of_mem htK, hi_of_mem htK]
          · obtain ⟨a, ha, b, hb, hab, hg⟩ := exists_gap hK hm hM ht htK
            rw [lo_of_gap ha hg hab, hi_of_gap hb hg hab,
              hgap a ha b hb (hab.1.trans hab.2) hg]
        rw [abs_of_nonpos (by linarith : t - x ≤ 0)] at htx ⊢
        have := h (y := hi K t) (by rw [abs_of_nonpos (by linarith)]; linarith) h1.1.1
        rw [abs_of_nonpos (by linarith : hi K t - x ≤ 0)] at this
        rw [h4]
        exact this.trans (by gcongr)
    · obtain ⟨a, ha, b, hb, hab, hg⟩ := exists_gap hK hm hM hx hxK
      refine ((hasDerivAt_const x (w a)).congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht
      rw [lo_of_gap ha hg ht]
  intro x hx
  have h := constant_of_derivWithin_zero (fun x hx => (key x hx).differentiableWithinAt)
    (fun x hx => by
      have hlt : m < M := hx.1.trans_lt hx.2
      exact (key x (Ico_subset_Icc_self hx)).derivWithin
        (uniqueDiffOn_Icc hlt x (Ico_subset_Icc_self hx))) x (hKm hx)
  simpa only [lo_of_mem hx, lo_of_mem hm] using h

/-! ### The polynomials on the gaps -/

section gap

variable (g₀ g₁ g₂ : ℝ → ℝ) (a b : ℝ)

/-- The normalised error of the first Taylor condition on `[a, b]`. -/
noncomputable def err₀ : ℝ :=
  (g₀ b - g₀ a - g₁ a * (b - a) - g₂ a / 2 * (b - a) ^ 2) / (b - a) ^ 2

/-- The normalised error of the second Taylor condition on `[a, b]`. -/
noncomputable def err₁ : ℝ := (g₁ b - g₁ a - g₂ a * (b - a)) / (b - a)

/-- First coefficient of the correction term on a gap. -/
noncomputable def coefA : ℝ :=
  -24 * err₁ g₁ g₂ a b + 60 * err₀ g₀ g₁ g₂ a b + 2 * (g₂ b - g₂ a)

/-- Second coefficient of the correction term on a gap. -/
noncomputable def coefB : ℝ :=
  60 * err₁ g₁ g₂ a b - 120 * err₀ g₀ g₁ g₂ a b - 10 * (g₂ b - g₂ a)

/-- The second derivative of the extension on the gap `(a, b)`, as a function of the normalised
variable `s`. -/
noncomputable def cub (s : ℝ) : ℝ :=
  g₂ a + (g₂ b - g₂ a) * s + s * (1 - s) * (coefA g₀ g₁ g₂ a b + coefB g₀ g₁ g₂ a b * s)

/-- The second derivative of the extension on the gap `(a, b)`. -/
noncomputable def gap₂ (t : ℝ) : ℝ := cub g₀ g₁ g₂ a b ((t - a) / (b - a))

/-- The first derivative of the extension on the gap `(a, b)`. -/
noncomputable def gap₁ (t : ℝ) : ℝ :=
  g₁ a + (b - a) * (g₂ a * ((t - a) / (b - a)) + (g₂ b - g₂ a) * ((t - a) / (b - a)) ^ 2 / 2 +
    coefA g₀ g₁ g₂ a b * (((t - a) / (b - a)) ^ 2 / 2 - ((t - a) / (b - a)) ^ 3 / 3) +
    coefB g₀ g₁ g₂ a b * (((t - a) / (b - a)) ^ 3 / 3 - ((t - a) / (b - a)) ^ 4 / 4))

/-- The extension on the gap `(a, b)`, a quintic polynomial. -/
noncomputable def gap₀ (t : ℝ) : ℝ :=
  g₀ a + g₁ a * (t - a) + (b - a) ^ 2 * (g₂ a * ((t - a) / (b - a)) ^ 2 / 2 +
    (g₂ b - g₂ a) * ((t - a) / (b - a)) ^ 3 / 6 +
    coefA g₀ g₁ g₂ a b * (((t - a) / (b - a)) ^ 3 / 6 - ((t - a) / (b - a)) ^ 4 / 12) +
    coefB g₀ g₁ g₂ a b * (((t - a) / (b - a)) ^ 4 / 12 - ((t - a) / (b - a)) ^ 5 / 20))

variable {a b}

lemma hasDerivAt_norm_var (t : ℝ) :
    HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t :=
  ((hasDerivAt_id t).sub_const a).div_const _

lemma hasDerivAt_gap₁ (hab : a < b) (t : ℝ) :
    HasDerivAt (gap₁ g₀ g₁ g₂ a b) (gap₂ g₀ g₁ g₂ a b t) t := by
  have hs := hasDerivAt_norm_var (a := a) (b := b) t
  have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have := (((((hs.const_mul (g₂ a)).add (((hs.pow 2).const_mul (g₂ b - g₂ a)).div_const 2)).add
    ((((hs.pow 2).div_const 2).sub ((hs.pow 3).div_const 3)).const_mul (coefA g₀ g₁ g₂ a b))).add
    ((((hs.pow 3).div_const 3).sub ((hs.pow 4).div_const 4)).const_mul
      (coefB g₀ g₁ g₂ a b))).const_mul (b - a)).const_add (g₁ a)
  refine this.congr_deriv ?_
  simp only [gap₂, cub]
  generalize coefA g₀ g₁ g₂ a b = A
  generalize coefB g₀ g₁ g₂ a b = B
  norm_num
  field_simp
  ring

lemma hasDerivAt_gap₀ (hab : a < b) (t : ℝ) :
    HasDerivAt (gap₀ g₀ g₁ g₂ a b) (gap₁ g₀ g₁ g₂ a b t) t := by
  have hs := hasDerivAt_norm_var (a := a) (b := b) t
  have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have := (((((((hs.pow 2).const_mul (g₂ a)).div_const 2).add
    (((hs.pow 3).const_mul (g₂ b - g₂ a)).div_const 6)).add
    ((((hs.pow 3).div_const 6).sub ((hs.pow 4).div_const 12)).const_mul
      (coefA g₀ g₁ g₂ a b))).add
    ((((hs.pow 4).div_const 12).sub ((hs.pow 5).div_const 20)).const_mul
      (coefB g₀ g₁ g₂ a b))).const_mul ((b - a) ^ 2))
  have h2 := ((((hasDerivAt_id t).sub_const a).const_mul (g₁ a)).const_add (g₀ a)).add this
  refine h2.congr_deriv ?_
  simp only [gap₁]
  generalize coefA g₀ g₁ g₂ a b = A
  generalize coefB g₀ g₁ g₂ a b = B
  norm_num
  field_simp
  ring

lemma gap₁_left : gap₁ g₀ g₁ g₂ a b a = g₁ a := by simp [gap₁]

lemma gap₀_left : gap₀ g₀ g₁ g₂ a b a = g₀ a := by simp [gap₀]

lemma gap₁_right (hab : a < b) : gap₁ g₀ g₁ g₂ a b b = g₁ b := by
  have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
  simp only [gap₁, coefA, coefB, err₁, div_self hL]
  generalize err₀ g₀ g₁ g₂ a b = E
  field_simp
  ring

lemma gap₀_right (hab : a < b) : gap₀ g₀ g₁ g₂ a b b = g₀ b := by
  have hL : b - a ≠ 0 := (sub_pos.2 hab).ne'
  simp only [gap₀, coefA, coefB, err₀, div_self hL]
  generalize err₁ g₁ g₂ a b = E
  field_simp
  ring

lemma gap₂_left : gap₂ g₀ g₁ g₂ a b a = g₂ a := by simp [gap₂, cub]

lemma gap₂_right (hab : a < b) : gap₂ g₀ g₁ g₂ a b b = g₂ b := by
  simp [gap₂, cub, div_self (sub_pos.2 hab).ne']

lemma continuous_gap₂ : Continuous (gap₂ g₀ g₁ g₂ a b) := by
  unfold gap₂ cub
  fun_prop

/-- On a gap the second derivative of the extension stays close to its value at the left end. -/
lemma gap₂_close (hab : a < b) {ε : ℝ}
    (h0 : |g₀ b - g₀ a - g₁ a * (b - a) - g₂ a / 2 * (b - a) ^ 2| ≤ ε * (b - a) ^ 2)
    (h1 : |g₁ b - g₁ a - g₂ a * (b - a)| ≤ ε * |b - a|) (h2 : |g₂ b - g₂ a| ≤ 2 * ε)
    {t : ℝ} (ht : t ∈ Icc a b) : |gap₂ g₀ g₁ g₂ a b t - g₂ a| ≤ 290 * ε := by
  have hL : 0 < b - a := sub_pos.2 hab
  have e0 : |err₀ g₀ g₁ g₂ a b| ≤ ε := by
    rw [err₀, abs_div, abs_of_pos (pow_pos hL 2), div_le_iff₀ (pow_pos hL 2)]
    exact h0
  have e1 : |err₁ g₁ g₂ a b| ≤ ε := by
    rw [err₁, abs_div, div_le_iff₀ (abs_pos.2 hL.ne')]
    exact h1
  have hs0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.2 ht.1) hL.le
  have hs1 : (t - a) / (b - a) ≤ 1 := (div_le_one hL).2 (by linarith [ht.2])
  simp only [gap₂, cub]
  generalize (t - a) / (b - a) = s at hs0 hs1
  have hA : |coefA g₀ g₁ g₂ a b| ≤ 88 * ε := by
    rw [abs_le] at *
    unfold coefA
    constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, h2.1, h2.2]
  have hB : |coefB g₀ g₁ g₂ a b| ≤ 200 * ε := by
    rw [abs_le] at *
    unfold coefB
    constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, h2.1, h2.2]
  generalize coefA g₀ g₁ g₂ a b = A at hA
  generalize coefB g₀ g₁ g₂ a b = B at hB
  have hs : |s| ≤ 1 := by rwa [abs_of_nonneg hs0]
  have hss : |s * (1 - s)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hs0 (by linarith))]
    nlinarith
  calc |g₂ a + (g₂ b - g₂ a) * s + s * (1 - s) * (A + B * s) - g₂ a|
      = |(g₂ b - g₂ a) * s + s * (1 - s) * (A + B * s)| := by ring_nf
    _ ≤ |g₂ b - g₂ a| * |s| + |s * (1 - s)| * (|A| + |B| * |s|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul (s * (1 - s))]
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_mul])
    _ ≤ |g₂ b - g₂ a| * 1 + 1 * (|A| + |B| * 1) := by gcongr
    _ ≤ 290 * ε := by linarith

end gap

/-! ### The extension -/

/-- The second derivative of the extension on the convex hull of `K`. -/
noncomputable def second (K : Set ℝ) (g₀ g₁ g₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  gap₂ g₀ g₁ g₂ (lo K t) (hi K t) t

lemma second_of_mem {K : Set ℝ} (g₀ g₁ g₂ : ℝ → ℝ) {t : ℝ} (ht : t ∈ K) :
    second K g₀ g₁ g₂ t = g₂ t := by
  rw [second, lo_of_mem ht, gap₂_left]

lemma second_of_gap {K : Set ℝ} (g₀ g₁ g₂ : ℝ → ℝ) {a b t : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (hab : a < b) (hgap : ∀ x ∈ Ioo a b, x ∉ K) (ht : t ∈ Icc a b) :
    second K g₀ g₁ g₂ t = gap₂ g₀ g₁ g₂ a b t := by
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · rw [second_of_mem _ _ _ ha, gap₂_left]
  rcases eq_or_lt_of_le ht.2 with rfl | h2
  · rw [second_of_mem _ _ _ hb, gap₂_right _ _ _ hab]
  · rw [second, lo_of_gap ha hgap ⟨h1, h2⟩, hi_of_gap hb hgap ⟨h1, h2⟩]

lemma continuousOn_second {K : Set ℝ} (hK : IsCompact K) {g₀ g₁ g₂ : ℝ → ℝ}
    (h : WhitneyCondition K g₀ g₁ g₂) {m M : ℝ} (hm : m ∈ K) (hM : M ∈ K) :
    ContinuousOn (second K g₀ g₁ g₂) (Icc m M) := by
  intro x hx
  by_cases hxK : x ∈ K
  · rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨δ, hδ, H⟩ := h (η / 300) (by positivity)
    -- the estimate at a point with both neighbours close to `x`
    have near : ∀ t ∈ Icc m M, |lo K t - x| < δ / 2 → |hi K t - x| < δ / 2 →
        dist (second K g₀ g₁ g₂ t) (second K g₀ g₁ g₂ x) < η := by
      intro t ht h1 h2
      rw [second_of_mem _ _ _ hxK, Real.dist_eq]
      have ha := lo_isGreatest hK hm ht.1
      have hb := hi_isLeast hK hM ht.2
      have c1 := WhitneyCondition.second_close H hxK ha.1.1 (by linarith) (by positivity)
      have c2 : |second K g₀ g₁ g₂ t - g₂ (lo K t)| ≤ 290 * (η / 300) := by
        rcases eq_or_lt_of_le (ha.1.2.trans hb.1.2 : lo K t ≤ hi K t) with he | hlt
        · have : t = lo K t := le_antisymm (hb.1.2.trans he.ge) ha.1.2
          rw [second_of_mem _ _ _ (this ▸ ha.1.1), ← this, sub_self, abs_zero]
          positivity
        · have hd : |hi K t - lo K t| < δ := by
            rw [abs_lt] at *
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          have := H _ ha.1.1 _ hb.1.1 hd
          exact gap₂_close _ _ _ hlt this.1 this.2
            (WhitneyCondition.second_close H ha.1.1 hb.1.1 hd (by positivity)) ⟨ha.1.2, hb.1.2⟩
      calc |second K g₀ g₁ g₂ t - g₂ x|
          ≤ |second K g₀ g₁ g₂ t - g₂ (lo K t)| + |g₂ (lo K t) - g₂ x| := abs_sub_le _ _ _
        _ < η := by linarith
    -- points on the right of `x`
    have right : ∃ ρ > 0, ∀ t ∈ Icc m M, x ≤ t → t < x + ρ →
        dist (second K g₀ g₁ g₂ t) (second K g₀ g₁ g₂ x) < η := by
      by_cases hc : ∃ c ∈ K, x < c ∧ c < x + δ / 2
      · obtain ⟨c, hcK, hxc, hcδ⟩ := hc
        refine ⟨c - x, by linarith, fun t ht hxt htc => near t ht ?_ ?_⟩
        · have ha := lo_isGreatest hK hm ht.1
          have h1 : x ≤ lo K t := ha.2 ⟨hxK, hxt⟩
          have h2 : lo K t ≤ t := ha.1.2
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hb := hi_isLeast hK hM ht.2
          have h1 : hi K t ≤ c := hb.2 ⟨hcK, by simp only [mem_Ici]; linarith⟩
          have h2 : t ≤ hi K t := hb.1.2
          rw [abs_of_nonneg (by linarith)]
          linarith
      · push Not at hc
        rcases eq_or_lt_of_le hx.2 with rfl | hxM
        · exact ⟨1, one_pos, fun t ht hxt _ => by
            rw [le_antisymm ht.2 hxt, dist_self]; exact hη⟩
        · -- `x` is the left end of a gap
          have hnt : min (x + δ / 4) ((x + M) / 2) ∈ Icc m M :=
            ⟨le_min (by linarith [hx.1]) (by linarith [hx.1]),
              (min_le_right _ _).trans (by linarith)⟩
          have hxn : x < min (x + δ / 4) ((x + M) / 2) := lt_min (by linarith) (by linarith)
          have hnK : min (x + δ / 4) ((x + M) / 2) ∉ K := fun hn => by
            have := hc _ hn hxn
            linarith [min_le_left (x + δ / 4) ((x + M) / 2)]
          obtain ⟨a, ha, b, hb, hab, hg⟩ := exists_gap hK hm hM hnt hnK
          have hax : a = x := by
            refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => hg x ⟨hlt,
              hxn.trans hab.2⟩ hxK)
            have := hc a ha hlt
            linarith [min_le_left (x + δ / 4) ((x + M) / 2), hab.1]
          subst hax
          have hlt := hab.1.trans hab.2
          obtain ⟨ρ, hρ, hc2⟩ := Metric.continuous_iff.1 (continuous_gap₂ g₀ g₁ g₂ (a := a)
            (b := b)) a η hη
          refine ⟨min ρ (b - a), lt_min hρ (by linarith), fun t _ hxt htρ => ?_⟩
          have t1 := min_le_left ρ (b - a)
          have t2 := min_le_right ρ (b - a)
          rw [second_of_gap _ _ _ ha hb hlt hg ⟨hxt, by linarith⟩,
            second_of_gap _ _ _ ha hb hlt hg ⟨le_rfl, hlt.le⟩]
          exact hc2 t (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    -- points on the left of `x`
    have left : ∃ ρ > 0, ∀ t ∈ Icc m M, t ≤ x → x - ρ < t →
        dist (second K g₀ g₁ g₂ t) (second K g₀ g₁ g₂ x) < η := by
      by_cases hc : ∃ c ∈ K, c < x ∧ x - δ / 2 < c
      · obtain ⟨c, hcK, hxc, hcδ⟩ := hc
        refine ⟨x - c, by linarith, fun t ht hxt htc => near t ht ?_ ?_⟩
        · have ha := lo_isGreatest hK hm ht.1
          have h1 : c ≤ lo K t := ha.2 ⟨hcK, by simp only [mem_Iic]; linarith⟩
          have h2 : lo K t ≤ t := ha.1.2
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hb := hi_isLeast hK hM ht.2
          have h1 : hi K t ≤ x := hb.2 ⟨hxK, hxt⟩
          have h2 : t ≤ hi K t := hb.1.2
          rw [abs_of_nonpos (by linarith)]
          linarith
      · push Not at hc
        rcases eq_or_lt_of_le hx.1 with rfl | hxM
        · exact ⟨1, one_pos, fun t ht hxt _ => by
            rw [le_antisymm hxt ht.1, dist_self]; exact hη⟩
        · -- `x` is the right end of a gap
          have hnt : max (x - δ / 4) ((x + m) / 2) ∈ Icc m M :=
            ⟨le_trans (by linarith) (le_max_right _ _),
              max_le (by linarith [hx.2]) (by linarith [hx.2])⟩
          have hxn : max (x - δ / 4) ((x + m) / 2) < x := max_lt (by linarith) (by linarith)
          have hnK : max (x - δ / 4) ((x + m) / 2) ∉ K := fun hn => by
            have := hc _ hn hxn
            linarith [le_max_left (x - δ / 4) ((x + m) / 2)]
          obtain ⟨a, ha, b, hb, hab, hg⟩ := exists_gap hK hm hM hnt hnK
          have hbx : b = x := by
            refine le_antisymm (not_lt.1 fun hlt => hg x ⟨hab.1.trans hxn, hlt⟩ hxK)
              (not_lt.1 fun hlt => ?_)
            have := hc b hb hlt
            linarith [le_max_left (x - δ / 4) ((x + m) / 2), hab.2]
          subst hbx
          have hlt := hab.1.trans hab.2
          obtain ⟨ρ, hρ, hc2⟩ := Metric.continuous_iff.1 (continuous_gap₂ g₀ g₁ g₂ (a := a)
            (b := b)) b η hη
          refine ⟨min ρ (b - a), lt_min hρ (by linarith), fun t _ hxt htρ => ?_⟩
          have t1 := min_le_left ρ (b - a)
          have t2 := min_le_right ρ (b - a)
          rw [second_of_gap _ _ _ ha hb hlt hg ⟨by linarith, hxt⟩,
            second_of_gap _ _ _ ha hb hlt hg ⟨hlt.le, le_rfl⟩]
          exact hc2 t (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
    obtain ⟨ρ₁, h1, H1⟩ := right
    obtain ⟨ρ₂, h2, H2⟩ := left
    refine ⟨min ρ₁ ρ₂, lt_min h1 h2, fun t ht htx => ?_⟩
    rw [Real.dist_eq, abs_lt] at htx
    rcases le_total x t with hxt | hxt
    · exact H1 t ht hxt (by linarith [min_le_left ρ₁ ρ₂, htx.2])
    · exact H2 t ht hxt (by linarith [min_le_right ρ₁ ρ₂, htx.1])
  · obtain ⟨a, ha, b, hb, hab, hg⟩ := exists_gap hK hm hM hx hxK
    refine ((continuous_gap₂ g₀ g₁ g₂ (a := a) (b := b)).continuousAt.congr
      ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht
    exact (second_of_gap _ _ _ ha hb (hab.1.trans hab.2) hg (Ioo_subset_Icc_self ht)).symm

/-- Two functions with the same derivative on `[a, b]` have the same increment. -/
lemma increment_eq {F G f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (f t) t) (hG : ∀ t ∈ Icc a b, HasDerivAt G (f t) t) :
    F b - F a = G b - G a := by
  have h : ∀ t ∈ Icc a b, HasDerivAt (fun t => F t - G t) 0 t := fun t ht => by
    have h0 := (hF t ht).fun_sub (hG t ht)
    rwa [sub_self] at h0
  have := constant_of_has_deriv_right_zero
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  linarith

/-- **Whitney's extension theorem** for `C²` functions and compact subsets of the line. Continuity
of `g₀, g₁, g₂` on `K` is not assumed, since it follows from the condition. -/
theorem whitney_extension {K : Set ℝ} (hK : IsCompact K) {g₀ g₁ g₂ : ℝ → ℝ}
    (h : WhitneyCondition K g₀ g₁ g₂) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ (∀ x ∈ K, f x = g₀ x) ∧ (∀ x ∈ K, deriv f x = g₁ x) ∧
      ∀ x ∈ K, deriv (deriv f) x = g₂ x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, contDiff_const, by simp, by simp, by simp⟩
  obtain ⟨m, hm⟩ := hK.exists_isLeast hne
  obtain ⟨M, hM⟩ := hK.exists_isGreatest hne
  have hmM : m ≤ M := hm.2 hM.1
  have hKm : K ⊆ Icc m M := fun x hx => ⟨hm.2 hx, hM.2 hx⟩
  have hcont := continuousOn_second hK h hm.1 hM.1
  set H : ℝ → ℝ := IccExtend hmM ((Icc m M).domRestrict (second K g₀ g₁ g₂)) with hH
  have Hcont : Continuous H := (continuousOn_iff_continuous_domRestrict.1 hcont).Icc_extend'
  have Heq : ∀ t ∈ Icc m M, H t = second K g₀ g₁ g₂ t := fun t ht => by
    rw [hH, IccExtend_of_mem _ _ ht]; rfl
  set F₁ : ℝ → ℝ := fun t => g₁ m + ∫ u in m..t, H u with hF₁
  have dF₁ : ∀ t, HasDerivAt F₁ (H t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (Hcont.intervalIntegrable _ _)
      Hcont.stronglyMeasurable.stronglyMeasurableAtFilter Hcont.continuousAt).const_add _
  have cF₁ : Continuous F₁ := continuous_iff_continuousAt.2 fun t => (dF₁ t).continuousAt
  set F₀ : ℝ → ℝ := fun t => g₀ m + ∫ u in m..t, F₁ u with hF₀
  have dF₀ : ∀ t, HasDerivAt F₀ (F₁ t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (cF₁.intervalIntegrable _ _)
      cF₁.stronglyMeasurable.stronglyMeasurableAtFilter cF₁.continuousAt).const_add _
  have e₁ : deriv F₀ = F₁ := funext fun t => (dF₀ t).deriv
  have e₂ : deriv F₁ = H := funext fun t => (dF₁ t).deriv
  -- the first derivative
  have w₁ : ∀ x ∈ K, HasDerivWithinAt g₁ (g₂ x) K x := by
    intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, h'⟩ := h c hc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun y hy hyK => ?_⟩
    have := (h' x hx y hyK (by rwa [Real.dist_eq] at hy)).2
    rwa [smul_eq_mul, mul_comm (y - x)]
  have E₁ : ∀ x ∈ K, F₁ x = g₁ x := by
    have := constant_of_gaps hK hm.1 hM.1 hKm (w := fun t => g₁ t - F₁ t)
      (fun x hx => by
        have := (w₁ x hx).sub (dF₁ x).hasDerivWithinAt
        rwa [Heq x (hKm hx), second_of_mem _ _ _ hx, sub_self] at this)
      (fun a ha b hb hab hg => by
        have := increment_eq (F := F₁) (G := gap₁ g₀ g₁ g₂ a b) hab.le (fun t _ => dF₁ t)
          (fun t ht => by
            rw [Heq t ⟨(hKm ha).1.trans ht.1, ht.2.trans (hKm hb).2⟩,
              second_of_gap _ _ _ ha hb hab hg ht]
            exact hasDerivAt_gap₁ _ _ _ hab t)
        rw [gap₁_left, gap₁_right _ _ _ hab] at this
        linarith)
    intro x hx
    have h1 := this x hx
    have h2 : F₁ m = g₁ m := by simp [hF₁]
    linarith
  -- the function itself
  have w₀ : ∀ x ∈ K, HasDerivWithinAt g₀ (g₁ x) K x := by
    intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, h'⟩ := h 1 one_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min δ (c / (1 + |g₂ x / 2|)), lt_min hδ (by positivity), fun y hy hyK => ?_⟩
    rw [Real.dist_eq, lt_min_iff, lt_div_iff₀ (by positivity)] at hy
    have := (h' x hx y hyK hy.1).1
    rw [smul_eq_mul, mul_comm (y - x), Real.norm_eq_abs, Real.norm_eq_abs]
    calc |g₀ y - g₀ x - g₁ x * (y - x)|
        = |(g₀ y - g₀ x - g₁ x * (y - x) - g₂ x / 2 * (y - x) ^ 2)
            + g₂ x / 2 * (y - x) ^ 2| := by ring_nf
      _ ≤ 1 * (y - x) ^ 2 + |g₂ x / 2| * (y - x) ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add this ?_)
          rw [abs_mul, abs_of_nonneg (sq_nonneg (y - x))]
      _ = |y - x| * (1 + |g₂ x / 2|) * |y - x| := by rw [← sq_abs (y - x)]; ring
      _ ≤ c * |y - x| := by gcongr; exact hy.2.le
  have E₀ : ∀ x ∈ K, F₀ x = g₀ x := by
    have := constant_of_gaps hK hm.1 hM.1 hKm (w := fun t => g₀ t - F₀ t)
      (fun x hx => by
        have := (w₀ x hx).sub (dF₀ x).hasDerivWithinAt
        rwa [E₁ x hx, sub_self] at this)
      (fun a ha b hb hab hg => by
        have eq₁ : ∀ t ∈ Icc a b, F₁ t = gap₁ g₀ g₁ g₂ a b t := fun t ht => by
          have := increment_eq (F := F₁) (G := gap₁ g₀ g₁ g₂ a b) ht.1 (fun t _ => dF₁ t)
            (fun u hu => by
              have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.trans ht.2⟩
              rw [Heq u ⟨(hKm ha).1.trans hu'.1, hu'.2.trans (hKm hb).2⟩,
                second_of_gap _ _ _ ha hb hab hg hu']
              exact hasDerivAt_gap₁ _ _ _ hab u)
          rw [gap₁_left, E₁ a ha] at this
          linarith
        have := increment_eq (F := F₀) (G := gap₀ g₀ g₁ g₂ a b) hab.le (fun t _ => dF₀ t)
          (fun t ht => by
            rw [eq₁ t ht]
            exact hasDerivAt_gap₀ _ _ _ hab t)
        rw [gap₀_left, gap₀_right _ _ _ hab] at this
        linarith)
    intro x hx
    have h1 := this x hx
    have h2 : F₀ m = g₀ m := by simp [hF₀]
    linarith
  refine ⟨F₀, ?_, E₀, fun x hx => by rw [e₁, E₁ x hx], fun x hx => by
    rw [e₁, e₂, Heq x (hKm hx), second_of_mem _ _ _ hx]⟩
  have c1 : ContDiff ℝ 1 F₁ :=
    contDiff_one_iff_deriv.2 ⟨fun t => (dF₁ t).differentiableAt, e₂ ▸ Hcont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun t => (dF₀ t).differentiableAt, by simp, e₁ ▸ c1⟩

end UlamZahorskiD1C2
