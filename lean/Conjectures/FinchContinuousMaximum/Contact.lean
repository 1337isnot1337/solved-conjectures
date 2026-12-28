import Conjectures.FinchContinuousMaximum.Recursion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The maximizing argument and Finch's formulas

For `x ≥ 2` the unique maximizing `y` is `contact a x`. It is continuous and monotone in `x`, and
`contact a x + 1` is the derivative of `a`. This gives the explicit first pieces and Finch's
implicit prescription, with the right derivative at the argument.
-/

open Set Filter Topology

namespace FinchContinuousMaximum

/-- The argument `y ≥ 1` at which the maximum defining `a x` is attained. -/
noncomputable def contact (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  Classical.epsilon fun y => 1 ≤ y ∧ a x = (y + 1) * (x - a y)

/-- The quadratic estimate behind both the continuous and the discrete coincidence: a line
through `(k, v)` with slope `s` that lies below a value `w` at `u` bounds the constraint
from `u` at the point `v + (k + 1) s`. -/
lemma constraint_le_of_support {k v s u w : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u + 1)
    (hw : v + s * (u - k) ≤ w) :
    (u + 1) * (v + (k + 1) * s - w) ≤ (k + 1) ^ 2 * s := by
  have h1 : (u + 1) * (v + (k + 1) * s - w) ≤ (u + 1) * (v + (k + 1) * s - (v + s * (u - k))) :=
    mul_le_mul_of_nonneg_left (by linarith) hu
  nlinarith [mul_nonneg hs (sq_nonneg (u - k))]

namespace IsFinch

variable {a : ℝ → ℝ}

lemma contact_spec (h : IsFinch a) {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ contact a x ∧ a x = (contact a x + 1) * (x - a (contact a x)) := by
  obtain ⟨y, hy1, -, hy⟩ := h.exists_contact hx
  exact Classical.epsilon_spec (p := fun y => 1 ≤ y ∧ a x = (y + 1) * (x - a y)) ⟨y, hy1, hy⟩

lemma contact_eq (h : IsFinch a) {x y : ℝ} (hx : 2 ≤ x) (hy : 1 ≤ y)
    (hxy : a x = (y + 1) * (x - a y)) : contact a x = y :=
  h.contact_unique (by linarith) (h.contact_spec hx).1 hy (h.contact_spec hx).2 hxy

lemma contact_le (h : IsFinch a) {x : ℝ} (hx : 2 ≤ x) : contact a x ≤ x - 1 := by
  obtain ⟨y, hy1, hyx, hy⟩ := h.exists_contact hx
  rwa [h.contact_eq hx hy1 hy]

/-- The line of slope `contact a x + 1` through `(x, a x)` supports `a`. -/
lemma support (h : IsFinch a) {x t : ℝ} (hx : 2 ≤ x) (ht : 1 ≤ t) :
    a x + (contact a x + 1) * (t - x) ≤ a t := by
  obtain ⟨h1, h2⟩ := h.contact_spec hx
  have := h.line_le ht h1
  linear_combination this + h2

/-- A supporting slope `s` at `y` determines the value and the maximizer at `a y + (y + 1) s`. -/
lemma of_support (h : IsFinch a) {x y s : ℝ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hs : 0 ≤ s)
    (hsup : ∀ t, 1 ≤ t → a y + s * (t - y) ≤ a t) (hxy : x = a y + (y + 1) * s) :
    contact a x = y ∧ a x = (y + 1) ^ 2 * s := by
  have hv : a x = (y + 1) ^ 2 * s := by
    apply le_antisymm
    · obtain ⟨h1, h2⟩ := h.contact_spec hx
      rw [h2]
      nth_rw 2 [hxy]
      exact constraint_le_of_support hs (by linarith) (hsup _ h1)
    · have := h.line_le (x := x) (by linarith) hy
      rw [hxy] at this ⊢
      linarith
  refine ⟨h.contact_eq hx hy ?_, hv⟩
  rw [hv, hxy]; ring

/-! ### The first pieces -/

lemma piece_two_three (h : IsFinch a) {x : ℝ} (h1 : 2 ≤ x) (h2 : x ≤ 3) :
    contact a x = 1 ∧ a x = 2 * (x - 1) := by
  have := h.of_support (y := 1) (s := (x - 1) / 2) h1 le_rfl (by linarith)
    (fun t ht => by rw [h.one]; nlinarith [h.self_le ht]) (by rw [h.one]; ring)
  exact ⟨this.1, by rw [this.2]; ring⟩

lemma piece_three_five (h : IsFinch a) {x : ℝ} (h1 : 3 ≤ x) (h2 : x ≤ 5) :
    contact a x = (x - 1) / 2 ∧ a x = (x + 1) ^ 2 / 4 := by
  have hy : a ((x - 1) / 2) = (x - 1) / 2 := h.init _ (by linarith) (by linarith)
  have := h.of_support (x := x) (y := (x - 1) / 2) (s := 1) (by linarith) (by linarith) zero_le_one
    (fun t ht => by rw [hy]; linarith [h.self_le ht]) (by rw [hy]; ring)
  exact ⟨this.1, by rw [this.2]; ring⟩

lemma piece_five_eight (h : IsFinch a) {x : ℝ} (h1 : 5 ≤ x) (h2 : x ≤ 8) :
    contact a x = 2 ∧ a x = 3 * (x - 2) := by
  have := h.of_support (x := x) (y := 2) (s := (x - 2) / 3) (by linarith) (by norm_num)
    (by linarith)
    (fun t ht => by
      rw [h.two]
      rcases le_total t 2 with h' | h'
      · nlinarith [h.self_le ht]
      · nlinarith [h.two_mul_le ht]) (by rw [h.two]; ring)
  exact ⟨this.1, by rw [this.2]; ring⟩

lemma piece_eight_twelve (h : IsFinch a) {x : ℝ} (h1 : 8 ≤ x) (h2 : x ≤ 12) :
    contact a x = x / 4 ∧ a x = (x + 4) ^ 2 / 8 := by
  have hy : a (x / 4) = 2 * (x / 4 - 1) := (h.piece_two_three (by linarith) (by linarith)).2
  have := h.of_support (x := x) (y := x / 4) (s := 2) (by linarith) (by linarith) (by norm_num)
    (fun t ht => by rw [hy]; linarith [h.two_mul_le ht]) (by rw [hy]; ring)
  exact ⟨this.1, by rw [this.2]; ring⟩

/-! ### Continuity and derivatives -/

lemma contact_monotoneOn (h : IsFinch a) : MonotoneOn (contact a) (Ici 2) := by
  intro x hx z hz hxz
  rcases hxz.eq_or_lt with e | hlt
  · rw [e]
  have hx' : 2 ≤ x := hx
  have hz' : 2 ≤ z := hz
  have h1 := h.support hx' (t := z) (by linarith)
  have h2 := h.support hz' (t := x) (by linarith)
  have : 0 ≤ (contact a z - contact a x) * (z - x) := by linarith
  linarith [nonneg_of_mul_nonneg_left this (by linarith)]

theorem contact_continuousOn (h : IsFinch a) : ContinuousOn (contact a) (Ici 2) := by
  intro x₀ hx₀
  have hx₀' : 2 ≤ x₀ := hx₀
  refine (isCompact_Icc (a := (1 : ℝ)) (b := x₀)).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one x₀))] with x hx hx1
    have hx1' : x < x₀ + 1 := hx1
    exact ⟨(h.contact_spec hx).1, by linarith [h.contact_le hx]⟩
  · intro y hy hcl
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.mp hcl
    have hmem : ∀ᶠ x in U, x ∈ Ici (2 : ℝ) := hU self_mem_nhdsWithin
    have hUx : Tendsto id (U : Filter ℝ) (𝓝 x₀) := hU.trans nhdsWithin_le_nhds
    have hax : Tendsto a U (𝓝 (a x₀)) := by
      have := (h.continuousOn x₀ (by simp only [mem_Ici]; linarith)).mono
        (Ici_subset_Ici.mpr (by norm_num) : Ici (2 : ℝ) ⊆ Ici 1)
      exact this.mono_left hU
    have hay : Tendsto (fun x => a (contact a x)) U (𝓝 (a y)) := by
      have hc : Tendsto a (𝓝[Ici 1] y) (𝓝 (a y)) := h.continuousOn y hy.1
      refine hc.comp (tendsto_nhdsWithin_iff.mpr ⟨hUy, ?_⟩)
      filter_upwards [hmem] with x hx using (h.contact_spec hx).1
    have hlim : Tendsto a U (𝓝 ((y + 1) * (x₀ - a y))) := by
      refine ((hUy.add_const 1).mul (hUx.sub hay)).congr' ?_
      filter_upwards [hmem] with x hx using (h.contact_spec hx).2.symm
    exact (h.contact_eq hx₀ hy.1 (tendsto_nhds_unique hax hlim)).symm

theorem hasDerivWithinAt (h : IsFinch a) {x₀ : ℝ} (hx₀ : 2 ≤ x₀) :
    HasDerivWithinAt a (contact a x₀ + 1) (Ici 2) x₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont := Metric.continuousWithinAt_iff'.mp (h.contact_continuousOn x₀ hx₀) c hc
  filter_upwards [hcont, self_mem_nhdsWithin] with x hx hx2
  have hx2' : 2 ≤ x := hx2
  have h1 := h.support hx₀ (t := x) (by linarith)
  have h2 := h.support hx2' (t := x₀) (by linarith)
  rw [Real.dist_eq] at hx
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc a x - a x₀ - (x - x₀) * (contact a x₀ + 1)
      ≤ (contact a x - contact a x₀) * (x - x₀) := by linarith
    _ ≤ |contact a x - contact a x₀| * |x - x₀| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ c * |x - x₀| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)

/-- For `x > 2` the derivative of `a` is one more than the maximizing argument. -/
theorem hasDerivAt (h : IsFinch a) {x : ℝ} (hx : 2 < x) :
    HasDerivAt a (contact a x + 1) x :=
  (h.hasDerivWithinAt hx.le).hasDerivAt (Ici_mem_nhds hx)

/-- The right derivative at every `y ≥ 1`. -/
lemma rightDeriv (h : IsFinch a) {y : ℝ} (hy : 1 ≤ y) :
    derivWithin a (Ici y) y = if y < 2 then 1 else contact a y + 1 := by
  refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Ici y y self_mem_Ici)
  split_ifs with h2
  · refine (hasDerivWithinAt_id y (Ici y)).congr_of_eventuallyEq ?_ (h.init y hy h2.le)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2)]
      with x hx hx2
    exact h.init x (hy.trans hx) (le_of_lt hx2)
  · exact (h.hasDerivWithinAt (not_lt.mp h2)).mono (Ici_subset_Ici.mpr (not_lt.mp h2))

lemma rightDeriv_support (h : IsFinch a) {y t : ℝ} (hy : 1 ≤ y) (ht : 1 ≤ t) :
    a y + derivWithin a (Ici y) y * (t - y) ≤ a t := by
  rw [h.rightDeriv hy]
  split_ifs with h2
  · rw [h.init y hy h2.le]; linarith [h.self_le ht]
  · exact h.support (not_lt.mp h2) ht

lemma one_le_rightDeriv (h : IsFinch a) {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ derivWithin a (Ici y) y := by
  rw [h.rightDeriv hy]
  split_ifs with h2
  · exact le_rfl
  · linarith [(h.contact_spec (not_lt.mp h2)).1]

lemma two_lt_contact (h : IsFinch a) {x : ℝ} (hx : 8 < x) : 2 < contact a x := by
  obtain ⟨h1, h2⟩ := h.contact_spec (x := x) (by linarith)
  have hge : 2 ≤ contact a x := by
    rw [← (h.piece_five_eight (by norm_num) (le_refl (8 : ℝ))).1]
    exact h.contact_monotoneOn (by norm_num [mem_Ici]) (by simp only [mem_Ici]; linarith) hx.le
  refine lt_of_le_of_ne hge fun e => ?_
  rw [← e, h.two] at h2
  obtain ⟨t, ht2, ht3, htx⟩ : ∃ t : ℝ, 2 < t ∧ t ≤ 3 ∧ 2 * t + 4 < x := by
    rcases le_total x 12 with h' | h'
    · exact ⟨x / 4, by linarith, by linarith, by linarith⟩
    · exact ⟨3, by norm_num, le_rfl, by linarith⟩
  have h3 := h.line_le (x := x) (y := t) (by linarith) (by linarith)
  rw [(h.piece_two_three ht2.le ht3).2] at h3
  nlinarith [mul_pos (sub_pos.mpr ht2) (sub_pos.mpr htx)]

/-- For `x > 8` the maximizing `y` satisfies `x = a y + (y + 1) a' y`. -/
lemma eq_of_contact (h : IsFinch a) {x : ℝ} (hx : 8 < x) :
    x = a (contact a x) + (contact a x + 1) * (contact a (contact a x) + 1) := by
  have hy := h.two_lt_contact hx
  obtain ⟨h1, h2⟩ := h.contact_spec (x := x) (by linarith)
  set y := contact a x
  have hd := h.hasDerivAt hy
  have hmax : IsLocalMax (fun t => (t + 1) * (x - a t)) y := by
    filter_upwards [Ioi_mem_nhds (by linarith : 1 < y)] with t ht
    rw [← h2]
    exact h.line_le (by linarith) (le_of_lt ht)
  have := hmax.hasDerivAt_eq_zero
    (((hasDerivAt_id y).add_const 1).mul (hd.const_sub x))
  simp only [id] at this
  linarith

/-- Finch's prescription from page 1, with `a'` read as the right derivative. For `x` in
`[3, 5)` or `[8, ∞)` exactly one `y ≥ 1` solves `(y + 1) a' y + a y = x`. -/
theorem existsUnique_prescription (h : IsFinch a) {x : ℝ} (hx : (3 ≤ x ∧ x < 5) ∨ 8 ≤ x) :
    ∃! y, 1 ≤ y ∧ (y + 1) * derivWithin a (Ici y) y + a y = x := by
  have hx2 : 2 ≤ x := by rcases hx with hx | hx <;> linarith [hx]
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases hx with ⟨h3, h5⟩ | h8
    · refine ⟨(x - 1) / 2, by linarith, ?_⟩
      rw [h.rightDeriv (by linarith), ite_eq_left (by linarith), h.init _ (by linarith) (by linarith)]
      ring
    · rcases h8.eq_or_lt with e | h8
      · refine ⟨2, by norm_num, ?_⟩
        rw [h.rightDeriv (by norm_num), ite_eq_right (by norm_num), h.two,
          (h.piece_two_three le_rfl (by norm_num)).1, ← e]
        norm_num
      · have hy := h.two_lt_contact h8
        refine ⟨contact a x, by linarith, ?_⟩
        rw [h.rightDeriv (by linarith), ite_eq_right (by linarith)]
        linarith [h.eq_of_contact h8]
  · rintro y z ⟨hy, ey⟩ ⟨hz, ez⟩
    have key : ∀ w, 1 ≤ w → (w + 1) * derivWithin a (Ici w) w + a w = x → contact a x = w :=
      fun w hw e => (h.of_support hx2 hw (by linarith [h.one_le_rightDeriv hw])
        (fun t ht => h.rightDeriv_support hw ht) (by linarith)).1
    rw [← key y hy ey, key z hz ez]

/-- The value given by Finch's prescription. -/
theorem eq_of_prescription (h : IsFinch a) {x y : ℝ} (hx : 2 ≤ x) (hy : 1 ≤ y)
    (hxy : (y + 1) * derivWithin a (Ici y) y + a y = x) : a x = (y + 1) * (x - a y) := by
  have := (h.of_support hx hy (by linarith [h.one_le_rightDeriv hy])
    (fun t ht => h.rightDeriv_support hy ht) (by linarith)).2
  rw [this, ← hxy]; ring

end IsFinch

end FinchContinuousMaximum
