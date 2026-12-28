import Conjectures.UlamZahorskiD1C2.Whitney
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# The main case: contact points and the Cantor set

Let `g` be differentiable on an open set `U` and neither convex nor concave on any open interval in
`U`. Near every contact point of `g` there are two further contact points with a common tangent
line, whose slope is close to the old slope (`exists_contact_pair`). Repeating this step gives a
Cantor set on which `g` satisfies Whitney's condition with second derivative zero
(`exists_whitney_of_nowhere`).

The pair of contact points is found without the least concave majorant. For slopes `m` slightly
below the old slope we look at the points where `g x - m * x` is maximal on a short interval. If
this point were unique for every such `m`, then `g` would be concave on some interval.
-/

open Set Filter Topology

namespace UlamZahorskiD1C2

/-- `y ∈ U` is a contact point of `g`: near `y`, inside `U`, the graph of `g` lies below an affine
function that agrees with `g` at `y`. -/
def Contact (g : ℝ → ℝ) (U : Set ℝ) (y : ℝ) : Prop :=
  ∃ m : ℝ, ∃ δ > 0, Ioo (y - δ) (y + δ) ⊆ U ∧ ∀ x ∈ Ioo (y - δ) (y + δ), g x ≤ g y + m * (x - y)

/-- `g` is neither convex nor concave on any nonempty open interval contained in `U`. -/
def NowhereConvexConcave (g : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ p q : ℝ, p < q → Ioo p q ⊆ U → ¬ ConvexOn ℝ (Ioo p q) g ∧ ¬ ConcaveOn ℝ (Ioo p q) g

/-- The slope of an affine function that touches `g` from above is the derivative. -/
lemma deriv_eq_of_touch {g : ℝ → ℝ} {y m δ : ℝ} (hδ : 0 < δ) (hg : DifferentiableAt ℝ g y)
    (h : ∀ x ∈ Ioo (y - δ) (y + δ), g x ≤ g y + m * (x - y)) : deriv g y = m := by
  have hmax : IsLocalMax (fun x => g x - m * (x - y)) y := by
    filter_upwards [Ioo_mem_nhds (by linarith : y - δ < y) (by linarith : y < y + δ)] with x hx
    have := h x hx
    rw [sub_self, mul_zero]
    linarith
  have hd := hg.hasDerivAt.fun_sub (((hasDerivAt_id y).sub_const y).const_mul m)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

lemma Contact.mem {g : ℝ → ℝ} {U : Set ℝ} {y : ℝ} (h : Contact g U y) : y ∈ U := by
  obtain ⟨m, δ, hδ, hU, -⟩ := h
  exact hU ⟨by linarith, by linarith⟩

/-- Contact points exist if `g` is continuous and not convex on some interval. -/
lemma exists_contact {g : ℝ → ℝ} {U : Set ℝ} {p q : ℝ} (hU : Ioo p q ⊆ U)
    (hg : ContinuousOn g (Ioo p q)) (hc : ¬ ConvexOn ℝ (Ioo p q) g) : ∃ y, Contact g U y := by
  by_contra hno
  refine hc (LinearOrder.convexOn_of_lt (convex_Ioo p q) fun x hx y hy hxy a b ha hb hab => ?_)
  by_contra hlt
  rw [not_le, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hlt
  have hsub : Icc x y ⊆ Ioo p q := fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
  have hL : 0 < y - x := sub_pos.2 hxy
  set s := (g y - g x) / (y - x) with hs
  have hsL : s * (y - x) = g y - g x := div_mul_cancel₀ _ hL.ne'
  obtain ⟨c, hcI, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxy.le)
    (f := fun t => g t - s * (t - x)) ((hg.mono hsub).sub (by fun_prop))
  have hz : a * x + b * y ∈ Icc x y := by
    obtain rfl : a = 1 - b := by linarith
    constructor <;> nlinarith
  have h1 : g (a * x + b * y) - s * (a * x + b * y - x) ≤ g c - s * (c - x) := hcmax hz
  have h2 : s * (a * x + b * y - x) = b * (g y - g x) := by
    rw [← hsL]
    obtain rfl : a = 1 - b := by linarith
    ring
  have h3 : g x < g c - s * (c - x) := by
    obtain rfl : a = 1 - b := by linarith
    linarith
  have hcx : x < c := lt_of_le_of_ne hcI.1 fun h => by
    rw [← h, sub_self, mul_zero, sub_zero] at h3
    exact lt_irrefl _ h3
  have hcy : c < y := lt_of_le_of_ne hcI.2 fun h => by
    rw [h, hsL] at h3
    linarith
  have m1 := min_le_left (c - x) (y - c)
  have m2 := min_le_right (c - x) (y - c)
  have hI : Ioo (c - min (c - x) (y - c)) (c + min (c - x) (y - c)) ⊆ Icc x y :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine hno ⟨c, s, min (c - x) (y - c), lt_min (by linarith) (by linarith),
    (hI.trans hsub).trans hU, fun t ht => ?_⟩
  have : g t - s * (t - x) ≤ g c - s * (c - x) := hcmax (hI ht)
  linarith

/-- `x` is a point of `[u, v]` where `g x - m * x` is maximal. -/
def Top (g : ℝ → ℝ) (u v m x : ℝ) : Prop :=
  x ∈ Icc u v ∧ ∀ w ∈ Icc u v, g w - m * w ≤ g x - m * x

/-- The set of slopes in `[m₁, m₂]` with a maximum point in a closed interval `[c, d]` is closed. -/
lemma isClosed_slopes {g : ℝ → ℝ} {u v c d m₁ m₂ : ℝ} (huv : u ≤ v) (hg : ContinuousOn g (Icc u v))
    (hcd : Icc c d ⊆ Icc u v) :
    IsClosed {m | m ∈ Icc m₁ m₂ ∧ ∃ x ∈ Icc c d, Top g u v m x} := by
  have hs : IsCompact (Icc m₁ m₂ ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hP : IsClosed (⋂ w : Icc u v, {z : ℝ × ℝ | z ∈ Icc m₁ m₂ ×ˢ Icc c d ∧
      g w - z.1 * w ≤ g z.2 - z.1 * z.2}) := by
    refine isClosed_iInter fun w => hs.isClosed.isClosed_le (by fun_prop) ?_
    exact (hg.comp continuousOn_snd fun z hz => hcd hz.2).sub (by fun_prop)
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hPc := hs.of_isClosed_subset hP fun z hz => (mem_iInter.1 hz ⟨u, hu⟩).1
  convert (hPc.image continuous_fst).isClosed using 1
  ext m
  constructor
  · rintro ⟨hm, x, hx, hT⟩
    exact ⟨(m, x), mem_iInter.2 fun w => ⟨⟨hm, hx⟩, hT.2 w w.2⟩, rfl⟩
  · rintro ⟨⟨m', x⟩, hz, rfl⟩
    have h := mem_iInter.1 hz
    have h1 := (h ⟨u, hu⟩).1
    exact ⟨h1.1, x, h1.2, hcd h1.2, fun w hw => (h ⟨w, hw⟩).2⟩

/-- If for all slopes `m` in an interval the function `g x - m * x` has no maximum at the ends of
`[u, v]`, and `g` is not concave on any subinterval, then for some such `m` the maximum is attained
at two different points. -/
lemma exists_two_tops {g : ℝ → ℝ} {u v s₁ s₂ : ℝ} (huv : u < v) (hs : s₁ < s₂)
    (hg : ContinuousOn g (Icc u v)) (hd : ∀ x ∈ Ioo u v, DifferentiableAt ℝ g x)
    (hconc : ∀ p q : ℝ, p < q → Ioo p q ⊆ Ioo u v → ¬ ConcaveOn ℝ (Ioo p q) g)
    (hu : ∀ m ∈ Ioo s₁ s₂, ¬ Top g u v m u) (hv : ∀ m ∈ Ioo s₁ s₂, ¬ Top g u v m v) :
    ∃ m ∈ Ioo s₁ s₂, ∃ a b : ℝ, a < b ∧ Top g u v m a ∧ Top g u v m b := by
  by_contra hno
  have uniq : ∀ m ∈ Ioo s₁ s₂, ∀ a b, Top g u v m a → Top g u v m b → a = b := by
    intro m hm a b ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd ⟨m, hm, a, b, h, ha, hb⟩ hno
    · exact h
    · exact absurd ⟨m, hm, b, a, h, hb, ha⟩ hno
  have ex : ∀ m, ∃ x, Top g u v m x := fun m => by
    obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 huv.le)
      (f := fun t => g t - m * t) (hg.sub (by fun_prop))
    exact ⟨c, hc, fun w hw => hmax hw⟩
  have int : ∀ m ∈ Ioo s₁ s₂, ∀ x, Top g u v m x → x ∈ Ioo u v := fun m hm x hx =>
    ⟨lt_of_le_of_ne hx.1.1 fun h => hu m hm (h ▸ hx),
      lt_of_le_of_ne hx.1.2 fun h => hv m hm (h ▸ hx)⟩
  have slope : ∀ m ∈ Ioo s₁ s₂, ∀ x, Top g u v m x → deriv g x = m := by
    intro m hm x hx
    have hxI := int m hm x hx
    have m1 := min_le_left (x - u) (v - x)
    have m2 := min_le_right (x - u) (v - x)
    refine deriv_eq_of_touch (δ := min (x - u) (v - x))
      (lt_min (by linarith [hxI.1]) (by linarith [hxI.2])) (hd x hxI) fun t ht => ?_
    have := hx.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  obtain ⟨m₁, hm₁, hm₁s⟩ := exists_between hs
  obtain ⟨m₂, hm₂, hm₂s⟩ := exists_between hm₁s
  have hsub : Icc m₁ m₂ ⊆ Ioo s₁ s₂ := fun m hm => ⟨hm₁.trans_le hm.1, hm.2.trans_lt hm₂s⟩
  have M₁ : m₁ ∈ Icc m₁ m₂ := ⟨le_rfl, hm₂.le⟩
  have M₂ : m₂ ∈ Icc m₁ m₂ := ⟨hm₂.le, le_rfl⟩
  obtain ⟨x₁, h₁⟩ := ex m₁
  obtain ⟨x₂, h₂⟩ := ex m₂
  have hne : x₂ ≠ x₁ := fun h => hm₂.ne (by
    rw [← slope m₁ (hsub M₁) x₁ h₁, ← slope m₂ (hsub M₂) x₂ h₂, h])
  have hlt : x₂ < x₁ := by
    refine lt_of_le_of_ne ?_ hne
    have e1 := h₁.2 x₂ h₂.1
    have e2 := h₂.2 x₁ h₁.1
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have I₁ := int m₁ (hsub M₁) x₁ h₁
  have I₂ := int m₂ (hsub M₂) x₂ h₂
  -- every point between the two maximum points is itself a maximum point
  have all : ∀ z ∈ Ioo x₂ x₁, ∃ m, Top g u v m z := by
    intro z hz
    have hz' : z ∈ Icc u v := ⟨(I₂.1.trans hz.1).le, (hz.2.trans I₁.2).le⟩
    obtain ⟨m, hm, ⟨-, a, ha, hTa⟩, ⟨-, b, hb, hTb⟩⟩ :=
      isPreconnected_closed_iff.1 (isPreconnected_Icc (a := m₁) (b := m₂)) _ _
        (isClosed_slopes (m₁ := m₁) (m₂ := m₂) huv.le hg (Icc_subset_Icc le_rfl hz'.2 :
          Icc u z ⊆ Icc u v))
        (isClosed_slopes (m₁ := m₁) (m₂ := m₂) huv.le hg (Icc_subset_Icc hz'.1 le_rfl :
          Icc z v ⊆ Icc u v))
        (fun m hm => by
          obtain ⟨x, hx⟩ := ex m
          rcases le_total x z with h | h
          · exact Or.inl ⟨hm, x, ⟨hx.1.1, h⟩, hx⟩
          · exact Or.inr ⟨hm, x, ⟨h, hx.1.2⟩, hx⟩)
        ⟨m₂, M₂, M₂, x₂, ⟨I₂.1.le, hz.1.le⟩, h₂⟩ ⟨m₁, M₁, M₁, x₁, ⟨hz.2.le, I₁.2.le⟩, h₁⟩
    have hab := uniq m (hsub hm) a b hTa hTb
    have : a = z := le_antisymm ha.2 (hab ▸ hb.1)
    exact ⟨m, this ▸ hTa⟩
  refine hconc x₂ x₁ hlt (fun z hz => ⟨I₂.1.trans hz.1, hz.2.trans I₁.2⟩)
    ⟨convex_Ioo _ _, fun a ha b hb s t hs ht hst => ?_⟩
  obtain ⟨m, hm⟩ := all _ (convex_Ioo x₂ x₁ ha hb hs ht hst)
  have e1 := hm.2 a ⟨(I₂.1.trans ha.1).le, (ha.2.trans I₁.2).le⟩
  have e2 := hm.2 b ⟨(I₂.1.trans hb.1).le, (hb.2.trans I₁.2).le⟩
  simp only [smul_eq_mul] at *
  obtain rfl : s = 1 - t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left e1 hs, mul_le_mul_of_nonneg_left e2 ht]

/-- The lemma of Section 3: near a contact point there are two contact points with a common tangent
line, whose slope is close to the old slope. -/
theorem exists_contact_pair {g : ℝ → ℝ} {U : Set ℝ} (hd : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hn : NowhereConvexConcave g U) {y : ℝ} (hy : Contact g U y) {η : ℝ} (hη : 0 < η) :
    ∃ y₀ y₁ : ℝ, y₀ < y₁ ∧ y₀ ∈ Ioo (y - η) (y + η) ∧ y₁ ∈ Ioo (y - η) (y + η) ∧
      Contact g U y₀ ∧ Contact g U y₁ ∧ deriv g y₀ = deriv g y₁ ∧
      g y₁ - g y₀ = deriv g y₀ * (y₁ - y₀) ∧ |deriv g y₀ - deriv g y| < η := by
  have hyU := hy.mem
  obtain ⟨m₀, δ₀, hδ₀, hU₀, hle₀⟩ := hy
  have hm₀ : deriv g y = m₀ := deriv_eq_of_touch hδ₀ (hd y hyU) hle₀
  obtain ⟨δ, hδ, hδη, hδδ⟩ : ∃ δ > 0, δ ≤ η ∧ δ ≤ δ₀ :=
    ⟨min η δ₀, lt_min hη hδ₀, min_le_left _ _, min_le_right _ _⟩
  have hsub : Ioo (y - δ) (y + δ) ⊆ Ioo (y - δ₀) (y + δ₀) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hle := fun x hx => hle₀ x (hsub hx)
  have hU := hsub.trans hU₀
  clear hle₀ hU₀ hδδ hsub hδ₀
  by_cases hz : ∃ z ∈ Ioo y (y + δ), g z = g y + m₀ * (z - y)
  · -- a second point on the same tangent line
    obtain ⟨z, hz, hgz⟩ := hz
    have m1 := min_le_left (z - y) (y + δ - z)
    have m2 := min_le_right (z - y) (y + δ - z)
    have hpos : 0 < min (z - y) (y + δ - z) :=
      lt_min (by linarith [hz.1]) (by linarith [hz.2])
    have hI : Ioo (z - min (z - y) (y + δ - z)) (z + min (z - y) (y + δ - z)) ⊆
        Ioo (y - δ) (y + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle' : ∀ x ∈ Ioo (z - min (z - y) (y + δ - z)) (z + min (z - y) (y + δ - z)),
        g x ≤ g z + m₀ * (x - z) := fun x hx => by
      have := hle x (hI hx)
      rw [hgz]
      linarith
    have hzU : z ∈ U := hU ⟨by linarith [hz.1], hz.2⟩
    have hmz : deriv g z = m₀ := deriv_eq_of_touch hpos (hd z hzU) hle'
    refine ⟨y, z, hz.1, ⟨by linarith, by linarith⟩, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      ⟨m₀, δ, hδ, hU, hle⟩, ⟨m₀, _, hpos, hI.trans hU, hle'⟩, by rw [hm₀, hmz], ?_, by simpa⟩
    rw [hm₀, hgz]
    ring
  · set v := y + δ / 2 with hv
    have hyv : y < v := by linarith
    have hvI : v ∈ Ioo y (y + δ) := ⟨hyv, by linarith⟩
    have hgv : g v < g y + m₀ * (v - y) := lt_of_le_of_ne (hle v ⟨by linarith, hvI.2⟩)
      fun h => hz ⟨v, hvI, h⟩
    have hJ : Icc y v ⊆ Ioo (y - δ) (y + δ) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    set κ := g y + m₀ * (v - y) - g v with hκ
    have hκ0 : 0 < κ := by linarith
    have hr : 0 < v - y := by linarith
    have hs : m₀ - min η (κ / (v - y)) < m₀ := by
      have : 0 < min η (κ / (v - y)) := lt_min hη (div_pos hκ0 hr)
      linarith
    have hTy : ∀ m ∈ Ioo (m₀ - min η (κ / (v - y))) m₀, ¬ Top g y v m y := by
      -- the derivative at `y` is larger than `m`
      intro m hm hT
      have hc : 0 < (m₀ - m) / 2 := by linarith [hm.2]
      have hb := (hasDerivAt_iff_isLittleO.1 (hd y hyU).hasDerivAt).bound hc
      obtain ⟨ρ, hρ, H⟩ := Metric.eventually_nhds_iff.1 hb
      set t := min (ρ / 2) (v - y) with ht
      have ht0 : 0 < t := lt_min (by linarith) hr
      have ht1 : t ≤ ρ / 2 := min_le_left _ _
      have ht2 : t ≤ v - y := min_le_right _ _
      have h1 := H (y := y + t) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]; linarith)
      have h2 := hT.2 (y + t) ⟨by linarith, by linarith⟩
      rw [hm₀, add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht0] at h1
      have h3 := (abs_le.1 h1).1
      nlinarith [mul_pos hc ht0]
    have hTv : ∀ m ∈ Ioo (m₀ - min η (κ / (v - y))) m₀, ¬ Top g y v m v := by
      intro m hm hT
      have h1 := hT.2 y ⟨le_rfl, hyv.le⟩
      have h2 : m₀ - m < κ / (v - y) := by
        linarith [hm.1, min_le_right η (κ / (v - y))]
      rw [lt_div_iff₀ hr] at h2
      linarith
    obtain ⟨m, hm, a, b, hab, ha, hb⟩ := exists_two_tops hyv hs
      (fun x hx => (hd x (hU (hJ hx))).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hU (hJ (Ioo_subset_Icc_self hx))))
      (fun p q hpq hI => (hn p q hpq fun x hx => hU (hJ (Ioo_subset_Icc_self (hI hx)))).2)
      hTy hTv
    have mη : m₀ - η < m := by linarith [hm.1, min_le_left η (κ / (v - y))]
    -- interior maximum points are contact points with slope `m`
    have contact : ∀ x, Top g y v m x → x ∈ Ioo y v ∧ Contact g U x ∧ deriv g x = m := by
      intro x hx
      have hxI : x ∈ Ioo y v := ⟨lt_of_le_of_ne hx.1.1 fun h => hTy m hm (h ▸ hx),
        lt_of_le_of_ne hx.1.2 fun h => hTv m hm (h ▸ hx)⟩
      have m1 := min_le_left (x - y) (v - x)
      have m2 := min_le_right (x - y) (v - x)
      have hpos : 0 < min (x - y) (v - x) := lt_min (by linarith [hxI.1]) (by linarith [hxI.2])
      have hI : Ioo (x - min (x - y) (v - x)) (x + min (x - y) (v - x)) ⊆ Icc y v :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hle' : ∀ t ∈ Ioo (x - min (x - y) (v - x)) (x + min (x - y) (v - x)),
          g t ≤ g x + m * (t - x) := fun t ht => by
        have := hx.2 t (hI ht)
        linarith
      exact ⟨hxI, ⟨m, _, hpos, (hI.trans hJ).trans hU, hle'⟩,
        deriv_eq_of_touch hpos (hd x (hU (hJ hx.1))) hle'⟩
    obtain ⟨ha1, ha2, ha3⟩ := contact a ha
    obtain ⟨hb1, hb2, hb3⟩ := contact b hb
    refine ⟨a, b, hab, ⟨by linarith [ha1.1], by linarith [ha1.2]⟩,
      ⟨by linarith [hb1.1], by linarith [hb1.2]⟩, ha2, hb2, by rw [ha3, hb3], ?_, ?_⟩
    · have h1 := ha.2 b hb.1
      have h2 := hb.2 a ha.1
      rw [ha3]
      linarith
    · rw [ha3, hm₀, abs_lt]
      exact ⟨by linarith, by linarith [hm.2]⟩

/-! ### The Cantor scheme -/

/-- A node of the Cantor scheme: a contact point `y`, a closed ball of radius `r` around it inside
`U`, and a bound `e` for the change of the slope in all later steps. -/
structure Node (g : ℝ → ℝ) (U : Set ℝ) where
  /-- the contact point -/
  y : ℝ
  /-- the radius of the interval -/
  r : ℝ
  /-- the slope tolerance -/
  e : ℝ
  r_pos : 0 < r
  e_pos : 0 < e
  contact : Contact g U y
  subset : Metric.closedBall y r ⊆ U

/-- The conditions (2) and (3) on the two children `c false`, `c true` of a node `ν`, where `E` is
the small factor of the current level. -/
structure Children (g : ℝ → ℝ) (U : Set ℝ) (E : ℝ) (ν : Node g U) (c : Bool → Node g U) :
    Prop where
  ne : (c false).y ≠ (c true).y
  slope_eq : deriv g (c false).y = deriv g (c true).y
  chord : g (c true).y - g (c false).y = deriv g (c true).y * ((c true).y - (c false).y)
  slope : ∀ i, |deriv g (c i).y - deriv g ν.y| ≤ ν.e / 2
  e_half : ∀ i, (c i).e ≤ ν.e / 2
  e_le : ∀ i, (c i).e ≤ E * |(c true).y - (c false).y|
  y_near : ∀ i, |(c i).y - ν.y| ≤ ν.r / 2
  r_half : ∀ i, (c i).r ≤ ν.r / 2
  r_le : ∀ i, (c i).r ≤ |(c true).y - (c false).y| / 4
  r_slope : ∀ i, |deriv g (c i).y| * (c i).r ≤ E * |(c true).y - (c false).y| ^ 2
  value : ∀ i, ∀ x, |x - (c i).y| ≤ (c i).r →
    |g x - g (c i).y| ≤ E * |(c true).y - (c false).y| ^ 2

/-- Every node has children. -/
lemma exists_children {g : ℝ → ℝ} {U : Set ℝ} (hd : ∀ x ∈ U, DifferentiableAt ℝ g x)
    (hn : NowhereConvexConcave g U) {E : ℝ} (hE : 0 < E) (ν : Node g U) :
    ∃ c, Children g U E ν c := by
  have hr := ν.r_pos
  have he := ν.e_pos
  obtain ⟨y₀, y₁, hlt, h₀, h₁, c₀, c₁, hs, hch, hm⟩ :=
    exists_contact_pair hd hn ν.contact (lt_min (half_pos hr) (half_pos he))
  have m1 := min_le_left (ν.r / 2) (ν.e / 2)
  have m2 := min_le_right (ν.r / 2) (ν.e / 2)
  have hpos : 0 < y₁ - y₀ := sub_pos.2 hlt
  -- a child with a given contact point
  have child : ∀ z, Contact g U z → |z - ν.y| ≤ ν.r / 2 → ∃ μ : Node g U, μ.y = z ∧
      μ.e ≤ ν.e / 2 ∧ μ.e ≤ E * (y₁ - y₀) ∧ μ.r ≤ ν.r / 2 ∧ μ.r ≤ (y₁ - y₀) / 4 ∧
      |deriv g z| * μ.r ≤ E * (y₁ - y₀) ^ 2 ∧
      ∀ x, |x - z| ≤ μ.r → |g x - g z| ≤ E * (y₁ - y₀) ^ 2 := by
    intro z hz hzν
    have hB : 0 < E * (y₁ - y₀) ^ 2 := by positivity
    obtain ⟨ρ, hρ, H⟩ := Metric.continuousAt_iff.1 (hd z hz.mem).continuousAt _ hB
    obtain ⟨r, hr0, r1, r2, r3, r4⟩ : ∃ r > 0, r ≤ ν.r / 2 ∧ r ≤ (y₁ - y₀) / 4 ∧ r ≤ ρ / 2 ∧
        r ≤ E * (y₁ - y₀) ^ 2 / (1 + |deriv g z|) :=
      ⟨min (min (ν.r / 2) ((y₁ - y₀) / 4)) (min (ρ / 2) (E * (y₁ - y₀) ^ 2 / (1 + |deriv g z|))),
        by positivity, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    refine ⟨⟨z, r, min (ν.e / 2) (E * (y₁ - y₀)), hr0, by positivity, hz, fun x hx =>
      ν.subset ?_⟩, rfl, min_le_left _ _, min_le_right _ _, r1, r2, ?_, fun x hx => ?_⟩
    · rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
      linarith [abs_sub_le x z ν.y]
    · rw [le_div_iff₀ (by positivity)] at r4
      dsimp only
      linarith
    · have := H (x := x) (by rw [Real.dist_eq]; dsimp only at hx; linarith)
      rw [Real.dist_eq] at this
      exact this.le
  have n₀ : |y₀ - ν.y| ≤ ν.r / 2 := abs_le.2 ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have n₁ : |y₁ - ν.y| ≤ ν.r / 2 := abs_le.2 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  obtain ⟨μ₀, a1, a2, a3, a4, a5, a6, a7⟩ := child y₀ c₀ n₀
  obtain ⟨μ₁, b1, b2, b3, b4, b5, b6, b7⟩ := child y₁ c₁ n₁
  subst a1 b1
  have habs : |μ₁.y - μ₀.y| = μ₁.y - μ₀.y := abs_of_pos hpos
  refine ⟨fun i => cond i μ₁ μ₀, ?_⟩
  constructor <;> simp only [Bool.cond_true, Bool.cond_false, Bool.forall_bool, habs]
  · exact hlt.ne
  · exact hs
  · rw [← hs]; exact hch
  · rw [← hs]; exact ⟨hm.le.trans m2, hm.le.trans m2⟩
  · exact ⟨a2, b2⟩
  · exact ⟨a3, b3⟩
  · exact ⟨n₀, n₁⟩
  · exact ⟨a4, b4⟩
  · exact ⟨a5, b5⟩
  · exact ⟨a6, b6⟩
  · exact ⟨a7, b7⟩

/-- The estimate of Section 4 for two points in the two children of a node. It is symmetric in the
two points. -/
lemma pair_estimate {g : ℝ → ℝ} {m E d y y' x x' c c' r r' : ℝ} (hd : 0 < d) (hE : 0 ≤ E)
    (hyy : |y' - y| = d) (hch : g y' - g y = m * (y' - y)) (hx : |x - y| ≤ r) (hx' : |x' - y'| ≤ r')
    (hr : r ≤ d / 4) (hr' : r' ≤ d / 4) (hm : |m| * r ≤ E * d ^ 2) (hm' : |m| * r' ≤ E * d ^ 2)
    (hv : |g x - g y| ≤ E * d ^ 2) (hv' : |g x' - g y'| ≤ E * d ^ 2)
    (hc : |c - m| ≤ E * d) (hc' : |c' - m| ≤ E * d) :
    d / 2 ≤ |x' - x| ∧ |g x' - g x - c * (x' - x)| ≤ 22 * E * (x' - x) ^ 2 ∧
      |c' - c| ≤ 22 * E * |x' - x| := by
  have h1 : |(x' - x) - (y' - y)| ≤ r + r' := by
    rw [show (x' - x) - (y' - y) = (x' - y') - (x - y) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have h2 : d / 2 ≤ |x' - x| := by
    have := abs_sub_abs_le_abs_sub (y' - y) (x' - x)
    rw [abs_sub_comm (y' - y)] at this
    linarith
  have h3 : |x' - x| ≤ 3 / 2 * d := by
    have := abs_sub_abs_le_abs_sub (x' - x) (y' - y)
    linarith
  have hsq : (d / 2) ^ 2 ≤ (x' - x) ^ 2 := by
    rw [← sq_abs (x' - x)]
    gcongr
  refine ⟨h2, ?_, ?_⟩
  · have e : g x' - g x - c * (x' - x) = (g x' - g y') - (g x - g y)
        - m * ((x' - x) - (y' - y)) - (c - m) * (x' - x) := by linear_combination hch
    have h4 : |m * ((x' - x) - (y' - y))| ≤ 2 * (E * d ^ 2) := by
      rw [abs_mul]
      calc |m| * |(x' - x) - (y' - y)| ≤ |m| * (r + r') := by gcongr
        _ ≤ _ := by linarith
    have h5 : |(c - m) * (x' - x)| ≤ 3 / 2 * (E * d ^ 2) := by
      rw [abs_mul]
      calc |c - m| * |x' - x| ≤ (E * d) * (3 / 2 * d) := by gcongr
        _ = _ := by ring
    have h6 : |g x' - g x - c * (x' - x)| ≤ 11 / 2 * (E * d ^ 2) := by
      rw [e]
      refine (abs_sub _ _).trans ?_
      have := abs_sub ((g x' - g y') - (g x - g y)) (m * ((x' - x) - (y' - y)))
      have := abs_sub (g x' - g y') (g x - g y)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hE]
  · have h7 : |c' - c| ≤ 2 * (E * d) := by
      rw [show c' - c = (c' - m) - (c - m) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have := mul_le_mul_of_nonneg_left h2 hE
    nlinarith [mul_nonneg hE (abs_nonneg (x' - x))]

section scheme

variable {g : ℝ → ℝ} {U : Set ℝ}

/-- The node at level `n` on the branch `α`. -/
def branch (C : ℕ → Node g U → Bool → Node g U) (ν : Node g U) (α : ℕ → Bool) : ℕ → Node g U
  | 0 => ν
  | n + 1 => C n (branch C ν α n) (α n)

variable (C : ℕ → Node g U → Bool → Node g U) (ν : Node g U)

/-- The node at level `n` depends only on the first `n` letters. -/
lemma branch_congr {α β : ℕ → Bool} {n : ℕ} (h : ∀ k < n, α k = β k) :
    branch C ν α n = branch C ν β n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [branch, branch, ih fun k hk => h k (hk.trans n.lt_succ_self), h n n.lt_succ_self]

/-- There are finitely many nodes at each level. -/
lemma finite_level (n : ℕ) : (range fun α => branch C ν α n).Finite := by
  induction n with
  | zero => exact (finite_singleton ν).subset (range_subset_iff.2 fun _ => rfl)
  | succ n ih =>
    refine (Set.Finite.image2 (C n) ih (finite_univ (α := Bool))).subset ?_
    rintro _ ⟨α, rfl⟩
    exact ⟨_, ⟨α, rfl⟩, α n, mem_univ _, rfl⟩

/-- The distances between the two children have a positive lower bound on the first `N` levels. -/
lemma exists_lower_bound (hC : ∀ n μ, (C n μ false).y ≠ (C n μ true).y) (N : ℕ) :
    ∃ δ > 0, ∀ n < N, ∀ α,
      δ ≤ |(C n (branch C ν α n) true).y - (C n (branch C ν α n) false).y| := by
  induction N with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ N ih =>
    obtain ⟨δ, hδ, H⟩ := ih
    obtain ⟨μ, -, hμ⟩ := exists_min_image _ (fun μ => |(C N μ true).y - (C N μ false).y|)
      (finite_level C ν N) (range_nonempty _)
    refine ⟨min δ |(C N μ true).y - (C N μ false).y|,
      lt_min hδ (abs_pos.2 (sub_ne_zero.2 (hC N μ).symm)), fun n hn α => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
    · exact (min_le_left _ _).trans (H n h α)
    · exact (min_le_right _ _).trans (hμ _ ⟨α, rfl⟩)

end scheme

/-- An injective image of the Cantor space is uncountable, by Cantor's diagonal argument. -/
lemma not_countable_range {x : (ℕ → Bool) → ℝ} (hinj : Function.Injective x) :
    ¬ (range x).Countable := by
  intro h
  have : Countable (ℕ → Bool) := by
    have := h.to_subtype
    exact (rangeFactorization_injective.2 hinj).countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun n => !(f n n)
  have := congrFun hn n
  simp at this

/-- Decreasing closed balls in the line have a common point. -/
lemma exists_mem_balls (z r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (h : ∀ n, |z (n + 1) - z n| + r (n + 1) ≤ r n) : ∃ x, ∀ n, |x - z n| ≤ r n := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Metric.closedBall (z n) (r n))
    (fun n x hx => by
      rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
      linarith [abs_sub_le x (z (n + 1)) (z n), h n])
    (fun n => ⟨z n, Metric.mem_closedBall_self (hr n)⟩) (isCompact_closedBall _ _)
    (fun n => Metric.isClosed_closedBall)
  exact ⟨x, fun n => by simpa [Real.dist_eq] using mem_iInter.1 hx n⟩

/-- Sections 3 and 4: if `g` is differentiable on the nonempty open set `U` and neither convex nor
concave on any open interval in `U`, then there are an uncountable compact set `K ⊆ U` and a
function `c` such that `(g, c, 0)` satisfies Whitney's condition on `K`. -/
theorem exists_whitney_of_nowhere {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ g x) (hn : NowhereConvexConcave g U) :
    ∃ K ⊆ U, IsCompact K ∧ ¬ K.Countable ∧ ∃ c : ℝ → ℝ, WhitneyCondition K g c fun _ => 0 := by
  -- the root
  obtain ⟨u, hu⟩ := hne
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU u hu
  rw [Real.ball_eq_Ioo] at hρU
  obtain ⟨y, hy⟩ := exists_contact hρU
    (fun x hx => (hd x (hρU hx)).continuousAt.continuousWithinAt)
    (hn _ _ (by linarith) hρU).1
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy.mem)
  let ν : Node g U := ⟨y, r, 1, hr, one_pos, hy, hrU⟩
  -- the scheme
  have hE : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose C hC using fun n (μ : Node g U) => exists_children hd hn (hE n) μ
  set B := branch C ν with hB
  have hB1 : ∀ α n, B α (n + 1) = C n (B α n) (α n) := fun _ _ => rfl
  have hx : ∀ α, ∃ x, ∀ n, |x - (B α n).y| ≤ (B α n).r := fun α =>
    exists_mem_balls _ _ (fun n => (B α n).r_pos.le) fun n => by
      rw [hB1]
      linarith [(hC n (B α n)).y_near (α n), (hC n (B α n)).r_half (α n)]
  have hc : ∀ α, ∃ c, ∀ n, |c - deriv g (B α n).y| ≤ (B α n).e := fun α =>
    exists_mem_balls _ _ (fun n => (B α n).e_pos.le) fun n => by
      rw [hB1]
      linarith [(hC n (B α n)).slope (α n), (hC n (B α n)).e_half (α n)]
  choose x hx using hx
  choose c hc using hc
  have hrad : ∀ α n, (B α n).r ≤ (1 / 2) ^ n * r := by
    intro α n
    induction n with
    | zero => simp [hB, branch, ν]
    | succ n ih =>
      rw [hB1, pow_succ]
      linarith [(hC n (B α n)).r_half (α n)]
  -- two different branches separate at some level
  have hsep : ∀ α β, α ≠ β → ∃ n, B α n = B β n ∧
      |(C n (B α n) true).y - (C n (B α n) false).y| / 2 ≤ |x β - x α| ∧
      |g (x β) - g (x α) - c α * (x β - x α)| ≤ 22 * (1 / 2) ^ n * (x β - x α) ^ 2 ∧
      |c β - c α| ≤ 22 * (1 / 2) ^ n * |x β - x α| := by
    intro α β hαβ
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hαβ
    classical
    have hex : ∃ k, α k ≠ β k := ⟨k, hk⟩
    set n := Nat.find hex with hndef
    have hn1 : α n ≠ β n := Nat.find_spec hex
    have hn2 : B α n = B β n := branch_congr C ν fun k hk => by
      by_contra h
      exact Nat.find_min hex hk h
    refine ⟨n, hn2, ?_⟩
    have H := hC n (B α n)
    have xa := hx α (n + 1)
    have xb := hx β (n + 1)
    have ca := (hc α (n + 1))
    have cb := (hc β (n + 1))
    rw [hB1] at xa xb ca cb
    rw [← hn2] at xb cb
    have hd0 : 0 < |(C n (B α n) true).y - (C n (B α n) false).y| :=
      abs_pos.2 (sub_ne_zero.2 H.ne.symm)
    have ca' := ca.trans (H.e_le (α n))
    have cb' := cb.trans (H.e_le (β n))
    have ra := H.r_slope (α n)
    have rb := H.r_slope (β n)
    have va := H.value (α n) _ xa
    have vb := H.value (β n) _ xb
    have la := H.r_le (α n)
    have lb := H.r_le (β n)
    cases ha : α n <;> cases hb : β n
    · exact absurd (ha.trans hb.symm) hn1
    · simp only [ha, hb] at *
      rw [H.slope_eq] at ca' ra
      exact pair_estimate hd0 (hE n).le rfl H.chord xa xb la lb ra rb va vb ca' cb'
    · simp only [ha, hb] at *
      rw [H.slope_eq] at cb' rb
      exact pair_estimate hd0 (hE n).le (abs_sub_comm _ _) (by linarith [H.chord]) xa xb la lb ra
        rb va vb ca' cb'
    · exact absurd (ha.trans hb.symm) hn1
  have hinj : Function.Injective x := by
    intro α β h
    by_contra hαβ
    obtain ⟨n, -, h1, -⟩ := hsep α β hαβ
    have h2 : 0 < |(C n (B α n) true).y - (C n (B α n) false).y| :=
      abs_pos.2 (sub_ne_zero.2 (hC n (B α n)).ne.symm)
    rw [h, sub_self, abs_zero] at h1
    linarith
  have hcont : Continuous x := by
    rw [continuous_iff_continuousAt]
    intro α
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * r) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [lt_div_iff₀ (by positivity)] at hn
    have hev : ∀ᶠ β in 𝓝 α, ∀ k ∈ Finset.range n, β k = α k :=
      (Finset.eventually_all _).2 fun k _ =>
        (continuous_apply k).continuousAt.eventually
          ((isOpen_discrete {α k}).mem_nhds (mem_singleton _))
    filter_upwards [hev] with β hβ
    have h1 : B β n = B α n := branch_congr C ν fun k hk => hβ k (Finset.mem_range.2 hk)
    have h2 := hx β n
    have h3 := hx α n
    rw [h1] at h2
    rw [abs_sub_comm] at h3
    rw [Real.dist_eq]
    linarith [abs_sub_le (x β) (B α n).y (x α), hrad α n]
  refine ⟨range x, ?_, isCompact_range hcont, fun h => ?_, Function.extend x c 0, ?_⟩
  · rintro _ ⟨α, rfl⟩
    have h0 : |x α - ν.y| ≤ ν.r := hx α 0
    exact ν.subset (by rwa [Metric.mem_closedBall, Real.dist_eq])
  · exact not_countable_range hinj h
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 22 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨δ, hδ, H⟩ := exists_lower_bound C ν (fun n μ => (hC n μ).ne) N
    refine ⟨δ / 2, by positivity, ?_⟩
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hαβ
    rw [hinj.extend_apply, hinj.extend_apply]
    rcases eq_or_ne α β with rfl | hne
    · simp
    obtain ⟨n, -, h1, h2, h3⟩ := hsep α β hne
    have hNn : N ≤ n := by
      by_contra hlt
      have := H n (not_le.1 hlt) α
      linarith
    have hε' : 22 * (1 / 2 : ℝ) ^ n ≤ ε := by
      have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) hNn
      linarith
    simp only [zero_div, zero_mul, sub_zero]
    exact ⟨h2.trans (by gcongr), h3.trans (by gcongr)⟩

end UlamZahorskiD1C2
