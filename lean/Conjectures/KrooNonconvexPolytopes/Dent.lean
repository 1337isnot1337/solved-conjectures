import Mathlib.Analysis.Convex.Intrinsic
import Conjectures.KrooNonconvexPolytopes.Basic

/-!
# The box with a dent

The set `K = {x | ‖x'‖ ≤ 3 / 2, |x₁| ≤ 1 + m (‖x'‖ - 1)₊}` of Section 1 of the written proof, with
`m = 1 / (4 (d - 1))` and the maximum norm. It is a star-like polytope that is not convex, and
`{x | x₁ = 1, ‖x'‖ ≤ 1}` is one of its inner facets.

The dimension is written `d = k + 2`, so `x' ∈ ℝ ^ (k + 1)` and `m = 1 / (4 (k + 1))`.
-/

open Set Filter Topology Bornology

namespace KrooNonconvexPolytopes

variable {k : ℕ}

/-- The slope `m = 1 / (4 (d - 1))` for `d = k + 2`. -/
noncomputable def slope (k : ℕ) : ℝ := 1 / (4 * (k + 1))

lemma slope_pos (k : ℕ) : 0 < slope k := by unfold slope; positivity

lemma slope_le (k : ℕ) : slope k ≤ 1 / 4 := by
  unfold slope
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma slope_mul (k : ℕ) : slope k * (k + 1) = 1 / 4 := by
  unfold slope; field_simp

/-- The profile `φ(r) = 1 + m (r - 1)₊`. -/
noncomputable def profile (k : ℕ) (r : ℝ) : ℝ := 1 + slope k * max (r - 1) 0

/-- The box with a dent. -/
def dentBox (k : ℕ) : Set (Fin (k + 2) → ℝ) :=
  {x | ‖Fin.tail x‖ ≤ 3 / 2 ∧ |x 0| ≤ profile k ‖Fin.tail x‖}

/-- The bottom of the dent. -/
def dentFacet (k : ℕ) : Set (Fin (k + 2) → ℝ) := {x | x 0 = 1 ∧ ‖Fin.tail x‖ ≤ 1}

/-- The point `e₁`, the centre of the facet. -/
def centre (k : ℕ) : Fin (k + 2) → ℝ := Fin.cons 1 0

lemma profile_of_le {r : ℝ} (h : r ≤ 1) : profile k r = 1 := by
  rw [profile, max_eq_right (by linarith)]; ring

lemma profile_of_ge {r : ℝ} (h : 1 ≤ r) : profile k r = 1 + slope k * (r - 1) := by
  rw [profile, max_eq_left (by linarith)]

lemma one_le_profile (r : ℝ) : 1 ≤ profile k r := by
  rw [profile]
  have := mul_nonneg (slope_pos k).le (le_max_right (r - 1) 0)
  linarith

lemma continuous_tail : Continuous fun x : Fin (k + 2) → ℝ ↦ Fin.tail x :=
  continuous_pi fun i ↦ continuous_apply i.succ

lemma continuous_profile : Continuous (profile k) := by unfold profile; fun_prop

lemma continuous_cons (c : ℝ) : Continuous fun y : Fin (k + 1) → ℝ ↦
    (Fin.cons c y : Fin (k + 2) → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using continuous_const
  · simpa using continuous_apply j

lemma continuous_smul_const (y : Fin (k + 1) → ℝ) : Continuous fun c : ℝ ↦ c • y :=
  continuous_id.smul continuous_const

lemma cons_tail {x : Fin (k + 2) → ℝ} {c : ℝ} (h : x 0 = c) : Fin.cons c (Fin.tail x) = x := by
  rw [← h]; exact Fin.cons_self_tail x

/-- A coordinate at which the maximum norm is attained. -/
lemma exists_norm_le (y : Fin (k + 1) → ℝ) : ∃ i, ‖y‖ ≤ |y i| := by
  by_contra! h
  have h0 : 0 < ‖y‖ := (abs_nonneg _).trans_lt (h 0)
  exact lt_irrefl _ ((pi_norm_lt_iff h0).2 h)

lemma isClosed_dentBox : IsClosed (dentBox k) :=
  (isClosed_le continuous_tail.norm continuous_const).inter
    (isClosed_le (continuous_apply 0).abs (continuous_profile.comp continuous_tail.norm))

lemma profile_le {r : ℝ} (h : r ≤ 3 / 2) : profile k r ≤ 1 + slope k / 2 := by
  have h0 : max (r - 1) 0 ≤ 1 / 2 := max_le (by linarith) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left h0 (slope_pos k).le
  rw [profile]; linarith

lemma isBounded_dentBox : IsBounded (dentBox k) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin (k + 2) → ℝ)) (r := 3 / 2)).subset
    fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  refine Fin.cases ?_ fun j ↦ ?_
  · rw [Real.norm_eq_abs]
    linarith [hx.2, profile_le (k := k) hx.1, slope_le k]
  · exact (norm_le_pi_norm (Fin.tail x) j).trans hx.1

lemma mem_interior_dentBox {x : Fin (k + 2) → ℝ} (h1 : ‖Fin.tail x‖ < 3 / 2)
    (h2 : |x 0| < profile k ‖Fin.tail x‖) : x ∈ interior (dentBox k) := by
  refine interior_maximal (s := dentBox k)
    (t := {x | ‖Fin.tail x‖ < 3 / 2 ∧ |x 0| < profile k ‖Fin.tail x‖})
    (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩) ?_ ⟨h1, h2⟩
  exact (isOpen_lt continuous_tail.norm continuous_const).inter
    (isOpen_lt (continuous_apply 0).abs (continuous_profile.comp continuous_tail.norm))

/-- The points of `K` with `|x₁| = φ(x')` are boundary points. -/
lemma mem_frontier_dentBox {x : Fin (k + 2) → ℝ} (h1 : ‖Fin.tail x‖ ≤ 3 / 2)
    (h2 : |x 0| = profile k ‖Fin.tail x‖) : x ∈ frontier (dentBox k) := by
  rw [isClosed_dentBox.frontier_eq]
  refine ⟨⟨h1, h2.le⟩, fun hint ↦ ?_⟩
  have h3 : Tendsto (fun c : ℝ ↦ (Fin.cons (c * x 0) (Fin.tail x) : Fin (k + 2) → ℝ)) (𝓝[>] 1)
      (𝓝 x) := by
    have h : Continuous (fun c : ℝ ↦ (Fin.cons (c * x 0) (Fin.tail x) : Fin (k + 2) → ℝ)) := by
      refine continuous_pi fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using continuous_mul_const (x 0)
      · simpa using continuous_const
    refine (h.tendsto' 1 x ?_).mono_left inf_le_left
    rw [one_mul]; exact Fin.cons_self_tail x
  obtain ⟨c, hc, hc1⟩ := ((h3.eventually (mem_interior_iff_mem_nhds.1 hint)).and
    self_mem_nhdsWithin).exists
  have h4 := hc.2
  simp only [Fin.cons_zero, Fin.tail_cons] at h4
  rw [← h2, abs_mul] at h4
  have h5 : 0 < |x 0| := by rw [h2]; linarith [one_le_profile (k := k) ‖Fin.tail x‖]
  have h6 : 1 < |c| := lt_of_lt_of_le hc1 (le_abs_self c)
  nlinarith

/-- Every boundary point has `‖x'‖ ≥ 1`, or lies on one of the two facets `x₁ = ±1`. -/
lemma frontier_cases {x : Fin (k + 2) → ℝ} (hx : x ∈ frontier (dentBox k)) :
    1 ≤ ‖Fin.tail x‖ ∨ (‖Fin.tail x‖ ≤ 1 ∧ (x 0 = 1 ∨ x 0 = -1)) := by
  rcases le_or_gt 1 ‖Fin.tail x‖ with h | h
  · exact Or.inl h
  right
  rw [isClosed_dentBox.frontier_eq] at hx
  refine ⟨h.le, ?_⟩
  have h1 := hx.1.2
  rw [profile_of_le h.le] at h1
  have h2 : ¬ |x 0| < 1 := fun h2 ↦ hx.2 (mem_interior_dentBox (by linarith)
    (by rwa [profile_of_le h.le]))
  exact eq_or_eq_neg_of_abs_eq (le_antisymm h1 (not_lt.1 h2))

/-- The dented box is star-like. -/
lemma isStarLike_dentBox (k : ℕ) : IsStarLike (dentBox k) where
  isCompact := Metric.isCompact_of_isClosed_isBounded isClosed_dentBox isBounded_dentBox
  neg_eq := by
    ext x
    have h : Fin.tail (-x) = -Fin.tail x := rfl
    simp [dentBox, h]
  smul_mem_interior := by
    intro x hx t ht0 ht1
    have h : Fin.tail (t • x) = t • Fin.tail x := rfl
    have hn : ‖Fin.tail (t • x)‖ = t * ‖Fin.tail x‖ := by
      rw [h, norm_smul, Real.norm_of_nonneg ht0]
    have hr := norm_nonneg (Fin.tail x)
    have hm := slope_pos k
    have hm' := slope_le k
    refine mem_interior_dentBox ?_ ?_
    · rw [hn]; nlinarith [hx.1]
    · rw [hn, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
      refine (mul_le_mul_of_nonneg_left hx.2 ht0).trans_lt ?_
      generalize ‖Fin.tail x‖ = r at hr
      rcases le_or_gt r 1 with h1 | h1
      · rw [profile_of_le h1, mul_one]
        exact ht1.trans_le (one_le_profile _)
      · rw [profile_of_ge h1.le]
        rcases le_or_gt 1 (t * r) with h2 | h2
        · rw [profile_of_ge h2]
          nlinarith [mul_pos (sub_pos.2 ht1) (by linarith : 0 < 1 - slope k)]
        · rw [profile_of_le h2.le]
          nlinarith [mul_pos (sub_pos.2 ht1) (by linarith : 0 < 1 - slope k), mul_pos hm
            (sub_pos.2 h2)]

/-- The sign attached to a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_mul_le (b : Bool) (x : ℝ) : sgn b * x ≤ |x| := by
  cases b
  · simpa [sgn] using neg_le_abs x
  · simpa [sgn] using le_abs_self x

lemma exists_sgn (x : ℝ) : ∃ b, sgn b * x = |x| := by
  rcases abs_choice x with h | h
  · exact ⟨true, by simp [sgn, h]⟩
  · exact ⟨false, by simp [sgn, h]⟩

lemma abs_le_of_sgn {x c : ℝ} (h : ∀ b, sgn b * x ≤ c) : |x| ≤ c := by
  obtain ⟨b, hb⟩ := exists_sgn x
  rw [← hb]; exact h b

/-- The dented box is a polytope: it is the union of the box `|x₁| ≤ 1`, `‖x'‖ ≤ 3 / 2` and the
sets `|x₁| ≤ 1 + m (±xᵢ - 1)`, `‖x'‖ ≤ 3 / 2`. -/
lemma isPolytope_dentBox (k : ℕ) : IsPolytope (dentBox k) := by
  let a : Option (Fin (k + 1) × Bool) → (Fin (k + 1) × Bool) ⊕ Bool →
      (Fin (k + 2) → ℝ) →L[ℝ] ℝ := fun i j ↦
    match i, j with
    | _, .inl (j, τ) => sgn τ • ContinuousLinearMap.proj j.succ
    | none, .inr τ => sgn τ • ContinuousLinearMap.proj 0
    | some (i, σ), .inr τ => sgn τ • ContinuousLinearMap.proj 0 -
        (slope k * sgn σ) • ContinuousLinearMap.proj i.succ
  let c : Option (Fin (k + 1) × Bool) → (Fin (k + 1) × Bool) ⊕ Bool → ℝ := fun i j ↦
    match i, j with
    | _, .inl _ => 3 / 2
    | none, .inr _ => 1
    | some _, .inr _ => 1 - slope k
  have hm := slope_pos k
  refine ⟨isBounded_dentBox, _, _, inferInstance, inferInstance, a, c, ?_⟩
  ext x
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  have hbox : ‖Fin.tail x‖ ≤ 3 / 2 ↔ ∀ (j : Fin (k + 1)) (τ : Bool), sgn τ * x j.succ ≤ 3 / 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    exact ⟨fun h j τ ↦ (sgn_mul_le _ _).trans (h j), fun h j ↦ abs_le_of_sgn (h j)⟩
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt ‖Fin.tail x‖ 1 with h | h
    · rw [profile_of_le h] at h2
      refine ⟨none, ?_⟩
      rintro (⟨j, τ⟩ | τ)
      · exact hbox.1 h1 j τ
      · exact (sgn_mul_le _ _).trans h2
    · rw [profile_of_ge h.le] at h2
      obtain ⟨i, hi⟩ := exists_norm_le (Fin.tail x)
      obtain ⟨σ, hσ⟩ := exists_sgn (Fin.tail x i)
      refine ⟨some (i, σ), ?_⟩
      rintro (⟨j, τ⟩ | τ)
      · exact hbox.1 h1 j τ
      · change sgn τ * x 0 - slope k * sgn σ * Fin.tail x i ≤ 1 - slope k
        have h3 := sgn_mul_le τ (x 0)
        rw [mul_assoc, hσ]
        have := mul_le_mul_of_nonneg_left hi hm.le
        linarith
  · rintro ⟨i, hi⟩
    have h1 : ‖Fin.tail x‖ ≤ 3 / 2 := hbox.2 fun j τ ↦ by
      have := hi (.inl (j, τ))
      cases i <;> exact this
    refine ⟨h1, ?_⟩
    match i, hi with
    | none, hi =>
      exact (abs_le_of_sgn fun τ ↦ hi (.inr τ)).trans (one_le_profile _)
    | some (i, σ), hi =>
      refine abs_le_of_sgn fun τ ↦ ?_
      have h2 : sgn τ * x 0 - slope k * sgn σ * Fin.tail x i ≤ 1 - slope k := hi (.inr τ)
      have h3 := (sgn_mul_le σ (Fin.tail x i)).trans (norm_le_pi_norm (Fin.tail x) i)
      have h4 := mul_le_mul_of_nonneg_left (h3.trans (by
        linarith [le_max_left (‖Fin.tail x‖ - 1) 0] :
          ‖Fin.tail x‖ ≤ max (‖Fin.tail x‖ - 1) 0 + 1)) hm.le
      rw [profile]
      linarith

/-! ## The facet -/

lemma flatPart_dentBox : flatPart (dentBox k) (ContinuousLinearMap.proj 0) 1 =
    {x | x 0 = 1 ∧ ‖Fin.tail x‖ < 1} := by
  ext x
  constructor
  · rintro ⟨h0, h⟩
    change x 0 = 1 at h0
    refine ⟨h0, ?_⟩
    have hxf : x ∈ frontier (dentBox k) := h.self_of_nhdsWithin h0
    have hxK := isClosed_dentBox.frontier_subset hxf
    by_contra! h1
    have hcont : Tendsto (fun c : ℝ ↦ (Fin.cons 1 (c • Fin.tail x) : Fin (k + 2) → ℝ)) (𝓝 1)
        (𝓝[{y | (ContinuousLinearMap.proj 0 : (Fin (k + 2) → ℝ) →L[ℝ] ℝ) y = 1}] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun c ↦ ?_⟩
      · refine ((continuous_cons 1).comp (continuous_smul_const (Fin.tail x))).tendsto' _ _ ?_
        simp only [Function.comp_apply, one_smul]
        exact cons_tail h0
      · change (Fin.cons 1 (c • Fin.tail x) : Fin (k + 2) → ℝ) 0 = 1
        simp
    have hev := hcont.eventually h
    have hcon : ∀ c : ℝ, 0 < c → 1 < c * ‖Fin.tail x‖ → c * ‖Fin.tail x‖ < 3 / 2 →
        (Fin.cons 1 (c • Fin.tail x) : Fin (k + 2) → ℝ) ∉ frontier (dentBox k) := by
      intro c hc hc1 hc2 hf
      rw [isClosed_dentBox.frontier_eq] at hf
      refine hf.2 (mem_interior_dentBox ?_ ?_)
      · rwa [Fin.tail_cons, norm_smul, Real.norm_of_nonneg hc.le]
      · rw [Fin.tail_cons, norm_smul, Real.norm_of_nonneg hc.le, Fin.cons_zero,
          profile_of_ge hc1.le, abs_one]
        have := mul_pos (slope_pos k) (sub_pos.2 hc1)
        linarith
    rcases h1.eq_or_lt with h2 | h2
    · obtain ⟨c, hc, hc1, hc2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 1))).and
        (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 3 / 2))).exists
      exact hcon c (by linarith) (by rwa [← h2, mul_one]) (by rwa [← h2, mul_one]) hc
    · have h3 : ‖Fin.tail x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      obtain ⟨c, hc, hc1, hc2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Iio 1))).and
        (Ioo_mem_nhdsLT h3)).exists
      have h4 : 0 < ‖Fin.tail x‖ := by linarith
      refine hcon c ((inv_pos.2 h4).trans hc1) ?_ ?_ hc
      · rwa [inv_lt_iff_one_lt_mul₀ h4] at hc1
      · nlinarith [hxK.1]
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(isOpen_lt continuous_tail.norm continuous_const).mem_nhds h1] with y hy hy0
    change y 0 = 1 at hy0
    change ‖Fin.tail y‖ < 1 at hy
    refine mem_frontier_dentBox (by linarith) ?_
    rw [profile_of_le hy.le, hy0, abs_one]

lemma centre_zero : centre k 0 = 1 := rfl

lemma tail_centre : Fin.tail (centre k) = 0 := rfl

lemma isFacet_dentFacet (k : ℕ) : IsFacet (dentBox k) (dentFacet k) := by
  refine ⟨ContinuousLinearMap.proj 0, 1, centre k, ?_, ?_, ?_⟩
  · intro h
    have : (ContinuousLinearMap.proj 0 : (Fin (k + 2) → ℝ) →L[ℝ] ℝ) (centre k) = 0 := by
      rw [h]; rfl
    exact one_ne_zero this
  · rw [flatPart_dentBox]
    exact ⟨rfl, by rw [tail_centre, norm_zero]; exact one_pos⟩
  · rw [flatPart_dentBox]
    have hconv : Convex ℝ {x : Fin (k + 2) → ℝ | x 0 = 1 ∧ ‖Fin.tail x‖ < 1} := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · simp [hx.1, hy.1, hab]
      · have := convex_ball (0 : Fin (k + 1) → ℝ) 1 (mem_ball_zero_iff.2 hx.2)
          (mem_ball_zero_iff.2 hy.2) ha hb hab
        rwa [mem_ball_zero_iff] at this
    rw [hconv.isPreconnected.connectedComponentIn
      ⟨rfl, by rw [tail_centre, norm_zero]; exact one_pos⟩]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨h0, h1⟩
      have h : Tendsto (fun c : ℝ ↦ (Fin.cons 1 (c • Fin.tail x) : Fin (k + 2) → ℝ)) (𝓝[<] 1)
          (𝓝 x) := by
        refine (((continuous_cons 1).comp (continuous_smul_const (Fin.tail x))).tendsto'
          _ _ ?_).mono_left inf_le_left
        simp only [Function.comp_apply, one_smul]
        exact cons_tail h0
      refine mem_closure_of_tendsto h ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
      refine ⟨by simp, ?_⟩
      rw [Fin.tail_cons, norm_smul, Real.norm_of_nonneg hc.1.le]
      nlinarith [hc.1, hc.2, norm_nonneg (Fin.tail x)]
    · refine closure_minimal (fun x hx ↦ ⟨hx.1, hx.2.le⟩) ?_
      exact (isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_le continuous_tail.norm continuous_const)

/-- The facet lies in the interior of the convex hull. -/
lemma dentFacet_subset (k : ℕ) : dentFacet k ⊆ interior (convexHull ℝ (dentBox k)) := by
  have hm := slope_pos k
  have hopen : IsOpen {x : Fin (k + 2) → ℝ | |x 0| < 1 + slope k / 2 ∧ ‖Fin.tail x‖ < 3 / 2} :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt continuous_tail.norm continuous_const)
  refine Subset.trans ?_ (interior_maximal ?_ hopen)
  · rintro x ⟨h0, h1⟩
    refine ⟨?_, by linarith⟩
    rw [h0, abs_one]; linarith
  · rintro x ⟨h0, h1⟩
    set y : ℝ → Fin (k + 2) → ℝ := fun c ↦ Function.update x (Fin.succ 0) c with hy
    have hyK : ∀ c : ℝ, |c| = 3 / 2 → y c ∈ dentBox k := by
      intro c hc
      have h2 : ‖Fin.tail (y c)‖ = 3 / 2 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
          intro j
          rcases eq_or_ne j 0 with rfl | hj
          · simp [hy, Fin.tail, hc]
          · have h3 : Fin.tail (y c) j = Fin.tail x j := by
              simp only [hy, Fin.tail]
              exact Function.update_of_ne (fun h ↦ hj (Fin.succ_injective _ h)) _ _
            rw [h3]
            exact (norm_le_pi_norm _ j).trans h1.le
        · refine le_trans (le_of_eq ?_) (norm_le_pi_norm (Fin.tail (y c)) 0)
          simp [hy, Fin.tail, hc]
      refine ⟨h2.le, ?_⟩
      rw [h2, profile_of_ge (by norm_num)]
      have : y c 0 = x 0 := Function.update_of_ne (Fin.succ_ne_zero 0).symm _ _
      rw [this]; linarith
    have hx1 : |x (Fin.succ 0)| < 3 / 2 := (norm_le_pi_norm (Fin.tail x) 0).trans_lt h1
    rw [abs_lt] at hx1
    have hx : x = ((3 / 2 - x (Fin.succ 0)) / 3) • y (-(3 / 2)) +
        ((x (Fin.succ 0) + 3 / 2) / 3) • y (3 / 2) := by
      ext j
      rcases eq_or_ne j (Fin.succ 0) with rfl | hj
      · simp only [hy, Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]; ring
      · simp only [hy, Pi.add_apply, Pi.smul_apply, Function.update_of_ne hj, smul_eq_mul]; ring
    rw [hx]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (hyK _ (by norm_num [abs_of_pos])))
      (subset_convexHull ℝ _ (hyK _ (by norm_num [abs_of_pos]))) (by linarith) (by linarith)
      (by ring)

lemma isInteriorFacet_dentFacet (k : ℕ) : IsInteriorFacet (dentBox k) (dentFacet k) :=
  ⟨isFacet_dentFacet k, dentFacet_subset k⟩

lemma centre_mem_frontier (k : ℕ) : centre k ∈ frontier (dentBox k) := by
  refine mem_frontier_dentBox ?_ ?_
  · rw [tail_centre, norm_zero]; norm_num
  · rw [tail_centre, norm_zero, profile_of_le zero_le_one, centre_zero, abs_one]

lemma not_convex_dentBox (k : ℕ) : ¬ Convex ℝ (dentBox k) := by
  intro h
  have h1 := dentFacet_subset k (show centre k ∈ dentFacet k from
    ⟨rfl, by rw [tail_centre, norm_zero]; exact zero_le_one⟩)
  rw [h.convexHull_eq] at h1
  have h2 := centre_mem_frontier k
  rw [isClosed_dentBox.frontier_eq] at h2
  exact h2.2 h1

/-- The centre is a relative interior point of the facet. -/
lemma centre_mem_intrinsicInterior (k : ℕ) : centre k ∈ intrinsicInterior ℝ (dentFacet k) := by
  have hc : centre k ∈ dentFacet k :=
    ⟨rfl, by rw [tail_centre, norm_zero]; exact zero_le_one⟩
  rw [mem_intrinsicInterior]
  refine ⟨⟨centre k, subset_affineSpan ℝ _ hc⟩, ?_, rfl⟩
  have hsub : ∀ y ∈ affineSpan ℝ (dentFacet k), y 0 = 1 := by
    intro y hy
    refine affineSpan_induction hy (fun x hx ↦ hx.1) fun c u v w hu hv hw ↦ ?_
    simp [hu, hv, hw]
  refine mem_interior.2 ⟨{y | ‖Fin.tail (y : Fin (k + 2) → ℝ)‖ < 1}, ?_, ?_, ?_⟩
  · rintro y hy
    exact ⟨hsub y y.2, le_of_lt hy⟩
  · exact isOpen_lt (continuous_tail.comp continuous_subtype_val).norm continuous_const
  · change ‖Fin.tail (centre k)‖ < 1
    rw [tail_centre, norm_zero]; exact one_pos

end KrooNonconvexPolytopes
