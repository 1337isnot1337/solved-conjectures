import Conjectures.LeastPlanarUniversal.Tube

/-!
# Tubes are planar (Lemma 3(1))

The hub is drawn at the origin. The vertices for position `i` lie on the half-axis number `i`, and later
vertices are farther from the origin. So a new vertex is joined to the outermost vertices of its own
half-axis and of the two neighbouring half-axes. This is a straight-line drawing of the whole infinite
tube, see `isPlanar_tube`.
-/

namespace LeastPlanarUniversal

open SimpleGraph PlanarFanBlowups

variable (s : ℕ → Fin 4)

/-- The half-axis of a vertex. The value at the hub `4` does not matter. -/
def axis (x : ℕ) : Fin 4 := if h : x < 4 then ⟨x, h⟩ else s (x - 5)

lemma axis_new (s : ℕ → Fin 4) (k : ℕ) : axis s (5 + k) = s k := by
  rw [axis, dite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The distance from the origin. -/
noncomputable def radius (x : ℕ) : ℝ := if x = 4 then 0 else if x < 4 then 1 else x

/-- The point at distance `r` on the half-axis `i`. -/
def ray : Fin 4 → ℝ → ℝ × ℝ
  | 0, r => (r, 0)
  | 1, r => (0, r)
  | 2, r => (-r, 0)
  | 3, r => (0, -r)

/-- The drawing. -/
noncomputable def place (x : ℕ) : ℝ × ℝ := ray (axis s x) (radius x)

/-- The coordinates along the four half-axes. -/
noncomputable def coord (z : ℝ × ℝ) : Fin 4 → ℝ :=
  ![max z.1 0, max z.2 0, max (-z.1) 0, max (-z.2) 0]

variable {s}

lemma radius_hub : radius 4 = 0 := by simp [radius]

lemma radius_pos {x : ℕ} (h : x ≠ 4) : 0 < radius x := by
  unfold radius
  rw [ite_eq_right h]
  split_ifs with h1
  · exact one_pos
  · have : 0 < x := by omega
    exact_mod_cast this

lemma radius_nonneg (x : ℕ) : 0 ≤ radius x := by
  by_cases h : x = 4
  · rw [h, radius_hub]
  · exact (radius_pos h).le

/-- On each half-axis the distance grows with the number of the vertex. -/
lemma radius_lt {x y : ℕ} (hx : x ≠ 4) (hy : y ≠ 4) (h : axis s x = axis s y) (hxy : x < y) :
    radius x < radius y := by
  have hy4 : ¬ y < 4 := fun hy4 => by
    rw [axis, axis, dite_eq_left hy4, dite_eq_left (hxy.trans hy4)] at h
    simp only [Fin.mk.injEq] at h
    omega
  unfold radius
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right hy4]
  split_ifs
  · exact_mod_cast (by omega : 1 < y)
  · exact_mod_cast hxy

lemma eq_of_radius {x y : ℕ} (hx : x ≠ 4) (hy : y ≠ 4) (h : axis s x = axis s y)
    (hr : radius x = radius y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd hr (radius_lt hx hy h h1).ne
  · exact h1
  · exact absurd hr (radius_lt hy hx h.symm h1).ne'

/-! ## Coordinates -/

lemma coord_injective : Function.Injective coord := by
  intro z w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [coord, Matrix.cons_val] at h0 h1 h2 h3
  have key : ∀ a b : ℝ, max a 0 = max b 0 → max (-a) 0 = max (-b) 0 → a = b := by
    intro a b h h'
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb, neg_nonneg.2, neg_nonpos.2] at h h' <;> linarith
  exact Prod.ext (key _ _ h0 h2) (key _ _ h1 h3)

lemma coord_ray {r : ℝ} (hr : 0 ≤ r) (i j : Fin 4) : coord (ray i r) j = if j = i then r else 0 := by
  have hr' : -r ≤ 0 := by linarith
  fin_cases i <;> fin_cases j <;> simp [coord, ray, hr, hr']

lemma coord_place (x : ℕ) (j : Fin 4) :
    coord (place s x) j = if j = axis s x then radius x else 0 := coord_ray (radius_nonneg x) _ _

lemma mem_segment_iff' {P Q z : ℝ × ℝ} (h : z ∈ segment ℝ P Q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = ((1 - t) * P.1 + t * Q.1, (1 - t) * P.2 + t * Q.2) := by
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg h
  exact ⟨t, h0, h1, Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)⟩

/-- The points of an edge that lies on a half-axis. -/
lemma coord_axis_edge {l u : ℕ} (hl : l = 4 ∨ axis s l = axis s u) (hr : radius l ≤ radius u)
    {z : ℝ × ℝ} (hz : z ∈ segment ℝ (place s l) (place s u)) :
    (∀ j ≠ axis s u, coord z j = 0) ∧ radius l ≤ coord z (axis s u) ∧
      coord z (axis s u) ≤ radius u := by
  have hp : place s l = ray (axis s u) (radius l) := by
    rcases hl with rfl | hl
    · rw [place, radius_hub]
      generalize axis s 4 = i
      generalize axis s u = j
      fin_cases i <;> fin_cases j <;> simp [ray]
    · rw [place, hl]
  obtain ⟨t, h0, h1, rfl⟩ := mem_segment_iff' hz
  have e : ((1 - t) * (place s l).1 + t * (place s u).1, (1 - t) * (place s l).2 + t * (place s u).2) =
      ray (axis s u) ((1 - t) * radius l + t * radius u) := by
    rw [hp, place]
    generalize axis s u = j
    fin_cases j <;> simp [ray] <;> ring
  have h2 := radius_nonneg l
  have h3 : radius l ≤ (1 - t) * radius l + t * radius u := by nlinarith
  rw [e]
  refine ⟨fun j hj => by rw [coord_ray (h2.trans h3), ite_eq_right hj], ?_, ?_⟩
  · rwa [coord_ray (h2.trans h3), ite_eq_left rfl]
  · rw [coord_ray (h2.trans h3), ite_eq_left rfl]; nlinarith

/-- The points of an edge between neighbouring half-axes. -/
lemma coord_quadrant_edge {a b : ℕ} (hab : axis s b = axis s a + 1) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (place s a) (place s b)) :
    (∀ j, j ≠ axis s a → j ≠ axis s a + 1 → coord z j = 0) ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      coord z (axis s a) = (1 - t) * radius a ∧ coord z (axis s a + 1) = t * radius b := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_segment_iff' hz
  have h2 : 0 ≤ (1 - t) * radius a := mul_nonneg (by linarith) (radius_nonneg a)
  have h3 : 0 ≤ t * radius b := mul_nonneg h0 (radius_nonneg b)
  have h4 : -((1 - t) * radius a) ≤ 0 := by linarith
  have h5 : -(t * radius b) ≤ 0 := by linarith
  refine ⟨?_, t, h0, h1, ?_⟩
  · unfold place
    rw [hab]
    generalize axis s a = i
    intro j
    fin_cases i <;> fin_cases j <;> simp [coord, ray, h2, h3]
  · unfold place
    rw [hab]
    generalize axis s a = i
    fin_cases i <;> simp [coord, ray, h2, h3]

/-! ## The edges -/

/-- The rim vertex at position `i` is the outermost vertex of the half-axis `i`. -/
lemma rim_top (s : ℕ → Fin 4) (k : ℕ) (i : Fin 4) : axis s (rim s k i) = i ∧ rim s k i ≠ 4 ∧
    ∀ z < 5 + k, z ≠ 4 → axis s z = i → z ≤ rim s k i := by
  induction k with
  | zero =>
    have hi : (i : ℕ) < 4 := i.2
    refine ⟨by simp [rim, axis], hi.ne, fun z hz hz4 h => ?_⟩
    have hz' : z < 4 := by omega
    rw [axis, dite_eq_left hz'] at h
    subst h
    exact le_rfl
  | succ k ih =>
    by_cases hi : i = s k
    · subst hi
      rw [rim_succ_self]
      exact ⟨axis_new s k, by omega, fun z hz _ _ => by omega⟩
    · rw [rim_succ_of_ne hi]
      refine ⟨ih.1, ih.2.1, fun z hz hz4 h => ?_⟩
      rcases Nat.lt_or_ge z (5 + k) with h1 | h1
      · exact ih.2.2 z h1 hz4 h
      · obtain rfl : z = 5 + k := by omega
        exact absurd (by rw [← h, axis_new]) hi

/-- An edge from the hub, or between consecutive vertices of a half-axis. -/
def AxisEdge (s : ℕ → Fin 4) (l u : ℕ) : Prop :=
  u ≠ 4 ∧ (l = 4 ∨ axis s l = axis s u) ∧ radius l < radius u ∧
    ∀ w, w ≠ 4 → axis s w = axis s u → radius w ≤ radius l ∨ radius u ≤ radius w

/-- An edge between neighbouring half-axes. The later end was joined to the outermost vertex. -/
def QuadrantEdge (s : ℕ → Fin 4) (a b : ℕ) : Prop :=
  a ≠ 4 ∧ b ≠ 4 ∧ axis s b = axis s a + 1 ∧ (∀ w < b, w ≠ 4 → axis s w = axis s a → w ≤ a) ∧
    ∀ w < a, w ≠ 4 → axis s w = axis s b → w ≤ b

lemma edge_cases {x y : ℕ} (h : (tube s).Adj x y) :
    (AxisEdge s x y ∨ AxisEdge s y x) ∨ (QuadrantEdge s x y ∨ QuadrantEdge s y x) := by
  have key : ∀ x y, Earlier s x y →
      (AxisEdge s x y ∨ AxisEdge s y x) ∨ (QuadrantEdge s x y ∨ QuadrantEdge s y x) := by
    rintro x y (⟨h1, h2, h3⟩ | ⟨k, rfl, i, hi, rfl⟩)
    · by_cases hy : y = 4
      · subst hy
        refine .inl (.inr ⟨h1.ne, .inl rfl, ?_, fun w hw h => .inr ?_⟩)
        · rw [radius_hub]; exact radius_pos h1.ne
        · rcases Nat.lt_or_ge w x with h4 | h4
          · have hw4 : w < 4 := by omega
            rw [axis, axis, dite_eq_left hw4, dite_eq_left h1] at h
            simp only [Fin.mk.injEq] at h
            omega
          · rcases h4.eq_or_lt with rfl | h4
            exacts [le_rfl, (radius_lt h1.ne hw h.symm h4).le]
      · have hy4 : y < 4 := by omega
        have hx4 : x < 4 := by omega
        have ax : ∀ {z} (hz : z < 4), axis s z = ⟨z, hz⟩ := fun hz => dite_eq_left hz
        have top : ∀ w < 4, ∀ z < 4, axis s w = axis s z → w ≤ z := by
          intro w hw z hz h
          rw [ax hw, ax hz] at h
          simp only [Fin.mk.injEq] at h
          omega
        rcases h3 with h3 | h3 | ⟨h3, h4⟩
        · exact absurd h3 hy
        · refine .inr (.inl ⟨by omega, hy, ?_, fun w hw _ h => top w (by omega) x hx4 h,
            fun w hw _ h => top w (by omega) y hy4 h⟩)
          rw [ax hx4, ax hy4]
          ext
          simp only [Fin.val_add]
          omega
        · refine .inr (.inr ⟨hy, by omega, ?_, fun w hw _ h => top w (by omega) y hy4 h,
            fun w hw _ h => top w (by omega) x hx4 h⟩)
          subst h3 h4
          rw [ax hx4, ax hy4]
          rfl
    · obtain ⟨h1, h2, h3⟩ := rim_top s k i
      have h4 := rim_lt s k i
      have h5 := axis_new s k
      by_cases hik : i = s k
      · refine .inl (.inl ⟨by omega, .inr (by rw [h1, h5, hik]), ?_, fun w hw h => ?_⟩)
        · exact radius_lt h2 (by omega) (by rw [h1, h5, hik]) h4
        · rcases Nat.lt_or_ge w (5 + k) with h6 | h6
          · refine .inl ?_
            have h7 := h3 w h6 hw (by rw [h, h5, hik])
            rcases h7.eq_or_lt with h7 | h7
            · rw [h7]
            · exact (radius_lt hw h2 (by rw [h, h5, h1, hik]) h7).le
          · refine .inr ?_
            rcases h6.eq_or_lt with h6 | h6
            · rw [h6]
            · exact (radius_lt (by omega) hw h.symm h6).le
      · have h6 : s k = i + 1 ∨ i = s k + 1 := by omega
        rcases h6 with h6 | h6
        · exact .inr (.inl ⟨h2, by omega, by rw [h5, h1, h6],
            fun w hw hw4 h => h3 w hw hw4 (by rw [h, h1]), fun w hw _ _ => by omega⟩)
        · exact .inr (.inr ⟨by omega, h2, by rw [h5, h1, h6], fun w hw _ _ => by omega,
            fun w hw hw4 h => h3 w hw hw4 (by rw [h, h1])⟩)
  rcases h with h | h
  · exact key x y h
  · rcases key y x h with (h | h) | (h | h)
    exacts [.inl (.inr h), .inl (.inl h), .inr (.inr h), .inr (.inl h)]

/-- Two edges between the same half-axes do not cross. -/
lemma QuadrantEdge.mono {a b a' b' : ℕ} (h : QuadrantEdge s a b) (h' : QuadrantEdge s a' b')
    (ha : axis s a = axis s a') (hlt : a < a') : b ≤ b' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  by_contra hb
  rcases lt_trichotomy a' b with h6 | h6 | h6
  · exact absurd (h4 a' h6 h1' ha.symm) (by omega)
  · rw [← h6, ← ha] at h3
    omega
  · exact absurd (h5' b h6 h2 (by rw [h3, h3', ha])) (by omega)

/-! ## The drawing -/

lemma place_injective (s : ℕ → Fin 4) : Function.Injective (place s) := by
  intro x y h
  have hc : ∀ j, (if j = axis s x then radius x else 0) = if j = axis s y then radius y else 0 :=
    fun j => by rw [← coord_place, ← coord_place, h]
  have h1 := hc (axis s x)
  have h2 := hc (axis s y)
  rw [ite_eq_left rfl] at h1 h2
  by_cases hx : x = 4
  · subst hx
    by_contra hy
    have := radius_pos (Ne.symm hy)
    rw [radius_hub, ite_self] at h2
    linarith
  · have hrx := radius_pos hx
    split_ifs at h1 with h3
    · refine eq_of_radius hx ?_ h3 h1
      rintro rfl
      rw [radius_hub] at h1
      linarith
    · linarith

lemma eq_place {z : ℝ × ℝ} {x : ℕ} (h : coord z (axis s x) = radius x)
    (h' : ∀ j ≠ axis s x, coord z j = 0) : z = place s x := by
  refine coord_injective (funext fun j => ?_)
  rw [coord_place]
  split_ifs with hj
  · rw [hj, h]
  · exact h' j hj

/-- A vertex on an edge of the first kind is an end of it. -/
lemma AxisEdge.eq_of_mem {l u : ℕ} (h : AxisEdge s l u) {w : ℕ}
    (hw : place s w ∈ segment ℝ (place s l) (place s u)) : w = l ∨ w = u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨c1, c2, c3⟩ := coord_axis_edge h2 h3.le hw
  rw [coord_place] at c2 c3
  by_cases hw4 : w = 4
  · subst hw4
    rw [radius_hub, ite_self] at c2
    by_contra hne
    have := radius_pos (Ne.symm (not_or.1 hne).1)
    linarith
  · have hax : axis s w = axis s u := by
      by_contra hne
      have := c1 _ hne
      rw [coord_place, ite_eq_left rfl] at this
      exact absurd this (radius_pos hw4).ne'
    rw [ite_eq_left hax.symm] at c2 c3
    rcases h4 w hw4 hax with h5 | h5
    · have hl4 : l ≠ 4 := by
        rintro rfl
        rw [radius_hub] at h5
        exact absurd h5 (not_le.2 (radius_pos hw4))
      exact .inl (eq_of_radius hw4 hl4 (hax.trans (h2.resolve_left hl4).symm) (le_antisymm h5 c2))
    · exact .inr (eq_of_radius hw4 h1 hax (le_antisymm c3 h5))

/-- A vertex on an edge of the second kind is an end of it. -/
lemma QuadrantEdge.eq_of_mem {a b : ℕ} (h : QuadrantEdge s a b) {w : ℕ}
    (hw : place s w ∈ segment ℝ (place s a) (place s b)) : w = a ∨ w = b := by
  obtain ⟨h1, h2, h3, -⟩ := h
  obtain ⟨c1, t, t0, t1, c2, c3⟩ := coord_quadrant_edge h3 hw
  rw [coord_place] at c2 c3
  have ha := radius_pos h1
  have hb := radius_pos h2
  have hne : axis s a ≠ axis s a + 1 := by omega
  by_cases hw4 : w = 4
  · subst hw4
    rw [radius_hub, ite_self] at c2 c3
    nlinarith [mul_pos ha hb]
  have hr := radius_pos hw4
  by_cases h4 : axis s a = axis s w
  · rw [ite_eq_right (by rw [← h4]; exact hne.symm)] at c3
    have ht : t = 0 := by nlinarith
    rw [ite_eq_left h4, ht] at c2
    exact .inl (eq_of_radius hw4 h1 h4.symm (by linarith))
  by_cases h5 : axis s a + 1 = axis s w
  · rw [ite_eq_right h4] at c2
    have ht : t = 1 := by nlinarith
    rw [ite_eq_left h5, ht] at c3
    exact .inr (eq_of_radius hw4 h2 (by rw [← h5, h3]) (by linarith))
  · have := c1 _ (Ne.symm h4) (Ne.symm h5)
    rw [coord_place, ite_eq_left rfl] at this
    linarith

/-- Two different edges meet at most in a common end. The four kinds of pairs are treated separately. -/
def MeetInEnd (s : ℕ → Fin 4) (u v x y : ℕ) : Prop :=
  ∀ z ∈ segment ℝ (place s u) (place s v), z ∈ segment ℝ (place s x) (place s y) →
    ∃ w, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ z = place s w

lemma MeetInEnd.left {u v x y : ℕ} (h : MeetInEnd s u v x y) : MeetInEnd s v u x y := by
  intro z hz hz'
  obtain ⟨w, h1, h2⟩ := h z (by rwa [segment_symm]) hz'
  exact ⟨w, h1.symm, h2⟩

lemma MeetInEnd.swap {u v x y : ℕ} (h : MeetInEnd s u v x y) : MeetInEnd s x y u v := by
  intro z hz hz'
  obtain ⟨w, h1, h2, h3⟩ := h z hz' hz
  exact ⟨w, h2, h1, h3⟩

lemma meet_axis_axis {l u l' u' : ℕ} (h : AxisEdge s l u) (h' : AxisEdge s l' u')
    (hne : ¬ (l = l' ∧ u = u')) : MeetInEnd s l u l' u' := by
  intro z hz hz'
  obtain ⟨c1, c2, c3⟩ := coord_axis_edge h.2.1 h.2.2.1.le hz
  obtain ⟨c1', c2', c3'⟩ := coord_axis_edge h'.2.1 h'.2.2.1.le hz'
  have end4 : ∀ {l}, radius l ≤ 0 → l = 4 := fun hl => by
    by_contra h4
    exact absurd hl (not_le.2 (radius_pos h4))
  by_cases hax : axis s u = axis s u'
  · -- the same half-axis: one of the four ends is the common point
    rw [← hax] at c2' c3'
    have low : ∀ {l u}, AxisEdge s l u → axis s u = axis s u' → coord z (axis s u') = radius l →
        z = place s l := by
      intro l u h hu e
      rcases h.2.1 with rfl | h2
      · refine coord_injective (funext fun j => ?_)
        rw [coord_place, radius_hub, ite_self]
        by_cases hj : j = axis s u'
        · rw [hj, e, radius_hub]
        · exact c1' j hj
      · exact eq_place (by rw [h2, hu, e]) (by rw [h2, hu]; exact c1')
    have ends : ∀ {w}, w = l ∨ w = u → w = l' ∨ w = u' → z = place s w →
        ∃ w, (w = l ∨ w = u) ∧ (w = l' ∨ w = u') ∧ z = place s w := fun h1 h2 h3 => ⟨_, h1, h2, h3⟩
    -- compare the upper ends
    rcases h.2.2.2 u' h'.1 hax.symm with h3 | h3
    · -- `u'` is not above `l`
      have e : coord z (axis s u') = radius l := by rw [← hax]; linarith
      have hz1 := low h hax e
      exact ends (.inl rfl) (h'.eq_of_mem (hz1 ▸ hz')) hz1
    rcases h'.2.2.2 u h.1 hax with h4 | h4
    · have e : coord z (axis s u') = radius l' := by rw [← hax]; linarith
      have hz1 := low h' rfl e
      exact ends (h.eq_of_mem (hz1 ▸ hz)) (.inl rfl) hz1
    -- the upper ends agree, so the edges agree
    have hu : u = u' := eq_of_radius h.1 h'.1 hax (le_antisymm h3 h4)
    subst hu
    exfalso
    refine hne ⟨?_, rfl⟩
    have low' : ∀ {l l'}, AxisEdge s l u → AxisEdge s l' u → radius l' ≤ radius l := by
      intro l l' h h'
      by_cases h4 : l' = 4
      · rw [h4, radius_hub]; exact radius_nonneg l
      · exact (h.2.2.2 l' h4 (h'.2.1.resolve_left h4)).resolve_right (not_le.2 h'.2.2.1)
    have hr := le_antisymm (low' h' h) (low' h h')
    by_cases h4 : l = 4
    · subst h4
      rw [radius_hub] at hr
      exact (end4 hr.ge).symm
    · have h4' : l' ≠ 4 := by
        rintro rfl
        rw [radius_hub] at hr
        exact h4 (end4 hr.le)
      exact eq_of_radius h4 h4' ((h.2.1.resolve_left h4).trans (h'.2.1.resolve_left h4').symm) hr
  · -- different half-axes: the common point is the hub
    have e1 := c1' _ hax
    have e2 := c1 _ (Ne.symm hax)
    have hl := end4 (by rwa [e1] at c2)
    have hl' := end4 (by rwa [e2] at c2')
    refine ⟨4, .inl hl.symm, .inl hl'.symm, coord_injective (funext fun j => ?_)⟩
    rw [coord_place, radius_hub, ite_self]
    by_cases hj : j = axis s u
    · rw [hj, e1]
    · exact c1 j hj

lemma meet_quadrant_axis {a b l u : ℕ} (h : QuadrantEdge s a b) (h' : AxisEdge s l u) :
    MeetInEnd s a b l u := by
  intro z hz hz'
  obtain ⟨c1', c2', c3'⟩ := coord_axis_edge h'.2.1 h'.2.2.1.le hz'
  obtain ⟨c1, t, t0, t1, c2, c3⟩ := coord_quadrant_edge h.2.2.1 hz
  have ha := radius_pos h.1
  have hb := radius_pos h.2.1
  have hne : axis s a ≠ axis s a + 1 := by omega
  by_cases h4 : axis s u = axis s a
  · rw [c1' _ (by rw [h4]; exact hne.symm)] at c3
    have ht : t = 0 := by nlinarith
    have hz1 : z = place s a := eq_place (by rw [c2, ht]; ring) (by rwa [← h4])
    exact ⟨a, .inl rfl, h'.eq_of_mem (hz1 ▸ hz'), hz1⟩
  · rw [c1' _ (Ne.symm h4)] at c2
    have ht : t = 1 := by nlinarith
    by_cases h5 : axis s u = axis s b
    · have hz1 : z = place s b := eq_place (by rw [h.2.2.1, c3, ht]; ring) (by rwa [← h5])
      exact ⟨b, .inr rfl, h'.eq_of_mem (hz1 ▸ hz'), hz1⟩
    · rw [h.2.2.1] at h5
      rw [c1' _ (Ne.symm h5), ht] at c3
      linarith

lemma meet_quadrant_quadrant {a b a' b' : ℕ} (h : QuadrantEdge s a b) (h' : QuadrantEdge s a' b')
    (hne : ¬ (a = a' ∧ b = b')) : MeetInEnd s a b a' b' := by
  intro z hz hz'
  obtain ⟨c1, t, t0, t1, c2, c3⟩ := coord_quadrant_edge h.2.2.1 hz
  obtain ⟨c1', t', t0', t1', c2', c3'⟩ := coord_quadrant_edge h'.2.2.1 hz'
  have ha := radius_pos h.1
  have hb := radius_pos h.2.1
  have ha' := radius_pos h'.1
  have hb' := radius_pos h'.2.1
  have at_a : ∀ {a b t}, QuadrantEdge s a b → (∀ j, j ≠ axis s a → j ≠ axis s a + 1 → coord z j = 0) →
      coord z (axis s a) = (1 - t) * radius a → coord z (axis s a + 1) = t * radius b → t = 0 →
      z = place s a := by
    intro a b t _ c1 c2 c3 ht
    refine eq_place (by rw [c2, ht]; ring) fun j hj => ?_
    by_cases hj' : j = axis s a + 1
    · rw [hj', c3, ht]; ring
    · exact c1 j hj hj'
  have at_b : ∀ {a b t}, QuadrantEdge s a b → (∀ j, j ≠ axis s a → j ≠ axis s a + 1 → coord z j = 0) →
      coord z (axis s a) = (1 - t) * radius a → coord z (axis s a + 1) = t * radius b → t = 1 →
      z = place s b := by
    intro a b t h c1 c2 c3 ht
    refine eq_place (by rw [h.2.2.1, c3, ht]; ring) fun j hj => ?_
    rw [h.2.2.1] at hj
    by_cases hj' : j = axis s a
    · rw [hj', c2, ht]; ring
    · exact c1 j hj' hj
  by_cases hax : axis s a = axis s a'
  · -- the same quadrant
    rw [← hax] at c2' c3'
    have e1 : (1 - t) * radius a = (1 - t') * radius a' := c2.symm.trans c2'
    have e2 : t * radius b = t' * radius b' := c3.symm.trans c3'
    -- if `a` is before `a'`, then `b` is not after `b'`
    have key : ∀ {a b a' b' : ℕ} {t t' : ℝ}, QuadrantEdge s a b → QuadrantEdge s a' b' →
        axis s a = axis s a' → 0 ≤ t → t' ≤ 1 → 0 < radius a → (1 - t) * radius a = (1 - t') * radius a' →
        t * radius b = t' * radius b' → a < a' → t' = 1 ∧ t = 1 ∧ b = b' := by
      intro a b a' b' t t' h h' hax t0 t1' ha e1 e2 hlt
      have r1 := radius_lt h.1 h'.1 hax hlt
      have hle := h.mono h' hax hlt
      have hbb : axis s b = axis s b' := by rw [h.2.2.1, h'.2.2.1, hax]
      have hb4 := h.2.1
      have hb := radius_pos hb4
      have r2 : radius b ≤ radius b' := by
        rcases hle.eq_or_lt with h | h
        · rw [h]
        · exact (radius_lt hb4 h'.2.1 hbb h).le
      -- `t' ≤ t` from the second equation and `1 - t' < 1 - t` from the first, unless `t' = 1`
      have h1 : t' ≤ t := by
        by_contra hc
        nlinarith
      have h2 : t' = 1 := by
        by_contra hc
        have : 0 < 1 - t' := by
          rcases t1'.eq_or_lt with h | h
          exacts [absurd h hc, by linarith]
        nlinarith
      subst h2
      have h3 : t = 1 := by nlinarith
      subst h3
      exact ⟨rfl, rfl, eq_of_radius h.2.1 h'.2.1 hbb (by linarith)⟩
    rcases lt_trichotomy a a' with h1 | h1 | h1
    · obtain ⟨-, k2, k3⟩ := key h h' hax t0 t1' ha e1 e2 h1
      exact ⟨b, .inr rfl, .inr k3, at_b h c1 c2 c3 k2⟩
    · subst h1
      have ht : t = t' := by nlinarith
      subst ht
      have ht : t = 0 := by
        by_contra ht
        have := mul_left_cancel₀ ht e2
        exact hne ⟨rfl, eq_of_radius h.2.1 h'.2.1 (by rw [h.2.2.1, h'.2.2.1]) this⟩
      exact ⟨a, .inl rfl, .inl rfl, at_a h c1 c2 c3 ht⟩
    · obtain ⟨k1, -, k3⟩ := key h' h hax.symm t0' t1 ha' e1.symm e2.symm h1
      exact ⟨b, .inr rfl, .inr k3.symm, at_b h c1 c2 c3 k1⟩
  · by_cases h1 : axis s a' = axis s a + 1
    · -- the half-axis of `b` and `a'` is common
      have e0 : coord z (axis s a) = 0 := c1' _ (by omega) (by omega)
      have ht : t = 1 := by nlinarith
      have e0' : coord z (axis s a' + 1) = 0 := c1 _ (by omega) (by omega)
      have ht' : t' = 0 := by nlinarith
      have z1 := at_b h c1 c2 c3 ht
      have z2 := at_a h' c1' c2' c3' ht'
      exact ⟨b, .inr rfl, .inl (place_injective s (z1.symm.trans z2)), z1⟩
    by_cases h2 : axis s a = axis s a' + 1
    · have e0 : coord z (axis s a') = 0 := c1 _ (by omega) (by omega)
      have ht : t' = 1 := by nlinarith
      have e0' : coord z (axis s a + 1) = 0 := c1' _ (by omega) (by omega)
      have ht' : t = 0 := by nlinarith
      have z1 := at_b h' c1' c2' c3' ht
      have z2 := at_a h c1 c2 c3 ht'
      exact ⟨a, .inl rfl, .inr (place_injective s (z2.symm.trans z1)), z2⟩
    · have e0 : coord z (axis s a) = 0 := c1' _ (by omega) (by omega)
      have e0' : coord z (axis s a + 1) = 0 := c1' _ (by omega) (by omega)
      exfalso
      nlinarith

/-- **Every infinite tube has a straight-line drawing without crossings.** -/
theorem isPlanar_tube (s : ℕ → Fin 4) : IsPlanar (tube s) := by
  refine ⟨place s, place_injective s, fun u v w huv hw => ?_, fun u v x y huv hxy hne => ?_⟩
  · rcases edge_cases huv with (h | h) | (h | h)
    · exact h.eq_of_mem hw
    · exact (h.eq_of_mem (by rwa [segment_symm])).symm
    · exact h.eq_of_mem hw
    · exact (h.eq_of_mem (by rwa [segment_symm])).symm
  · change MeetInEnd s u v x y
    have n1 : ¬ (u = x ∧ v = y) := fun h => hne (by rw [h.1, h.2])
    have n2 : ¬ (u = y ∧ v = x) := fun h => hne (by rw [h.1, h.2, Sym2.eq_swap])
    have n3 : ¬ (v = x ∧ u = y) := fun h => n2 ⟨h.2, h.1⟩
    have n4 : ¬ (v = y ∧ u = x) := fun h => n1 ⟨h.2, h.1⟩
    have r : ∀ {u v x y}, MeetInEnd s u v x y → MeetInEnd s u v y x := fun h => h.swap.left.swap
    rcases edge_cases huv with (h | h) | (h | h) <;> rcases edge_cases hxy with (h' | h') | (h' | h')
    · exact meet_axis_axis h h' n1
    · exact r (meet_axis_axis h h' n2)
    · exact (meet_quadrant_axis h' h).swap
    · exact r (meet_quadrant_axis h' h).swap
    · exact (meet_axis_axis h h' n3).left
    · exact r (meet_axis_axis h h' n4).left
    · exact (meet_quadrant_axis h' h).swap.left
    · exact r (meet_quadrant_axis h' h).swap.left
    · exact meet_quadrant_axis h h'
    · exact r (meet_quadrant_axis h h')
    · exact meet_quadrant_quadrant h h' n1
    · exact r (meet_quadrant_quadrant h h' n2)
    · exact (meet_quadrant_axis h h').left
    · exact r (meet_quadrant_axis h h').left
    · exact (meet_quadrant_quadrant h h' n3).left
    · exact r (meet_quadrant_quadrant h h' n4).left

theorem planar_tube (s : ℕ → Fin 4) : Planar (tube s) := fun _ =>
  (isPlanar_tube s).of_isContained (Embedding.induce _).isContained

end LeastPlanarUniversal
