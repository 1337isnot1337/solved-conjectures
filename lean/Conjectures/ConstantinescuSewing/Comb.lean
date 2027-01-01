import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The combinatorial model of the zigzag

The zigzag is described in collar coordinates `(t, δ)`, where `δ ∈ [0, 1]` is the relative depth.
Its vertices come from two increasing sequences `p, q : ℤ → ℝ`. The line number `j` joins `(p j, 0)`
and `(q j, 1)`. The cell `k` lies between the lines `2 k` and `2 k + 1`. It is open at depth `0`,
where its gap is `(p (2 k), p (2 k + 1))`, and closed at depth `1`.

* `Reg p q J` is the half-plane `δ < 0` with the cells `k ∈ J` added.
* `st p q J` is the boundary curve. It is the identity on the line `δ = 0` outside the gaps of the
  added cells, and runs around a cell while the parameter passes its gap.
-/

open Set Filter Topology

namespace ConstantinescuSewing

/-- Strictly increasing sequences of positive numbers that exhaust `(0, ∞)`. -/
structure Exh (p : ℤ → ℝ) : Prop where
  mono : StrictMono p
  bot : Tendsto p atBot (𝓝 0)
  top : Tendsto p atTop atTop

lemma Exh.pos {p : ℤ → ℝ} (h : Exh p) (j : ℤ) : 0 < p j := by
  have h1 : 0 ≤ p (j - 1) := by
    refine le_of_tendsto h.bot ?_
    filter_upwards [eventually_le_atBot (j - 1)] with i hi using h.mono.monotone hi
  exact h1.trans_lt (h.mono (by omega))

/-- The line number `j`, as a function of the depth. -/
def ln (p q : ℤ → ℝ) (j : ℤ) (δ : ℝ) : ℝ := p j + (q j - p j) * δ

variable {p q : ℤ → ℝ}

@[simp] lemma ln_zero (j : ℤ) : ln p q j 0 = p j := by simp [ln]
@[simp] lemma ln_one (j : ℤ) : ln p q j 1 = q j := by simp [ln]

lemma ln_cont (j : ℤ) : Continuous (ln p q j) := by unfold ln; fun_prop

lemma ln_strictMono (hp : Exh p) (hq : Exh q) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    StrictMono (fun j => ln p q j δ) := by
  intro i j hij
  have e1 := hp.mono hij
  have e2 := hq.mono hij
  simp only [ln]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 e1).le, mul_nonneg h0 (sub_pos.2 e2).le]

lemma ln_pos (hp : Exh p) (hq : Exh q) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : ℤ) :
    0 < ln p q j δ := by
  have e1 := hp.pos j
  have e2 := hq.pos j
  simp only [ln]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simpa using e1
  · nlinarith [mul_pos h e2, mul_nonneg (sub_nonneg.2 h1) e1.le]

/-- Position of a point between the lines. -/
lemma exists_line (hp : Exh p) (hq : Exh q) {t δ : ℝ} (ht : 0 < t) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ j, ln p q j δ ≤ t ∧ t < ln p q (j + 1) δ := by
  obtain ⟨i, hi⟩ := ((hp.bot.eventually (gt_mem_nhds ht)).and (hq.bot.eventually (gt_mem_nhds ht))).exists
  obtain ⟨m, hm⟩ := ((hp.top.eventually_gt_atTop t).and (hq.top.eventually_gt_atTop t)).exists
  have e1 : ln p q i δ ≤ t := by
    simp only [ln]
    nlinarith [mul_nonneg h0 (sub_pos.2 hi.2).le, mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hi.1).le]
  have e2 : t < ln p q m δ := by
    simp only [ln]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using hm.1
    · nlinarith [mul_pos h (sub_pos.2 hm.2), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hm.1).le]
  obtain ⟨j, hj, hj2⟩ := Int.exists_greatest_of_bdd (P := fun j => ln p q j δ ≤ t)
    ⟨m, fun z hz => by
      by_contra hcon
      exact absurd (hz.trans_lt e2) (not_lt.2 ((ln_strictMono hp hq h0 h1).monotone (by omega)))⟩
    ⟨i, e1⟩
  refine ⟨j, hj, not_le.1 fun h => ?_⟩
  have := hj2 _ h
  omega

/-- The half-plane `δ < 0` with the cells `k ∈ J` added. -/
def Reg (p q : ℤ → ℝ) (J : Set ℤ) : Set (ℝ × ℝ) :=
  {x | x.2 < 0 ∨ (0 ≤ x.2 ∧ x.2 < 1 ∧
    ∃ k ∈ J, ln p q (2 * k) x.2 < x.1 ∧ x.1 < ln p q (2 * k + 1) x.2)}

lemma Reg_mono {J J' : Set ℤ} (h : J ⊆ J') : Reg p q J ⊆ Reg p q J' := by
  rintro x (hx | ⟨h0, h1, k, hk, hx⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨h0, h1, k, h hk, hx⟩

/-- The detour around one cell. -/
noncomputable def detour (a a' b b' τ : ℝ) : ℝ × ℝ :=
  let x := (τ - a) / (a' - a)
  let d := max 0 (min 1 (min (3 * x) (3 - 3 * x)))
  let m := max 0 (min 1 (3 * x - 1))
  ((1 - m) * (a + (b - a) * d) + m * (a' + (b' - a') * d) + (min τ a - a) + (max τ a' - a'), d)

section Detour

variable {a a' b b' τ : ℝ}

lemma detour_cont : Continuous (detour a a' b b') := by
  unfold detour
  simp only [div_eq_mul_inv]
  fun_prop

lemma detour_left (ha : a < a') (h : τ ≤ a) : detour a a' b b' τ = (τ, 0) := by
  have h1 : (τ - a) / (a' - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp only [detour]
  set x := (τ - a) / (a' - a)
  have e1 : max 0 (min 1 (min (3 * x) (3 - 3 * x))) = 0 :=
    max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  have e2 : max 0 (min 1 (3 * x - 1)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [e1, e2, min_eq_left h, max_eq_right (by linarith)]
  ext <;> simp

lemma detour_right (ha : a < a') (h : a' ≤ τ) : detour a a' b b' τ = (τ, 0) := by
  have h1 : 1 ≤ (τ - a) / (a' - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  simp only [detour]
  set x := (τ - a) / (a' - a)
  have e1 : max 0 (min 1 (min (3 * x) (3 - 3 * x))) = 0 :=
    max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  have e2 : max 0 (min 1 (3 * x - 1)) = 1 := by
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [e1, e2, min_eq_right (by linarith), max_eq_left h]
  ext <;> simp

/-- The first side of a cell. -/
lemma detour_one (ha : a < a') {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    detour a a' b b' (a + (a' - a) * (s / 3)) = (a + (b - a) * s, s) := by
  have h2 : (a + (a' - a) * (s / 3) - a) / (a' - a) = s / 3 := by
    have : a' - a ≠ 0 := by linarith
    field_simp; ring
  have h3 : 0 ≤ (a' - a) * (s / 3) := by apply mul_nonneg <;> linarith
  have h4 : (a' - a) * (s / 3) ≤ (a' - a) * 1 := by gcongr; linarith
  simp only [detour, h2]
  have e1 : max 0 (min 1 (min (3 * (s / 3)) (3 - 3 * (s / 3)))) = s := by
    rw [min_eq_left (a := 3 * (s / 3)) (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]; ring
  have e2 : max 0 (min 1 (3 * (s / 3) - 1)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [e1, e2, min_eq_right (by linarith), max_eq_right (by linarith)]
  ext <;> simp

/-- The far side of a cell. -/
lemma detour_two (ha : a < a') {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    detour a a' b b' (a + (a' - a) * ((1 + s) / 3)) = (b + (b' - b) * s, 1) := by
  have h2 : (a + (a' - a) * ((1 + s) / 3) - a) / (a' - a) = (1 + s) / 3 := by
    have : a' - a ≠ 0 := by linarith
    field_simp; ring
  have h3 : 0 ≤ (a' - a) * ((1 + s) / 3) := by apply mul_nonneg <;> linarith
  have h4 : (a' - a) * ((1 + s) / 3) ≤ (a' - a) * 1 := by gcongr; linarith
  simp only [detour, h2]
  have e1 : max 0 (min 1 (min (3 * ((1 + s) / 3)) (3 - 3 * ((1 + s) / 3)))) = 1 := by
    rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  have e2 : max 0 (min 1 (3 * ((1 + s) / 3) - 1)) = s := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [e1, e2, min_eq_right (by linarith), max_eq_right (by linarith)]
  ext
  · simp; ring
  · simp

/-- The last side of a cell. -/
lemma detour_three (ha : a < a') {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    detour a a' b b' (a + (a' - a) * ((3 - s) / 3)) = (a' + (b' - a') * s, s) := by
  have h2 : (a + (a' - a) * ((3 - s) / 3) - a) / (a' - a) = (3 - s) / 3 := by
    have : a' - a ≠ 0 := by linarith
    field_simp; ring
  have h3 : 0 ≤ (a' - a) * ((3 - s) / 3) := by apply mul_nonneg <;> linarith
  have h4 : (a' - a) * ((3 - s) / 3) ≤ (a' - a) * 1 := by gcongr; linarith
  simp only [detour, h2]
  have e1 : max 0 (min 1 (min (3 * ((3 - s) / 3)) (3 - 3 * ((3 - s) / 3)))) = s := by
    rw [min_eq_right (a := 3 * ((3 - s) / 3)) (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]; ring
  have e2 : max 0 (min 1 (3 * ((3 - s) / 3) - 1)) = 1 := by
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [e1, e2, min_eq_right (by linarith), max_eq_right (by linarith)]
  ext <;> simp

/-- Every parameter in the gap belongs to one of the three sides. -/
lemma gap_cases (ha : a < a') (h1 : a ≤ τ) (h2 : τ ≤ a') :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ (τ = a + (a' - a) * (s / 3) ∨ τ = a + (a' - a) * ((1 + s) / 3) ∨
      τ = a + (a' - a) * ((3 - s) / 3)) := by
  have h3 : 0 < a' - a := by linarith
  set x := (τ - a) / (a' - a) with hx
  have e : τ = a + (a' - a) * x := by rw [hx]; field_simp; ring
  have x0 : 0 ≤ x := div_nonneg (by linarith) h3.le
  have x1 : x ≤ 1 := by rw [hx, div_le_one h3]; linarith
  rcases le_total x (1 / 3) with h | h
  · exact ⟨3 * x, by linarith, by linarith, Or.inl (by rw [e]; ring)⟩
  · rcases le_total x (2 / 3) with h' | h'
    · exact ⟨3 * x - 1, by linarith, by linarith, Or.inr (Or.inl (by rw [e]; ring))⟩
    · exact ⟨3 - 3 * x, by linarith, by linarith, Or.inr (Or.inr (by rw [e]; ring))⟩

end Detour

open Classical in
/-- The boundary curve of `Reg p q J`, for positive parameters. -/
noncomputable def st (p q : ℤ → ℝ) (J : Set ℤ) (τ : ℝ) : ℝ × ℝ :=
  if h : ∃ k ∈ J, τ ∈ Ioo (p (2 * k)) (p (2 * k + 1)) then
    detour (p (2 * h.choose)) (p (2 * h.choose + 1)) (q (2 * h.choose)) (q (2 * h.choose + 1)) τ
  else (τ, 0)

variable {J : Set ℤ}

lemma st_of_notMem {τ : ℝ} (h : ∀ k ∈ J, τ ∉ Ioo (p (2 * k)) (p (2 * k + 1))) :
    st p q J τ = (τ, 0) := by
  rw [st, dite_eq_right]
  rintro ⟨k, hk, hk2⟩; exact h k hk hk2

/-- Near the cell `k` the boundary curve is the detour around this cell. -/
lemma st_eq_detour (hp : Exh p) {k : ℤ} (hk : k ∈ J) {τ : ℝ} (h1 : p (2 * k - 1) ≤ τ)
    (h2 : τ ≤ p (2 * k + 2)) :
    st p q J τ = detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1)) τ := by
  have hu : ∀ i, τ ∈ Ioo (p (2 * i)) (p (2 * i + 1)) → i = k := by
    intro i hi
    have e1 := hp.mono.lt_iff_lt.1 (h1.trans_lt hi.2)
    have e2 := hp.mono.lt_iff_lt.1 (hi.1.trans_le h2)
    omega
  by_cases h : ∃ k ∈ J, τ ∈ Ioo (p (2 * k)) (p (2 * k + 1))
  · rw [st, dite_eq_left h, hu _ h.choose_spec.2]
  · rw [st, dite_eq_right h]
    have h3 : τ ∉ Ioo (p (2 * k)) (p (2 * k + 1)) := fun h3 => h ⟨k, hk, h3⟩
    have h4 := hp.mono (by omega : 2 * k < 2 * k + 1)
    rcases le_or_gt τ (p (2 * k)) with h5 | h5
    · rw [detour_left h4 h5]
    · rw [detour_right h4 (not_lt.1 fun h6 => h3 ⟨h5, h6⟩)]

/-- The boundary points of `Reg p q J` with positive first coordinate. -/
def Bd (p q : ℤ → ℝ) (J : Set ℤ) : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 ∧
    ((∃ k ∈ J, x.1 = ln p q (2 * k) x.2 ∨ x.1 = ln p q (2 * k + 1) x.2 ∨
        (x.2 = 1 ∧ q (2 * k) < x.1 ∧ x.1 < q (2 * k + 1))) ∨
      (x.2 = 0 ∧ ∀ k ∈ J, x.1 ∉ Ioo (p (2 * k)) (p (2 * k + 1))))}

lemma st_mem (hp : Exh p) (hq : Exh q) {τ : ℝ} (hτ : 0 < τ) : st p q J τ ∈ Bd p q J := by
  by_cases h : ∃ k ∈ J, τ ∈ Ioo (p (2 * k)) (p (2 * k + 1))
  · obtain ⟨k, hk, h1, h2⟩ := h
    have m1 := hp.mono (by omega : 2 * k - 1 < 2 * k)
    have m2 := hp.mono (by omega : 2 * k + 1 < 2 * k + 2)
    have m3 := hp.mono (by omega : 2 * k < 2 * k + 1)
    have m4 := hq.mono (by omega : 2 * k < 2 * k + 1)
    rw [st_eq_detour hp hk (by linarith) (by linarith)]
    obtain ⟨s, s0, s1, rfl | rfl | rfl⟩ := gap_cases m3 h1.le h2.le
    · rw [detour_one m3 s0 s1]
      exact ⟨ln_pos hp hq s0 s1 (2 * k), s0, s1, Or.inl ⟨k, hk, Or.inl rfl⟩⟩
    · rw [detour_two m3 s0 s1]
      have hx : 0 < q (2 * k) + (q (2 * k + 1) - q (2 * k)) * s := by
        nlinarith [hq.pos (2 * k), mul_nonneg (sub_pos.2 m4).le s0]
      refine ⟨hx, zero_le_one, le_rfl, Or.inl ⟨k, hk, ?_⟩⟩
      simp only [ln_one]
      rcases s0.eq_or_lt with h | h
      · left; rw [← h]; simp
      · rcases s1.eq_or_lt with h' | h'
        · right; left; rw [h']; ring
        · right; right; refine ⟨trivial, ?_, ?_⟩ <;> nlinarith
    · rw [detour_three m3 s0 s1]
      exact ⟨ln_pos hp hq s0 s1 (2 * k + 1), s0, s1, Or.inl ⟨k, hk, Or.inr (Or.inl rfl)⟩⟩
  · push Not at h
    rw [st_of_notMem h]
    exact ⟨hτ, le_rfl, zero_le_one, Or.inr ⟨rfl, h⟩⟩

lemma st_gap {k : ℤ} (hp : Exh p) (hk : k ∈ J) {τ : ℝ} (h1 : p (2 * k) ≤ τ)
    (h2 : τ ≤ p (2 * k + 1)) :
    st p q J τ = detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1)) τ :=
  st_eq_detour hp hk ((hp.mono.monotone (by omega)).trans h1)
    (h2.trans (hp.mono.monotone (by omega)))

lemma st_surj (hp : Exh p) {x : ℝ × ℝ} (hx : x ∈ Bd p q J) :
    ∃ τ, 0 < τ ∧ st p q J τ = x := by
  obtain ⟨t, δ⟩ := x
  obtain ⟨h1, h2, h3, ⟨k, hk, h4⟩ | ⟨h4, h5⟩⟩ := hx
  · simp only at h1 h2 h3 h4
    have m3 := hp.mono (by omega : 2 * k < 2 * k + 1)
    have hpk := hp.pos (2 * k)
    have gen : ∀ s, 0 ≤ s → s ≤ 1 → 0 < p (2 * k) + (p (2 * k + 1) - p (2 * k)) * s ∧
        st p q J (p (2 * k) + (p (2 * k + 1) - p (2 * k)) * s) =
          detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1))
            (p (2 * k) + (p (2 * k + 1) - p (2 * k)) * s) := by
      intro s s0 s1
      have e1 : 0 ≤ (p (2 * k + 1) - p (2 * k)) * s := mul_nonneg (by linarith) s0
      have e2 : (p (2 * k + 1) - p (2 * k)) * s ≤ (p (2 * k + 1) - p (2 * k)) * 1 := by
        gcongr
      exact ⟨by linarith, st_gap hp hk (by linarith) (by linarith)⟩
    rcases h4 with h4 | h4 | ⟨rfl, h5, h6⟩
    · obtain ⟨g1, g2⟩ := gen (δ / 3) (by linarith) (by linarith)
      exact ⟨_, g1, by rw [g2, detour_one m3 h2 h3, h4]; rfl⟩
    · obtain ⟨g1, g2⟩ := gen ((3 - δ) / 3) (by linarith) (by linarith)
      exact ⟨_, g1, by rw [g2, detour_three m3 h2 h3, h4]; rfl⟩
    · have hd : 0 < q (2 * k + 1) - q (2 * k) := by linarith
      have s0 : 0 ≤ (t - q (2 * k)) / (q (2 * k + 1) - q (2 * k)) := div_nonneg (by linarith) hd.le
      have s1 : (t - q (2 * k)) / (q (2 * k + 1) - q (2 * k)) ≤ 1 := by
        rw [div_le_one hd]; linarith
      obtain ⟨g1, g2⟩ := gen ((1 + (t - q (2 * k)) / (q (2 * k + 1) - q (2 * k))) / 3)
        (by linarith) (by linarith)
      refine ⟨_, g1, ?_⟩
      rw [g2, detour_two m3 s0 s1]
      ext
      · simp only; field_simp; ring
      · rfl
  · simp only at h1 h4 h5
    exact ⟨t, h1, by rw [st_of_notMem h5, h4]⟩

/-- Positions of boundary points in the detour. -/
lemma detour_inj {k : ℤ} (hp : Exh p) (hq : Exh q) :
    InjOn (detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1)))
      (Icc (p (2 * k)) (p (2 * k + 1))) := by
  intro x hx y hy hxy
  have m3 := hp.mono (by omega : 2 * k < 2 * k + 1)
  have m4 := hq.mono (by omega : 2 * k < 2 * k + 1)
  have hl : ∀ s, 0 ≤ s → s ≤ 1 → p (2 * k) + (q (2 * k) - p (2 * k)) * s <
      p (2 * k + 1) + (q (2 * k + 1) - p (2 * k + 1)) * s := fun s s0 s1 =>
    ln_strictMono hp hq s0 s1 (by omega : 2 * k < 2 * k + 1)
  have hd : 0 < q (2 * k + 1) - q (2 * k) := by linarith
  obtain ⟨s, s0, s1, hs⟩ := gap_cases m3 hx.1 hx.2
  obtain ⟨s', s0', s1', hs'⟩ := gap_cases m3 hy.1 hy.2
  rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl
  · rw [detour_one m3 s0 s1, detour_one m3 s0' s1', Prod.mk.injEq] at hxy
    rw [hxy.2]
  · rw [detour_one m3 s0 s1, detour_two m3 s0' s1', Prod.mk.injEq] at hxy
    obtain ⟨e1, rfl⟩ := hxy
    have : (q (2 * k + 1) - q (2 * k)) * s' = 0 := by linarith
    rw [(mul_eq_zero.1 this).resolve_left hd.ne']; ring
  · rw [detour_one m3 s0 s1, detour_three m3 s0' s1', Prod.mk.injEq] at hxy
    obtain ⟨e1, rfl⟩ := hxy
    exact absurd e1 (hl s s0 s1).ne
  · rw [detour_two m3 s0 s1, detour_one m3 s0' s1', Prod.mk.injEq] at hxy
    obtain ⟨e1, rfl⟩ := hxy
    have : (q (2 * k + 1) - q (2 * k)) * s = 0 := by linarith
    rw [(mul_eq_zero.1 this).resolve_left hd.ne']; ring
  · rw [detour_two m3 s0 s1, detour_two m3 s0' s1', Prod.mk.injEq] at hxy
    have : (q (2 * k + 1) - q (2 * k)) * s = (q (2 * k + 1) - q (2 * k)) * s' := by linarith [hxy.1]
    rw [mul_left_cancel₀ hd.ne' this]
  · rw [detour_two m3 s0 s1, detour_three m3 s0' s1', Prod.mk.injEq] at hxy
    obtain ⟨e1, rfl⟩ := hxy
    have : (q (2 * k + 1) - q (2 * k)) * (1 - s) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hd.ne'
    rw [show s = 1 by linarith]; ring
  · rw [detour_three m3 s0 s1, detour_one m3 s0' s1', Prod.mk.injEq] at hxy
    obtain ⟨e1, rfl⟩ := hxy
    exact absurd e1.symm (hl s s0 s1).ne
  · rw [detour_three m3 s0 s1, detour_two m3 s0' s1', Prod.mk.injEq] at hxy
    obtain ⟨e1, rfl⟩ := hxy
    have : (q (2 * k + 1) - q (2 * k)) * (1 - s') = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hd.ne'
    rw [show s' = 1 by linarith]; ring
  · rw [detour_three m3 s0 s1, detour_three m3 s0' s1', Prod.mk.injEq] at hxy
    rw [hxy.2]

/-- A point of the closed cell `k`. -/
lemma detour_mem {k : ℤ} (hp : Exh p) (hq : Exh q) {τ : ℝ} (hτ : τ ∈ Ioo (p (2 * k)) (p (2 * k + 1)))
    {t δ : ℝ} (h : detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1)) τ = (t, δ)) :
    0 < δ ∧ δ ≤ 1 ∧ ln p q (2 * k) δ ≤ t ∧ t ≤ ln p q (2 * k + 1) δ := by
  have m3 := hp.mono (by omega : 2 * k < 2 * k + 1)
  have m4 := hq.mono (by omega : 2 * k < 2 * k + 1)
  have hd : 0 < p (2 * k + 1) - p (2 * k) := by linarith
  obtain ⟨s, s0, s1, rfl | rfl | rfl⟩ := gap_cases m3 hτ.1.le hτ.2.le
  · rw [detour_one m3 s0 s1, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨lt_of_le_of_ne s0 fun h => ?_, s1, le_rfl,
      (ln_strictMono hp hq s0 s1 (by omega : 2 * k < 2 * k + 1)).le⟩
    have := hτ.1; rw [← h] at this; simp at this
  · rw [detour_two m3 s0 s1, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ln_one]
    refine ⟨one_pos, le_rfl, ?_, ?_⟩ <;> nlinarith
  · rw [detour_three m3 s0 s1, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨lt_of_le_of_ne s0 fun h => ?_, s1,
      (ln_strictMono hp hq s0 s1 (by omega : 2 * k < 2 * k + 1)).le, le_rfl⟩
    have := hτ.2; rw [← h] at this; simp at this

lemma st_injOn (hp : Exh p) (hq : Exh q) : InjOn (st p q J) (Ioi 0) := by
  intro x _ y _ hxy
  by_cases h : ∃ k ∈ J, x ∈ Ioo (p (2 * k)) (p (2 * k + 1)) <;>
    by_cases h' : ∃ k ∈ J, y ∈ Ioo (p (2 * k)) (p (2 * k + 1))
  · obtain ⟨k, hk, h1⟩ := h
    obtain ⟨k', hk', h1'⟩ := h'
    rw [st_gap hp hk h1.1.le h1.2.le, st_gap hp hk' h1'.1.le h1'.2.le] at hxy
    rcases hz : detour (p (2 * k)) (p (2 * k + 1)) (q (2 * k)) (q (2 * k + 1)) x with ⟨t, δ⟩
    obtain ⟨a1, a2, a3, a4⟩ := detour_mem hp hq h1 hz
    obtain ⟨-, -, b3, b4⟩ := detour_mem hp hq h1' (hxy.symm.trans hz)
    have hm := ln_strictMono hp hq a1.le a2
    have e1 := hm.le_iff_le.1 (a3.trans b4)
    have e2 := hm.le_iff_le.1 (b3.trans a4)
    obtain rfl : k = k' := by omega
    exact detour_inj hp hq (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h1') hxy
  · obtain ⟨k, hk, h1⟩ := h
    push Not at h'
    rw [st_gap hp hk h1.1.le h1.2.le, st_of_notMem h'] at hxy
    exact absurd (detour_mem hp hq h1 hxy).1 (lt_irrefl _)
  · obtain ⟨k, hk, h1⟩ := h'
    push Not at h
    rw [st_gap hp hk h1.1.le h1.2.le, st_of_notMem h] at hxy
    exact absurd (detour_mem hp hq h1 hxy.symm).1 (lt_irrefl _)
  · push Not at h h'
    rw [st_of_notMem h, st_of_notMem h'] at hxy
    exact congrArg Prod.fst hxy

lemma Bd_notMem_Reg (hp : Exh p) (hq : Exh q) {x : ℝ × ℝ} (hx : x ∈ Bd p q J) :
    x ∉ Reg p q J := by
  obtain ⟨t, δ⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := hx
  simp only at h1 h2 h3 h4
  rintro (h5 | ⟨-, h6, k', hk', h7, h8⟩)
  · exact absurd h5 (not_lt.2 h2)
  simp only at h6 h7 h8
  rcases h4 with ⟨k, hk, h4⟩ | ⟨h4, h5⟩
  · have hm := ln_strictMono hp hq h2 h3
    rcases h4 with h4 | h4 | h4
    · rw [h4] at h7 h8
      have e1 := hm.lt_iff_lt.1 h7
      have e2 := hm.lt_iff_lt.1 h8
      omega
    · rw [h4] at h7 h8
      have e1 := hm.lt_iff_lt.1 h7
      have e2 := hm.lt_iff_lt.1 h8
      omega
    · linarith [h4.1]
  · subst h4
    exact h5 k' hk' ⟨by simpa using h7, by simpa using h8⟩

end ConstantinescuSewing
