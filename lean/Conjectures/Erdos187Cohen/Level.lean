import Conjectures.Erdos187Cohen.Basic

/-!
# Geometry of one level

One level rounds an integer to a grid, places it on several circles of geometrically growing
periods and records a box together with a band of the squared distance from the origin.
-/

namespace Erdos187Cohen

open Finset

/-- Parameters of one level.  The grid is `B`, the smallest circle has length `2 * H * S * q`
grid units, there are `D` circles, and each circle is divided into `2 * H` arcs. -/
structure Lv where
  B : ℕ
  S : ℕ
  q : ℕ
  D : ℕ
  H : ℕ
  M : ℕ
  L : ℕ

namespace Lv

/-- The conditions on the parameters which are used in the geometry. -/
structure Ok (V : Lv) : Prop where
  B : 0 < V.B
  S : 0 < V.S
  q : 1 < V.q
  D : 0 < V.D
  H : 0 < V.H
  M : 0 < V.M
  L : 0 < V.L
  err : V.D * V.q ≤ 2 * V.H * V.S

variable (V : Lv)

/-- The arc index before reduction. -/
def z (r : ℕ) (n : ℤ) : ℤ := n / ((V.B * (V.S * V.q ^ r) : ℕ) : ℤ)

/-- The length of circle `r` in grid units. -/
def Q (r : ℕ) : ℕ := 2 * V.H * (V.S * V.q ^ r)

/-- The integer removed to center the representative. -/
def wind (r : ℕ) (n : ℤ) : ℤ := (V.z r n + V.H) / (2 * V.H : ℕ)

/-- The centered rounded coordinate. -/
noncomputable def y (r : ℕ) (n : ℤ) : ℝ := ((n / (V.B : ℤ) : ℤ) : ℝ) / V.Q r - V.wind r n

/-- The coordinate before rounding, with the same lift. -/
noncomputable def w (r : ℕ) (n : ℤ) : ℝ := (n : ℝ) / (V.B * V.Q r) - V.wind r n

/-- The band of the squared norm. -/
noncomputable def nrm (n : ℤ) : ℤ := ⌊(V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, V.y r n ^ 2⌋

/-- The box. -/
def box (n : ℤ) (r : ℕ) : ℤ := if r ∈ Icc 1 V.D then V.z r n % (2 * V.H : ℕ) else 0

/-- The key of the sparse bit. -/
noncomputable def key (n : ℤ) : (ℕ → ℤ) × ℤ := (V.box n, V.nrm n)

variable {V}

theorem ediv_real {m : ℕ} (hm : 0 < m) (n : ℤ) :
    ((n / (m : ℤ) : ℤ) : ℝ) * m ≤ n ∧ (n : ℝ) < (((n / (m : ℤ) : ℤ) : ℝ) + 1) * m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  constructor
  · exact_mod_cast Int.ediv_mul_le n hm'.ne'
  · exact_mod_cast Int.lt_ediv_add_one_mul_self n hm'

theorem Q_pos (h : V.Ok) (r : ℕ) : 0 < V.Q r := by
  have := h.S; have := h.q; have := h.H
  unfold Q; positivity

theorem two_H_w (h : V.Ok) (r : ℕ) (n : ℤ) :
    ∃ e : ℝ, 0 ≤ e ∧ e < 1 ∧
      2 * V.H * V.w r n = ((V.z r n + V.H) % (2 * V.H : ℕ) : ℤ) - V.H + e := by
  have hB := h.B; have hS := h.S; have hq := h.q; have hH := h.H
  have hm : 0 < V.B * (V.S * V.q ^ r) := by positivity
  obtain ⟨h1, h2⟩ := ediv_real hm n
  refine ⟨(n : ℝ) / ((V.B * (V.S * V.q ^ r) : ℕ) : ℝ) - V.z r n, ?_, ?_, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ (by exact_mod_cast hm)]; exact h1
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hm), add_comm]; exact h2
  · have h3 : ((V.z r n + V.H) % (2 * V.H : ℕ) : ℤ) =
        V.z r n + V.H - (2 * V.H : ℕ) * V.wind r n := by
      unfold wind; rw [Int.emod_def]
    rw [h3]
    have : (V.H : ℝ) ≠ 0 := by positivity
    have : (V.B : ℝ) ≠ 0 := by positivity
    have : (V.S : ℝ) ≠ 0 := by positivity
    have : (V.q : ℝ) ≠ 0 := by positivity
    unfold w Q
    push_cast
    field_simp
    ring

theorem abs_w_le (h : V.Ok) (r : ℕ) (n : ℤ) : |V.w r n| ≤ 1 / 2 := by
  obtain ⟨e, h0, h1, h2⟩ := two_H_w h r n
  have hH := h.H
  have hH' : (0 : ℝ) < V.H := by exact_mod_cast hH
  have h3 : 0 ≤ (V.z r n + V.H) % (2 * V.H : ℕ) := Int.emod_nonneg _ (by positivity)
  have h4 : (V.z r n + V.H) % (2 * V.H : ℕ) + 1 ≤ (2 * V.H : ℕ) :=
    Int.emod_lt_of_pos _ (by positivity)
  have h3' : (0 : ℝ) ≤ ((V.z r n + V.H) % (2 * V.H : ℕ) : ℤ) := by exact_mod_cast h3
  have h4' : (((V.z r n + V.H) % (2 * V.H : ℕ) : ℤ) : ℝ) + 1 ≤ 2 * V.H := by exact_mod_cast h4
  rw [abs_le]
  constructor <;> nlinarith

theorem w_sub_lt (h : V.Ok) {r : ℕ} {n n' : ℤ}
    (hz : V.z r n % (2 * V.H : ℕ) = V.z r n' % (2 * V.H : ℕ)) :
    |V.w r n - V.w r n'| < 1 / (2 * V.H) := by
  obtain ⟨e, h0, h1, h2⟩ := two_H_w h r n
  obtain ⟨e', h0', h1', h2'⟩ := two_H_w h r n'
  have hH' : (0 : ℝ) < V.H := by exact_mod_cast h.H
  have h3 : (V.z r n + V.H) % (2 * V.H : ℕ) = (V.z r n' + V.H) % (2 * V.H : ℕ) :=
    Int.ModEq.add_right _ hz
  rw [h3] at h2
  rw [lt_div_iff₀ (by positivity)]
  have : |V.w r n - V.w r n'| * (2 * V.H) = |e - e'| := by
    rw [← abs_of_pos (show (0 : ℝ) < 2 * V.H by positivity), ← abs_mul]
    congr 1; linarith
  rw [this, abs_lt]
  constructor <;> linarith

/-- The rounding error in grid units. -/
noncomputable def del (V : Lv) (n : ℤ) : ℝ := (n : ℝ) / V.B - ((n / (V.B : ℤ) : ℤ) : ℝ)

theorem del_nonneg (h : V.Ok) (n : ℤ) : 0 ≤ V.del n := by
  have := (ediv_real h.B n).1
  have hB : (0 : ℝ) < V.B := by exact_mod_cast h.B
  unfold del; rw [sub_nonneg, le_div_iff₀ hB]; exact this

theorem del_lt_one (h : V.Ok) (n : ℤ) : V.del n < 1 := by
  have := (ediv_real h.B n).2
  have hB : (0 : ℝ) < V.B := by exact_mod_cast h.B
  unfold del; rw [sub_lt_iff_lt_add, div_lt_iff₀ hB, add_comm]; exact this

theorem y_eq (h : V.Ok) (r : ℕ) (n : ℤ) : V.y r n = V.w r n - V.del n / V.Q r := by
  have hB : (V.B : ℝ) ≠ 0 := by have := h.B; positivity
  have hQ : (V.Q r : ℝ) ≠ 0 := by have := Q_pos h r; positivity
  unfold y w del; field_simp; ring

theorem Q_ge (h : V.Ok) {r : ℕ} (hr : r ∈ Icc 1 V.D) : (V.D : ℝ) * V.q ^ 2 ≤ V.Q r := by
  have h1 := (mem_Icc.1 hr).1
  have h2 := h.err
  have : V.D * V.q ^ 2 ≤ V.Q r := by
    unfold Q
    calc V.D * V.q ^ 2 = (V.D * V.q) * V.q ^ 1 := by ring
      _ ≤ (2 * V.H * V.S) * V.q ^ r := by
          gcongr
          exact h.q.le
      _ = _ := by ring
  exact_mod_cast this

/-- Rounding changes the scaled squared norm by at most one. -/
theorem norm_err (h : V.Ok) (n : ℤ) :
    |(V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, V.w r n ^ 2 -
      (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, V.y r n ^ 2| ≤ 1 := by
  have hq : (0 : ℝ) < V.q := by have := h.q; positivity
  have hD : (0 : ℝ) < V.D := by exact_mod_cast h.D
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
  have h1 : |∑ r ∈ Icc 1 V.D, (V.w r n ^ 2 - V.y r n ^ 2)| ≤
      ∑ r ∈ Icc 1 V.D, 1 / ((V.D : ℝ) * V.q ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
    have hQ := Q_ge h hr
    have hQ0 : (0 : ℝ) < V.Q r := by exact_mod_cast Q_pos h r
    have hQ2 : (2 : ℝ) ≤ V.Q r := by
      have : 2 ≤ V.Q r := by
        have := h.S; have := h.q; have := h.H
        unfold Q
        have h5 : 0 < V.H * (V.S * V.q ^ r) := by positivity
        nlinarith
      exact_mod_cast this
    have h2 := abs_w_le h r n
    have h3 := del_nonneg h n
    have h4 := del_lt_one h n
    have h5 : V.del n / V.Q r ≤ 1 / V.Q r := by gcongr
    have h6 : 0 ≤ V.del n / V.Q r := by positivity
    have h7 : 1 / (V.Q r : ℝ) ≤ 1 / ((V.D : ℝ) * V.q ^ 2) := by gcongr
    have h8 : 1 / (V.Q r : ℝ) ≤ 1 / 2 := by gcongr
    rw [y_eq h]
    have h9 : V.w r n ^ 2 - (V.w r n - V.del n / V.Q r) ^ 2 =
        V.del n / V.Q r * (2 * V.w r n - V.del n / V.Q r) := by ring
    rw [h9, abs_mul, abs_of_nonneg h6]
    by_cases hw : |2 * V.w r n - V.del n / V.Q r| ≤ 1
    · calc _ ≤ V.del n / V.Q r * 1 := by gcongr
        _ ≤ _ := by linarith
    · -- the bound `3 / 2` with a half
      have hz := abs_le.1 h2
      -- use that the rounded coordinate is also at least `-1/2`
      exfalso
      apply hw
      have hy : -(1 / 2) ≤ V.w r n - V.del n / V.Q r := by
        rw [← y_eq h]
        have hS := h.S; have hq' := h.q; have hH := h.H
        have hB := h.B
        have hm : 0 < V.S * V.q ^ r := by positivity
        obtain ⟨g1, g2⟩ := ediv_real hm (n / (V.B : ℤ))
        have e1 : n / (V.B : ℤ) / ((V.S * V.q ^ r : ℕ) : ℤ) = V.z r n := by
          unfold z; rw [Int.ediv_ediv_of_nonneg (by positivity)]; push_cast; rfl
        rw [e1] at g1
        have e2 : (2 * V.H : ℕ) * V.wind r n ≤ V.z r n + V.H :=
          Int.mul_ediv_self_le (by positivity)
        have e3 : (2 * V.H * V.wind r n : ℝ) ≤ V.z r n + V.H := by exact_mod_cast e2
        have hm' : (0 : ℝ) < ((V.S * V.q ^ r : ℕ) : ℝ) := by exact_mod_cast hm
        have hH' : (0 : ℝ) < V.H := by exact_mod_cast hH
        have e4 : (V.z r n : ℝ) / (2 * V.H) ≤ ((n / (V.B : ℤ) : ℤ) : ℝ) / V.Q r := by
          have : (V.Q r : ℝ) = 2 * V.H * ((V.S * V.q ^ r : ℕ) : ℝ) := by
            unfold Q; push_cast; ring
          rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have e5 : (V.wind r n : ℝ) - 1 / 2 ≤ (V.z r n : ℝ) / (2 * V.H) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        unfold y; linarith
      rw [abs_le]
      constructor <;> linarith
  calc (V.q : ℝ) ^ 2 * |∑ r ∈ Icc 1 V.D, (V.w r n ^ 2 - V.y r n ^ 2)|
      ≤ (V.q : ℝ) ^ 2 * ∑ r ∈ Icc 1 V.D, 1 / ((V.D : ℝ) * V.q ^ 2) := by gcongr
    _ = 1 := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; field_simp

end Lv

/-! ### Two elementary facts on quadratic functions -/

theorem quad_sep {α β γ f : ℝ} (hα : 0 ≤ α) (u : Fin 13 → ℝ) (hu : ∀ i j, i < j → u i < u j)
    (h1 : ∀ i, f - 1 ≤ α * u i ^ 2 + β * u i + γ ∧ α * u i ^ 2 + β * u i + γ < f + 2)
    (h2 : ∀ i j, i < j → 1 / 9 ≤ α * (u j - u i) ^ 2) : False := by
  set σ := Real.sqrt α
  have hσ : σ ^ 2 = α := Real.sq_sqrt hα
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg α
  have step : ∀ i j, i < j → 1 / 3 ≤ σ * (u j - u i) := by
    intro i j hij
    have h3 := h2 i j hij
    have h4 : 0 ≤ σ * (u j - u i) := mul_nonneg hσ0 (by linarith [hu i j hij])
    have h5 : (1 / 3 : ℝ) ^ 2 ≤ (σ * (u j - u i)) ^ 2 := by rw [mul_pow, hσ]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) h4 (by norm_num)).1 h5
  have a : 2 ≤ σ * (u 6 - u 0) := by
    linarith [step 0 1 (by decide), step 1 2 (by decide), step 2 3 (by decide),
      step 3 4 (by decide), step 4 5 (by decide), step 5 6 (by decide)]
  have b : 2 ≤ σ * (u 12 - u 6) := by
    linarith [step 6 7 (by decide), step 7 8 (by decide), step 8 9 (by decide),
      step 9 10 (by decide), step 10 11 (by decide), step 11 12 (by decide)]
  have hx := h1 0
  have hy := h1 6
  have hz := h1 12
  have p1 := hu 0 6 (by decide)
  have p2 := hu 6 12 (by decide)
  have c : 4 ≤ α * ((u 12 - u 6) * (u 6 - u 0)) := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ (σ * (u 12 - u 6)) * (σ * (u 6 - u 0)) := by gcongr
      _ = _ := by rw [← hσ]; ring
  set x := u 0
  set y := u 6
  set w := u 12
  have id1 : (w - y) * (α * x ^ 2 + β * x + γ) + (y - x) * (α * w ^ 2 + β * w + γ) -
      (w - x) * (α * y ^ 2 + β * y + γ) = α * ((w - y) * (y - x)) * (w - x) := by ring
  have g1 : (w - y) * (α * x ^ 2 + β * x + γ) ≤ (w - y) * (f + 2) :=
    mul_le_mul_of_nonneg_left hx.2.le (by linarith)
  have g2 : (y - x) * (α * w ^ 2 + β * w + γ) ≤ (y - x) * (f + 2) :=
    mul_le_mul_of_nonneg_left hz.2.le (by linarith)
  have g3 : (w - x) * (f - 1) ≤ (w - x) * (α * y ^ 2 + β * y + γ) :=
    mul_le_mul_of_nonneg_left hy.1 (by linarith)
  have g4 : 4 * (w - x) ≤ α * ((w - y) * (y - x)) * (w - x) :=
    mul_le_mul_of_nonneg_right c (by linarith)
  nlinarith

theorem quad_mid {a b c x y t : ℝ} (ha : 0 ≤ a) (h : (x ≤ y ∧ y ≤ t) ∨ (t ≤ y ∧ y ≤ x)) :
    a * y ^ 2 + b * y + c ≤ max (a * x ^ 2 + b * x + c) (a * t ^ 2 + b * t + c) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hcon
  have e1 : 0 < (y - x) * (a * (y + x) + b) := by nlinarith
  have e2 : 0 < (y - t) * (a * (y + t) + b) := by nlinarith
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have p1 : 0 < y - x := lt_of_le_of_ne (by linarith) (by rintro h; rw [← h] at e1; simp at e1)
    have p2 : 0 < t - y := lt_of_le_of_ne (by linarith) (by
      rintro h; have : y - t = 0 := by linarith
      rw [this] at e2; simp at e2)
    have q1 : 0 < a * (y + x) + b := (pos_iff_pos_of_mul_pos e1).1 p1
    have q2 : a * (y + t) + b < 0 := by nlinarith
    nlinarith
  · have p1 : 0 < x - y := lt_of_le_of_ne (by linarith) (by
      rintro h; have : y - x = 0 := by linarith
      rw [this] at e1; simp at e1)
    have p2 : 0 < y - t := lt_of_le_of_ne (by linarith) (by rintro h; rw [← h] at e2; simp at e2)
    have q1 : a * (y + x) + b < 0 := by nlinarith
    have q2 : 0 < a * (y + t) + b := by nlinarith
    nlinarith

theorem quad_alt {a b c : ℝ} (ha : 0 ≤ a) {I : Fin 5 → ℝ} (hI : Monotone I ∨ Antitone I) {f : ℤ}
    (h0 : ⌊a * I 0 ^ 2 + b * I 0 + c⌋ = f) (h1 : ⌊a * I 1 ^ 2 + b * I 1 + c⌋ ≠ f)
    (h2 : ⌊a * I 2 ^ 2 + b * I 2 + c⌋ = f) (h3 : ⌊a * I 3 ^ 2 + b * I 3 + c⌋ ≠ f)
    (h4 : ⌊a * I 4 ^ 2 + b * I 4 + c⌋ = f) : False := by
  have mid : ∀ i j k : Fin 5, i ≤ j → j ≤ k → a * I j ^ 2 + b * I j + c ≤
      max (a * I i ^ 2 + b * I i + c) (a * I k ^ 2 + b * I k + c) := by
    intro i j k hij hjk
    apply quad_mid ha
    rcases hI with h | h
    · exact Or.inl ⟨h hij, h hjk⟩
    · exact Or.inr ⟨h hjk, h hij⟩
  have m1 := mid 0 1 2 (by decide) (by decide)
  have m2 := mid 1 2 3 (by decide) (by decide)
  have m3 := mid 2 3 4 (by decide) (by decide)
  set G := fun i => a * I i ^ 2 + b * I i + c
  have f1 : ⌊G 1⌋ ≤ f := by
    have := Int.floor_mono m1
    rcases max_choice (G 0) (G 2) with h | h
    · change ⌊G 1⌋ ≤ ⌊max (G 0) (G 2)⌋ at this; rw [h] at this; exact this.trans h0.le
    · change ⌊G 1⌋ ≤ ⌊max (G 0) (G 2)⌋ at this; rw [h] at this; exact this.trans h2.le
  have f3 : ⌊G 3⌋ ≤ f := by
    have := Int.floor_mono m3
    rcases max_choice (G 2) (G 4) with h | h
    · change ⌊G 3⌋ ≤ ⌊max (G 2) (G 4)⌋ at this; rw [h] at this; exact this.trans h2.le
    · change ⌊G 3⌋ ≤ ⌊max (G 2) (G 4)⌋ at this; rw [h] at this; exact this.trans h4.le
  have l1 : ⌊G 1⌋ < f := lt_of_le_of_ne f1 h1
  have l3 : ⌊G 3⌋ < f := lt_of_le_of_ne f3 h3
  have := Int.floor_mono m2
  change ⌊G 2⌋ ≤ ⌊max (G 1) (G 3)⌋ at this
  have h2' : ⌊G 2⌋ = f := h2
  rcases max_choice (G 1) (G 3) with h | h <;> rw [h] at this <;> omega

end Erdos187Cohen
