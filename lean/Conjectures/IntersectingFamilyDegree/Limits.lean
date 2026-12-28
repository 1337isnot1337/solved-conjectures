import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The limit arguments

The normalized parameters of a hypothetical sequence of counterexamples satisfy inequalities that
are incompatible in the limit. Limits are taken along an ultrafilter on the natural numbers.
-/

open Filter Topology

namespace IntersectingFamilyDegree

/-- A bounded real sequence converges along an ultrafilter. -/
lemma exists_lim (U : Ultrafilter ℕ) {x : ℕ → ℝ} {a b : ℝ} (h : ∀ i, a ≤ x i ∧ x i ≤ b) :
    ∃ L, a ≤ L ∧ L ≤ b ∧ Tendsto x U (𝓝 L) := by
  obtain ⟨L, hL, h1⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds (U.map x)
    (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' h)))
  exact ⟨L, hL.1, hL.2, h1⟩

lemma tendsto_one_div {f : Filter ℕ} (hf : f ≤ atTop) {x : ℕ → ℝ} (h : ∀ i : ℕ, (i : ℝ) + 1 ≤ x i) :
    Tendsto (fun i => 1 / x i) f (𝓝 0) := by
  refine squeeze_zero (fun i => ?_) (fun i => ?_)
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hf)
  · have := h i; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; exact one_div_nonneg.2 (by linarith)
  · exact one_div_le_one_div_of_le (by positivity) (h i)

/-- The parameters of a counterexample with a large difference `n - 2k`. -/
structure LargeData (c D ε : ℝ) (i : ℕ) (n k p u W S θ y : ℝ) : Prop where
  n_ge : (i : ℝ) + 1 ≤ n
  m_ge : (i : ℝ) + 1 ≤ n - 2 * k
  a_ge : 1 / c ≤ k / n
  p_le : p ≤ k / n
  p_ge : k / n * (1 - D / n) ≤ p
  u_nonneg : 0 ≤ u
  u_lt : ε < 1 - p - u
  W_nonneg : 0 ≤ W
  W_le : W ≤ p * (1 - p)
  W_eq : W = k / n * ((n - 1) / (n - k)) * S
  W_ge : p * (1 - p) - W ≤ D / (n - 2 * k)
  S_le : S ≤ u * (D + 2) + (D + 2) ^ 2 / n
  θ_eq : θ = -1 ∨ θ = 0 ∨ θ = 1
  θ_near : (y - θ) ^ 2 * (k / n * (1 - k / n)) ≤ 4 * (p * (1 - p) - W)
  y_near : |y - (n - 1) / (n - k) * u| ≤ 2 * ((D + 2) / n)

theorem large_absurd {c D ε : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hε : 0 < ε)
    (n k p u W S θ y : ℕ → ℝ)
    (h : ∀ i, LargeData c D ε i (n i) (k i) (p i) (u i) (W i) (S i) (θ i) (y i)) : False := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc1 : 0 < 1 / c := by positivity
  have hn0 : ∀ i, 0 < n i := fun i => by
    have := (h i).n_ge; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have ha2 : ∀ i, k i / n i ≤ 1 / 2 := fun i => by
    have := (h i).m_ge; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [div_le_div_iff₀ (hn0 i) (by norm_num)]; linarith
  obtain ⟨a, ha1, ha3, ta⟩ := exists_lim U (x := fun i => k i / n i) fun i => ⟨(h i).a_ge, ha2 i⟩
  have tn := tendsto_one_div hU fun i => (h i).n_ge
  have tm := tendsto_one_div hU fun i => (h i).m_ge
  have tp : Tendsto p U (𝓝 a) := by
    have t1 : Tendsto (fun i => k i / n i * (1 - D * (1 / n i))) U (𝓝 (a * (1 - D * 0))) :=
      ta.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul tn))
    rw [mul_zero, sub_zero, mul_one] at t1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le t1 ta (fun i => ?_) fun i => (h i).p_le
    have := (h i).p_ge
    simpa only [mul_one_div] using this
  have hpn : ∀ i, 0 ≤ p i * (1 - p i) := fun i => (h i).W_nonneg.trans (h i).W_le
  obtain ⟨v, hv0, -, tu⟩ := exists_lim U (x := u) (a := 0) (b := 1 + |1 / c| + D + 1) fun i => by
    refine ⟨(h i).u_nonneg, ?_⟩
    have h1 := (h i).u_lt
    have h2 : 0 ≤ p i := by
      by_contra h2
      push Not at h2
      have := hpn i
      nlinarith
    have := abs_nonneg (1 / c)
    linarith
  have tpp : Tendsto (fun i => p i * (1 - p i)) U (𝓝 (a * (1 - a))) :=
    tp.mul (tendsto_const_nhds.sub tp)
  have te : Tendsto (fun i => p i * (1 - p i) - W i) U (𝓝 0) := by
    refine squeeze_zero (fun i => sub_nonneg.2 (h i).W_le) (fun i => (h i).W_ge) ?_
    have := (tendsto_const_nhds (x := D)).mul tm
    simpa only [mul_one_div, mul_zero] using this
  have tW : Tendsto W U (𝓝 (a * (1 - a))) := by
    have := tpp.sub te
    simpa using this
  -- the factor `(n-1)/(n-k)`
  have h1a : (1 : ℝ) - a ≠ 0 := by linarith
  have tr : Tendsto (fun i => (n i - 1) / (n i - k i)) U (𝓝 (1 / (1 - a))) := by
    have t1 : Tendsto (fun i => (1 - 1 / n i) / (1 - k i / n i)) U (𝓝 ((1 - 0) / (1 - a))) :=
      (tendsto_const_nhds.sub tn).div (tendsto_const_nhds.sub ta) h1a
    rw [sub_zero] at t1
    refine t1.congr fun i => ?_
    have := (hn0 i).ne'
    rw [one_sub_div this, one_sub_div this, div_div_div_cancel_right₀ this]
  have ty : Tendsto y U (𝓝 (1 / (1 - a) * v)) := by
    have t1 := tr.mul tu
    have t2 : Tendsto (fun i => y i - (n i - 1) / (n i - k i) * u i) U (𝓝 0) := by
      have t3 : Tendsto (fun i => 2 * ((D + 2) / n i)) U (𝓝 0) := by
        have := (tendsto_const_nhds (x := 2 * (D + 2))).mul tn
        rw [mul_zero] at this
        exact this.congr fun i => by ring
      have t4 := t3.neg
      rw [neg_zero] at t4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le t4 t3
        (fun i => (abs_le.1 (h i).y_near).1) fun i => (abs_le.1 (h i).y_near).2
    have := t2.add t1
    simpa using this
  obtain ⟨t, -, -, tθ⟩ := exists_lim U (x := θ) (a := -1) (b := 1) fun i => by
    rcases (h i).θ_eq with e | e | e <;> rw [e] <;> norm_num
  have hyt : 1 / (1 - a) * v = t := by
    have t1 : Tendsto (fun i => (y i - θ i) ^ 2 * (k i / n i * (1 - k i / n i))) U
        (𝓝 ((1 / (1 - a) * v - t) ^ 2 * (a * (1 - a)))) :=
      ((ty.sub tθ).pow 2).mul (ta.mul (tendsto_const_nhds.sub ta))
    have t2 := (tendsto_const_nhds (x := (4 : ℝ))).mul te
    have h1 := le_of_tendsto_of_tendsto' t1 t2 fun i => (h i).θ_near
    rw [mul_zero] at h1
    have h2 : 0 < a * (1 - a) := mul_pos (by linarith) (by linarith)
    have h3 := nonpos_of_mul_nonpos_left h1 h2
    have h4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h3 (sq_nonneg _))
    linarith
  have ht3 : t ^ 3 = t := by
    refine tendsto_nhds_unique ((tθ.pow 3).congr fun i => ?_) tθ
    rcases (h i).θ_eq with e | e | e <;> rw [e] <;> norm_num
  -- `v` is positive
  have hv : 0 < v := by
    have t1 : Tendsto (fun i => k i / n i * ((n i - 1) / (n i - k i))
        * (u i * (D + 2) + (D + 2) ^ 2 * (1 / n i))) U
        (𝓝 (a * (1 / (1 - a)) * (v * (D + 2) + (D + 2) ^ 2 * 0))) :=
      (ta.mul tr).mul ((tu.mul tendsto_const_nhds).add (tendsto_const_nhds.mul tn))
    have h1 := le_of_tendsto_of_tendsto' tW t1 fun i => by
      rw [(h i).W_eq]
      refine mul_le_mul_of_nonneg_left (by rw [mul_one_div]; exact (h i).S_le) ?_
      have e1 := (h i).m_ge
      have e2 := (h i).n_ge
      have e3 := ha2 i
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have e4 := hc1.le.trans (h i).a_ge
      refine mul_nonneg e4 (div_nonneg (by linarith) ?_)
      have : k i ≤ 1 / 2 * n i := (div_le_iff₀ (hn0 i)).1 e3
      linarith
    rcases hv0.eq_or_lt with h2 | h2
    · rw [← h2] at h1
      have h3 : 0 < a * (1 - a) := mul_pos (by linarith) (by linarith)
      simp at h1
      linarith
    · exact h2
  have ht0 : 0 < t := by rw [← hyt]; exact mul_pos (one_div_pos.2 (by linarith)) hv
  have ht1 : t = 1 := by
    have : t * ((t - 1) * (t + 1)) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    rcases mul_eq_zero.1 h1 with h1 | h1 <;> linarith
  have hva : v = 1 - a := by
    rw [ht1] at hyt; field_simp at hyt; linarith
  have t1 := (tendsto_const_nhds (x := (1 : ℝ)) (f := (U : Filter ℕ))).sub tp |>.sub tu
  have := ge_of_tendsto' t1 fun i => (h i).u_lt.le
  linarith

/-- The parameters of a counterexample with a fixed difference `m = n - 2k`. -/
structure SmallData (m D H ε : ℝ) (i : ℕ) (k p u S W₃ V t x₁ x₂ x₃ x₄ : ℝ) : Prop where
  k_ge : (i : ℝ) + 4 ≤ k
  p_le : p ≤ k / (2 * k + m)
  p_ge : k / (2 * k + m) * (1 - D / (2 * k + m)) ≤ p
  u_nonneg : 0 ≤ u
  u_lt : ε < 1 - p - u
  sq_le : u ^ 2 ≤ S
  S_bd : S ≤ 4
  W₃_nonneg : 0 ≤ W₃
  W₃_le : W₃ ≤ (m + D) * Real.sqrt (4 * H * ((1 - 2 * p) + u))
  t_ge : k ≤ t
  t_le : t ≤ 2 * k + m
  V_ge : t * ((k - 1) / (2 * k + m - 1) - p) ≤ V
  V_le : 2 * m * (k / (2 * k + m) * V - 1 / ((i : ℝ) + 1))
    ≤ (k + m) * (1 - t / (2 * k + m)) * (1 - 2 * p)
  S_le : S ≤ u * (V - t * ((k - 1) / (2 * k + m - 1) - p))
    + (D + 2) * ((D + 2) / (2 * k + m) + |(k - 1) / (2 * k + m - 1) - p|)
  x₁_eq : x₁ = k / (k + m)
  x₂_eq : x₂ = x₁ * ((k - 1) / (k + m - 1))
  x₃_eq : x₃ = x₂ * ((k - 2) / (k + m - 2))
  x₄_eq : x₄ = x₃ * ((k - 3) / (k + m - 3))
  spec_one : p ^ 2 - x₁ * (k / (2 * k + m) * ((2 * k + m - 1) / (k + m)) * S)
    - x₃ * (p - p ^ 2 - k / (2 * k + m) * ((2 * k + m - 1) / (k + m)) * S) ≤ 0
  spec_three : p ^ 2 - x₁ * (k / (2 * k + m) * ((2 * k + m - 1) / (k + m)) * S) - x₃ * W₃
    - x₄ * (p - p ^ 2 - k / (2 * k + m) * ((2 * k + m - 1) / (k + m)) * S - W₃) ≤ 0

/-- The limits of the quotients that occur in `SmallData`. -/
lemma tendsto_quot {U : Filter ℕ} {k : ℕ → ℝ} (hk : Tendsto (fun i => 1 / k i) U (𝓝 0))
    (hk0 : ∀ i, 0 < k i) (a b c d : ℝ) (hc : c ≠ 0) :
    Tendsto (fun i => (a * k i + b) / (c * k i + d)) U (𝓝 (a / c)) := by
  have t1 : Tendsto (fun i => (a + b * (1 / k i)) / (c + d * (1 / k i))) U
      (𝓝 ((a + b * 0) / (c + d * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hk)).div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hk)) (by simpa using hc)
  simp only [mul_zero, add_zero] at t1
  refine t1.congr fun i => ?_
  have := (hk0 i).ne'
  have e1 : a + b * (1 / k i) = (a * k i + b) / k i := by field_simp
  have e2 : c + d * (1 / k i) = (c * k i + d) / k i := by field_simp
  rw [e1, e2, div_div_div_cancel_right₀ this]

/-- One more factor in the eigenvalue adds `m` to the scaled distance from one. -/
lemma tendsto_scaled {U : Filter ℕ} {k x : ℕ → ℝ} {m L : ℝ} (s : ℝ) (hm : 0 < m) (hs : s ≤ 3)
    (hk : Tendsto (fun i => 1 / k i) U (𝓝 0)) (hk0 : ∀ i, 4 ≤ k i)
    (hx : Tendsto x U (𝓝 1)) (hL : Tendsto (fun i => k i * (1 - x i)) U (𝓝 L)) :
    Tendsto (fun i => x i * ((k i - s) / (k i + m - s))) U (𝓝 1) ∧
      Tendsto (fun i => k i * (1 - x i * ((k i - s) / (k i + m - s)))) U (𝓝 (L + m)) := by
  have hk1 : ∀ i, 0 < k i := fun i => by have := hk0 i; linarith
  have t1 := tendsto_quot hk hk1 1 (-s) 1 (m - s) one_ne_zero
  have t2 := tendsto_quot hk hk1 m 0 1 (m - s) one_ne_zero
  constructor
  · have := hx.mul t1
    rw [div_one, mul_one] at this
    refine this.congr fun i => ?_
    congr 2 <;> ring
  · have := hL.add (hx.mul t2)
    rw [div_one, one_mul] at this
    refine this.congr fun i => ?_
    have : k i + m - s ≠ 0 := by have := hk0 i; exact ne_of_gt (by linarith)
    have e : 1 * k i + (m - s) = k i + m - s := by ring
    rw [e]; field_simp; ring

theorem small_absurd {m D H ε : ℝ} (hm : 2 ≤ m) (hD : 0 ≤ D) (hH : 0 ≤ H) (hε : 0 < ε)
    (k p u S W₃ V t x₁ x₂ x₃ x₄ : ℕ → ℝ)
    (h : ∀ i, SmallData m D H ε i (k i) (p i) (u i) (S i) (W₃ i) (V i) (t i) (x₁ i) (x₂ i) (x₃ i)
      (x₄ i)) : False := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hi0 : ∀ i : ℕ, (0 : ℝ) ≤ i := fun i => Nat.cast_nonneg i
  have hk4 : ∀ i, 4 ≤ k i := fun i => by have := (h i).k_ge; have := hi0 i; linarith
  have hk0 : ∀ i, 0 < k i := fun i => by have := hk4 i; linarith
  have tk := tendsto_one_div hU (x := k) fun i => by have := (h i).k_ge; linarith
  have tη : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div hU fun i => le_rfl
  have hn0 : ∀ i, 0 < 2 * k i + m := fun i => by have := hk0 i; linarith
  -- quotients
  have ta : Tendsto (fun i => k i / (2 * k i + m)) U (𝓝 (1 / 2)) := by
    refine (tendsto_quot tk hk0 1 0 2 m two_ne_zero).congr fun i => ?_
    rw [one_mul, add_zero]
  have tn : Tendsto (fun i => 1 / (2 * k i + m)) U (𝓝 0) := by
    have := tk.mul ta
    rw [zero_mul] at this
    refine this.congr fun i => ?_
    have := (hk0 i).ne'; have := (hn0 i).ne'; field_simp
  have tl : Tendsto (fun i => k i * ((k i - 1) / (2 * k i + m - 1) - 1 / 2)) U
      (𝓝 (-(m + 1) / 4)) := by
    have := tendsto_quot tk hk0 (-(m + 1)) 0 4 (2 * (m - 1)) (by norm_num)
    refine this.congr fun i => ?_
    have e1 : 2 * k i + m - 1 ≠ 0 := ne_of_gt (by have := hk0 i; linarith)
    have e2 : 4 * k i + 2 * (m - 1) = 2 * (2 * k i + m - 1) := by ring
    rw [e2, div_sub_div _ _ e1 two_ne_zero, mul_div_assoc', div_eq_div_iff (by simpa using e1)
      (by simpa using e1)]
    ring
  have tc : Tendsto (fun i => k i / (2 * k i + m) * ((2 * k i + m - 1) / (k i + m))) U (𝓝 1) := by
    have := ta.mul (tendsto_quot tk hk0 2 (m - 1) 1 m one_ne_zero)
    norm_num at this
    refine this.congr fun i => ?_
    congr 2; ring
  -- the density
  have hq : ∀ i, k i * (1 - 2 * p i) ≤ m + D := by
    intro i
    have h1 := (h i).p_ge
    have hn := hn0 i
    have hk := hk0 i
    have h2 : k i / (2 * k i + m) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn (by norm_num)]; linarith
    have h3 : k i / (2 * k i + m) * (1 - D / (2 * k i + m))
        = 1 / 2 - (m / 2 + k i / (2 * k i + m) * D) / (2 * k i + m) := by field_simp; ring
    rw [h3] at h1
    have h4 : (m / 2 + k i / (2 * k i + m) * D) / (2 * k i + m) ≤ (m / 2 + D / 2) / (2 * k i + m) := by
      gcongr
      have := mul_le_mul_of_nonneg_right h2 hD
      linarith
    have h5 : 1 - 2 * p i ≤ (m + D) / (2 * k i + m) := by
      have : (m + D) / (2 * k i + m) = 2 * ((m / 2 + D / 2) / (2 * k i + m)) := by ring
      linarith
    calc k i * (1 - 2 * p i) ≤ k i * ((m + D) / (2 * k i + m)) :=
          mul_le_mul_of_nonneg_left h5 hk.le
      _ = k i / (2 * k i + m) * (m + D) := by ring
      _ ≤ 1 * (m + D) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := one_mul _
  have hq1 : ∀ i, m * (k i / (2 * k i + m)) ≤ k i * (1 - 2 * p i) := by
    intro i
    have h1 := (h i).p_le
    have : m * (k i / (2 * k i + m)) = k i * (1 - 2 * (k i / (2 * k i + m))) := by
      have e : 1 - 2 * (k i / (2 * k i + m)) = m / (2 * k i + m) := by
        rw [eq_div_iff (hn0 i).ne', sub_mul, mul_assoc, div_mul_cancel₀ _ (hn0 i).ne']; ring
      rw [e]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (hk0 i).le
  have hq0 : ∀ i, 0 ≤ k i * (1 - 2 * p i) := fun i =>
    le_trans (mul_nonneg (by linarith) (div_nonneg (hk0 i).le (hn0 i).le)) (hq1 i)
  obtain ⟨Q, -, -, tQ⟩ := exists_lim U (x := fun i => k i * (1 - 2 * p i)) fun i => ⟨hq0 i, hq i⟩
  have hQ : m / 2 ≤ Q := by
    have := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := m)).mul ta) tQ hq1
    linarith
  have tp2 : Tendsto (fun i => 1 - 2 * p i) U (𝓝 0) := by
    have := tQ.mul tk
    rw [mul_zero] at this
    refine this.congr fun i => ?_
    have := (hk0 i).ne'; field_simp
  have tp : Tendsto p U (𝓝 (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tp2 |>.div_const 2
    norm_num at this
    simpa using this
  -- the level `l`
  obtain ⟨l, hl⟩ : ∃ l : ℕ → ℝ, l = fun i => (k i - 1) / (2 * k i + m - 1) - p i := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = -(m + 1) / 4 + Q / 2 := ⟨_, rfl⟩
  have tkl : Tendsto (fun i => k i * l i) U (𝓝 Λ) := by
    rw [hΛ, hl]
    exact (tl.add (tQ.div_const 2)).congr fun i => by ring
  have tl0 : Tendsto l U (𝓝 0) := by
    have := tkl.mul tk
    rw [mul_zero] at this
    refine this.congr fun i => ?_
    have := (hk0 i).ne'; field_simp
  -- the size of the set of large degrees
  obtain ⟨σ, hσ, -, tσ⟩ := exists_lim U (x := fun i => t i / k i) (a := 1) (b := 2 + m) fun i => by
    have h1 := (h i).t_ge; have h2 := (h i).t_le; have h3 := hk4 i
    refine ⟨(one_le_div (hk0 i)).2 h1, (div_le_iff₀ (hk0 i)).2 ?_⟩
    nlinarith
  have ttl : Tendsto (fun i => t i * l i) U (𝓝 (σ * Λ)) := by
    refine (tσ.mul tkl).congr fun i => ?_
    have := (hk0 i).ne'; field_simp
  have ttn : Tendsto (fun i => t i / (2 * k i + m)) U (𝓝 (σ * (1 / 2))) := by
    refine (tσ.mul ta).congr fun i => ?_
    have := (hk0 i).ne'; field_simp
  -- the upper bound for `V`
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun i =>
    ((k i + m) / k i * (1 - t i / (2 * k i + m)) * (k i * (1 - 2 * p i)) / (2 * m)
      + 1 / ((i : ℝ) + 1)) / (k i / (2 * k i + m)) := ⟨_, rfl⟩
  have hVB : ∀ i, V i ≤ B i := by
    intro i
    have h1 := (h i).V_le
    have hk := hk0 i
    have hn := hn0 i
    simp only [hB]
    rw [le_div_iff₀ (div_pos hk hn)]
    have h2 : (k i + m) / k i * (1 - t i / (2 * k i + m)) * (k i * (1 - 2 * p i)) / (2 * m)
        = (k i + m) * (1 - t i / (2 * k i + m)) * (1 - 2 * p i) / (2 * m) := by
      field_simp
    rw [h2]
    have h3 : k i / (2 * k i + m) * V i - 1 / ((i : ℝ) + 1)
        ≤ (k i + m) * (1 - t i / (2 * k i + m)) * (1 - 2 * p i) / (2 * m) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = (1 - σ * (1 / 2)) * Q / m := ⟨_, rfl⟩
  have tB : Tendsto B U (𝓝 β) := by
    have t1 : Tendsto (fun i => (k i + m) / k i) U (𝓝 1) := by
      have := tendsto_quot tk hk0 1 m 1 0 one_ne_zero
      rw [div_one] at this
      refine this.congr fun i => ?_
      rw [one_mul, add_zero]
    have := (((t1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub ttn)).mul tQ).div_const (2 * m)).add tη |>.div ta
      (by norm_num)
    rw [hB, hβ]
    convert this using 2
    have : m ≠ 0 := by linarith
    field_simp; ring
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = β - σ * Λ := ⟨_, rfl⟩
  have tZ : Tendsto (fun i => B i - t i * l i) U (𝓝 Z) := hZ ▸ tB.sub ttl
  have hZ0 : 0 ≤ Z := by
    refine ge_of_tendsto' tZ fun i => ?_
    have := (h i).V_ge; have := hVB i
    rw [hl]; simp only; linarith
  -- limits of `u`, `S`, `W₃`
  have hp0 : ∀ i, 0 ≤ 1 - 2 * p i := fun i => nonneg_of_mul_nonneg_right (hq0 i) (hk0 i)
  have hp1 : ∀ i, -(m + D) ≤ p i := fun i => by
    have h1 := hq i; have h2 := hp0 i; have h3 := hk4 i
    have : 1 * (1 - 2 * p i) ≤ k i * (1 - 2 * p i) := by gcongr; linarith
    linarith
  obtain ⟨v, hv0, -, tu⟩ := exists_lim U (x := u) (a := 0) (b := 1 + (m + D)) fun i =>
    ⟨(h i).u_nonneg, by have := (h i).u_lt; have := hp1 i; linarith⟩
  obtain ⟨w, hw0, -, tS⟩ := exists_lim U (x := S) (a := 0) (b := 4) fun i =>
    ⟨(sq_nonneg _).trans (h i).sq_le, (h i).S_bd⟩
  have trt : Tendsto (fun i => (m + D) * Real.sqrt (4 * H * ((1 - 2 * p i) + u i))) U
      (𝓝 ((m + D) * Real.sqrt (4 * H * (0 + v)))) :=
    tendsto_const_nhds.mul
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul (tp2.add tu)))
  obtain ⟨w₃, hw3, -, tW₃⟩ := exists_lim U (x := W₃) (a := 0)
    (b := (m + D) * Real.sqrt (4 * H * ((1 + 2 * (m + D)) + (1 + (m + D))))) fun i => by
    refine ⟨(h i).W₃_nonneg, (h i).W₃_le.trans ?_⟩
    have := (h i).u_lt; have := hp1 i
    gcongr
    · linarith
    · linarith
  have hw3v : w₃ ≤ (m + D) * Real.sqrt (4 * H * (0 + v)) :=
    le_of_tendsto_of_tendsto' tW₃ trt fun i => (h i).W₃_le
  have hv2w : v ^ 2 ≤ w := le_of_tendsto_of_tendsto' (tu.pow 2) tS fun i => (h i).sq_le
  have hwZ : w ≤ v * Z := by
    have t1 : Tendsto (fun i => u i * (B i - t i * l i)
        + (D + 2) * ((D + 2) * (1 / (2 * k i + m)) + |l i|)) U
        (𝓝 (v * Z + (D + 2) * ((D + 2) * 0 + |0|))) :=
      (tu.mul tZ).add (tendsto_const_nhds.mul ((tendsto_const_nhds.mul tn).add tl0.abs))
    have := le_of_tendsto_of_tendsto' tS t1 fun i => by
      refine (h i).S_le.trans ?_
      have h1 := hVB i
      have h2 := (h i).u_nonneg
      rw [hl]; simp only; rw [mul_one_div]
      gcongr
    simpa using this
  -- the eigenvalues
  have hm0 : 0 < m := by linarith
  have s0 := tendsto_scaled (x := fun _ => 1) (L := 0) 0 hm0 (by norm_num) tk hk4
    tendsto_const_nhds (by simp)
  have s1 : Tendsto x₁ U (𝓝 1) ∧ Tendsto (fun i => k i * (1 - x₁ i)) U (𝓝 (0 + m)) := by
    have e : ∀ i, x₁ i = 1 * ((k i - 0) / (k i + m - 0)) := fun i => by rw [(h i).x₁_eq]; simp
    refine ⟨s0.1.congr fun i => (e i).symm, s0.2.congr fun i => by rw [e i]⟩
  have s2 : Tendsto x₂ U (𝓝 1) ∧ Tendsto (fun i => k i * (1 - x₂ i)) U (𝓝 (0 + m + m)) := by
    have := tendsto_scaled 1 hm0 (by norm_num) tk hk4 s1.1 s1.2
    exact ⟨this.1.congr fun i => (h i).x₂_eq.symm, this.2.congr fun i => by rw [(h i).x₂_eq]⟩
  have s3 : Tendsto x₃ U (𝓝 1) ∧ Tendsto (fun i => k i * (1 - x₃ i)) U (𝓝 (0 + m + m + m)) := by
    have := tendsto_scaled 2 hm0 (by norm_num) tk hk4 s2.1 s2.2
    exact ⟨this.1.congr fun i => (h i).x₃_eq.symm, this.2.congr fun i => by rw [(h i).x₃_eq]⟩
  have s4 : Tendsto x₄ U (𝓝 1) ∧
      Tendsto (fun i => k i * (1 - x₄ i)) U (𝓝 (0 + m + m + m + m)) := by
    have := tendsto_scaled 3 hm0 (by norm_num) tk hk4 s3.1 s3.2
    exact ⟨this.1.congr fun i => (h i).x₄_eq.symm, this.2.congr fun i => by rw [(h i).x₄_eq]⟩
  have tW := tc.mul tS
  rw [one_mul] at tW
  have tpq := (tp.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub tp))
  have r1 : -(1 / 2 * Q) + (0 + m + m + m) * (1 / 2 * (1 - 1 / 2))
      + ((0 + m) - (0 + m + m + m)) * w ≤ 0 := by
    refine le_of_tendsto' (((tp.mul tQ).neg.add (s3.2.mul tpq)).add ((s1.2.sub s3.2).mul tW))
      fun i => ?_
    have := mul_nonpos_of_nonneg_of_nonpos (hk0 i).le (h i).spec_one
    refine le_trans (le_of_eq ?_) this
    ring
  have r3 : -(1 / 2 * Q) + (0 + m + m + m + m) * (1 / 2 * (1 - 1 / 2))
      + ((0 + m) - (0 + m + m + m + m)) * w
      + ((0 + m + m + m) - (0 + m + m + m + m)) * w₃ ≤ 0 := by
    refine le_of_tendsto' ((((tp.mul tQ).neg.add (s4.2.mul tpq)).add ((s1.2.sub s4.2).mul tW)).add
      ((s3.2.sub s4.2).mul tW₃)) fun i => ?_
    have := mul_nonpos_of_nonneg_of_nonpos (hk0 i).le (h i).spec_three
    refine le_trans (le_of_eq ?_) this
    ring
  have t1 := (tendsto_const_nhds (x := (1 : ℝ)) (f := (U : Filter ℕ))).sub tp |>.sub tu
  have hvε := ge_of_tendsto' t1 fun i => (h i).u_lt.le
  -- the algebra; `Q = m I / 2`
  obtain ⟨I, hI⟩ : ∃ I, I = 2 * Q / m := ⟨_, rfl⟩
  have hQI : Q = m * I / 2 := by rw [hI]; field_simp
  have hI1 : 1 ≤ I := by rw [hI, le_div_iff₀ hm0]; linarith
  have hZI : Z ≤ (3 - I) / 4 := by
    have e1 : Z = (1 - σ / 2) * I / 2 - σ * ((m * I - m - 1) / 4) := by
      rw [hZ, hβ, hΛ, hQI]; field_simp; ring
    rw [e1]
    nlinarith [mul_nonneg (sub_nonneg.2 hσ) (mul_nonneg hm0.le (sub_nonneg.2 hI1)),
      mul_nonneg (sub_nonneg.2 hσ) (sub_nonneg.2 hI1),
      mul_nonneg (by linarith : 0 ≤ m - 2) (sub_nonneg.2 hI1)]
  have hI3 : I ≤ 3 := by linarith
  have r1' : (3 - I) / 8 ≤ w := by
    rw [hQI] at r1
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 * m)
    linarith
  have r3' : 4 - I ≤ 12 * w + 4 * w₃ := by
    rw [hQI] at r3
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < m / 4)
    linarith
  have hw' : w ≤ v * ((3 - I) / 4) := hwZ.trans (mul_le_mul_of_nonneg_left hZI hv0)
  rcases hI3.eq_or_lt with h3 | h3
  · rw [h3] at hw' r3'
    have w0 : w = 0 := le_antisymm (by linarith) hw0
    have v0 : v = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm (by linarith) (sq_nonneg _))
    rw [v0] at hw3v
    simp at hw3v
    linarith
  · have : (3 - I) * (1 / 2) ≤ (3 - I) * v := by linarith
    have := le_of_mul_le_mul_left this (by linarith)
    linarith

end IntersectingFamilyDegree
