import Conjectures.BallTouchingBlowups.State

/-!
# The measure of a region

`Par.nu` is the measure `ν_i` of the written proof. It is a sum of weights of single vertices, and it
uses only the fronts that the region carries.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

variable {V : Type*}

/-- The data of the construction: the exponent `ε = 1 / p`, the number `n` of vertices, the bound
`m = n ^ (1 - ε)`, the distance `γ` of parallel copies, the constants of property (P), the numbers
`D j`, the number `s` of rounds, the degrees and the degree thresholds. -/
structure Par (V : Type*) where
  (ε n m γ A A₀ σ : ℝ)
  D : ℕ → ℝ
  s : ℕ
  d : V → ℕ
  τ : ℕ → ℕ

/-- The conditions on the data that are used for a single cut. -/
structure Par.Valid (P : Par V) (G : SimpleGraph V) : Prop where
  ε_pos : 0 < P.ε
  ε_le : P.ε ≤ 1 / 2
  n_ge : 1 ≤ P.n
  m_eq : P.m = P.n ^ (1 - P.ε)
  γ_pos : 0 < P.γ
  A_ge : 1 ≤ P.A
  A₀_ge : 1 ≤ P.A₀
  σ_pos : 0 < P.σ
  σ_le : P.σ ≤ 1 / 2
  D_ge : ∀ j, 1 ≤ P.D j
  D_grow : ∀ j, 16 * P.D j ≤ P.D (j + 1)
  D_pow : ∀ j, 1 ≤ j → 16 * P.D j ^ P.ε ≤ P.D (j + 1) ^ P.ε
  D_le : ∀ j ≤ P.s, P.D j ≤ P.n
  deg : ∀ (u : V) (S : Finset V), (S.filter fun v => G.Adj u v).card ≤ P.d u
  cut : CutProperty G (1 / P.ε) P.A P.A₀ P.σ

/-- The factor `λ_ij`. -/
noncomputable def Par.lam (P : Par V) (i j : ℕ) : ℝ := (1 / 4) ^ (j - i) * (P.D i / P.D j)

/-- The power of a degree that is counted by `lowDeg`. -/
noncomputable def Par.low (P : Par V) (j : ℕ) (v : V) : ℝ :=
  if P.d v < P.τ j then (P.d v : ℝ) ^ (1 / (1 - P.ε)) else 0

/-- The weight of a vertex in a region of round `i`. -/
noncomputable def Par.wt (P : Par V) (G : SimpleGraph V) (i : ℕ) (F : Finset V) (Φ : ℕ → Finset V)
    (v : V) : ℝ :=
  ∑ j ∈ Finset.Icc i P.s, P.lam i j * (P.D j / P.n + P.low j v / P.n) +
    ((F.filter fun u => G.Adj v u).card : ℝ) / P.m +
    ∑ j ∈ Finset.Ioc i P.s,
      if v ∈ Φ j then P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0

/-- The measure `ν_i` of a region. -/
noncomputable def Par.nu (P : Par V) (G : SimpleGraph V) (i : ℕ) (R : Region V) : ℝ :=
  ∑ v ∈ R.U, P.wt G i R.F R.Φ v

/-- The number of vertices of a cut on the copy number `k`, for a set of measure `μ`. -/
noncomputable def Par.cost (P : Par V) (k : ℕ) (μ : ℝ) : ℝ := 4 * P.A * pf k * μ ^ (1 - P.ε)

lemma geom_le {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) (i s : ℕ) :
    ∑ j ∈ Finset.Icc i s, q ^ (j - i) ≤ 2 := by
  have h : ∀ N : ℕ, ∑ k ∈ Finset.range N, q ^ k ≤ 2 - 2 * q ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [pow_nonneg hq N]
  have h1 : ∑ j ∈ Finset.Icc i s, q ^ (j - i) = ∑ k ∈ Finset.range (s + 1 - i), q ^ k := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]
  rw [h1]
  linarith [h (s + 1 - i), pow_nonneg hq (s + 1 - i)]

lemma geom_Ioc_le {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2) (i s : ℕ) :
    ∑ j ∈ Finset.Ioc i s, q ^ (j - i) ≤ 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ioc_subset_Icc_self
    fun _ _ _ => pow_nonneg hq _).trans (geom_le hq hq2 i s)

lemma Par.low_nonneg (P : Par V) (j : ℕ) (v : V) : 0 ≤ P.low j v := by
  unfold Par.low; split_ifs <;> positivity

namespace Par.Valid

variable {P : Par V} {G : SimpleGraph V} (h : P.Valid G)
include h

lemma r_pos : 0 < 1 - P.ε := by linarith [h.ε_le]
lemma ε_lt : P.ε < 1 := by linarith [h.ε_le]
lemma n_pos : 0 < P.n := by linarith [h.n_ge]
lemma m_ge : 1 ≤ P.m := h.m_eq ▸ one_le_rpow h.n_ge h.r_pos.le
lemma m_pos : 0 < P.m := by linarith [h.m_ge]
lemma D_pos (j : ℕ) : 0 < P.D j := by linarith [h.D_ge j]
lemma A_pos : 0 < P.A := by linarith [h.A_ge]
lemma A₀_pos : 0 < P.A₀ := by linarith [h.A₀_ge]
lemma D_mono : Monotone P.D := monotone_nat_of_le_succ fun j => by linarith [h.D_grow j, h.D_ge j]

lemma ratio_le {i j : ℕ} (hij : i ≤ j) : P.D i / P.D j ≤ (1 / 16) ^ (j - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left, div_le_iff₀ (h.D_pos _)]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := h.D_grow (i + k)
    have h2 := ih (by omega)
    have h3 : (0 : ℝ) < (1 / 16) ^ k := by positivity
    rw [pow_succ, ← add_assoc]
    nlinarith

lemma ratio_pow_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    P.D i ^ P.ε ≤ (1 / 16) ^ (j - i) * P.D j ^ P.ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := h.D_pow (i + k) (by omega)
    have h2 := ih (by omega)
    have h3 : (0 : ℝ) < (1 / 16) ^ k := by positivity
    rw [pow_succ, ← add_assoc]
    nlinarith

lemma lam_pos (i j : ℕ) : 0 < P.lam i j := by
  have := h.D_pos i
  have := h.D_pos j
  unfold Par.lam; positivity

lemma lam_self (i : ℕ) : P.lam i i = 1 := by
  simp [Par.lam, (h.D_pos i).ne']

lemma lam_le {i j : ℕ} (hij : i ≤ j) : P.lam i j ≤ (1 / 4) ^ (j - i) := by
  refine mul_le_of_le_one_right (by positivity) ((h.ratio_le hij).trans ?_)
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma rpow_div_m {x : ℝ} (hx : 0 ≤ x) : x ^ (1 - P.ε) / P.m = (x / P.n) ^ (1 - P.ε) := by
  rw [h.m_eq, div_rpow hx h.n_pos.le]

/-- The terms of the weight are nonnegative. -/
lemma wt_terms (i : ℕ) (F : Finset V) (Φ : ℕ → Finset V) (v : V) :
    (∀ j, 0 ≤ P.lam i j * (P.D j / P.n + P.low j v / P.n)) ∧
    0 ≤ ((F.filter fun u => G.Adj v u).card : ℝ) / P.m ∧
    ∀ j, 0 ≤ if v ∈ Φ j then P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0 := by
  have hm := h.m_pos
  have hn := h.n_pos
  refine ⟨fun j => ?_, by positivity, fun j => ?_⟩
  · have := h.lam_pos i j
    have := h.D_pos j
    have := P.low_nonneg j v
    positivity
  · have := h.lam_pos i j
    split_ifs <;> positivity

lemma wt_nonneg (i : ℕ) (F : Finset V) (Φ : ℕ → Finset V) (v : V) : 0 ≤ P.wt G i F Φ v := by
  obtain ⟨h1, h2, h3⟩ := h.wt_terms i F Φ v
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => h1 j) h2)
    (Finset.sum_nonneg fun j _ => h3 j)

lemma nu_nonneg (i : ℕ) (R : Region V) : 0 ≤ P.nu G i R :=
  Finset.sum_nonneg fun v _ => h.wt_nonneg i _ _ v

lemma le_wt_first {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.s) (F : Finset V) (Φ : ℕ → Finset V) (v : V) :
    P.lam i j * (P.D j / P.n + P.low j v / P.n) ≤ P.wt G i F Φ v := by
  obtain ⟨h1, h2, h3⟩ := h.wt_terms i F Φ v
  have h4 := Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_Icc.2 ⟨hij, hj⟩)
  have h5 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ioc i P.s) => h3 j
  unfold Par.wt; linarith

/-- The number of vertices is controlled by the measure. -/
lemma card_le_nu {i : ℕ} (hi : i ≤ P.s) (R : Region V) :
    P.D i * (R.U.card / P.n) ≤ P.nu G i R := by
  have : ∑ v ∈ R.U, P.D i / P.n ≤ P.nu G i R := Finset.sum_le_sum fun v _ => by
    have h1 := h.le_wt_first le_rfl hi R.F R.Φ v
    rw [h.lam_self, one_mul] at h1
    have := div_nonneg (P.low_nonneg i v) h.n_pos.le
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact (le_of_eq (by ring)).trans this

lemma low_le_nu {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.s) (R : Region V) :
    P.lam i j * (lowDeg P.ε P.d R.U (P.τ j) / P.n) ≤ P.nu G i R := by
  have : ∑ v ∈ R.U, P.lam i j * (P.low j v / P.n) ≤ P.nu G i R := Finset.sum_le_sum fun v _ => by
    have h1 := h.le_wt_first hij hj R.F R.Φ v
    have := mul_nonneg (h.lam_pos i j).le (div_nonneg (h.D_pos j).le h.n_pos.le)
    linarith
  refine (le_of_eq ?_).trans this
  rw [← Finset.mul_sum, ← Finset.sum_div, lowDeg, Finset.sum_filter]
  rfl

/-- A single vertex has bounded weight. -/
lemma wt_le {i : ℕ} (F : Finset V) (Φ : ℕ → Finset V) {v : V} (hv : (P.d v : ℝ) ≤ P.m) :
    P.wt G i F Φ v ≤ 15 := by
  have hm := h.m_pos
  have hn := h.n_pos
  have hr := h.r_pos
  have h1 : ∑ j ∈ Finset.Icc i P.s, P.lam i j * (P.D j / P.n + P.low j v / P.n) ≤ 4 := by
    have : ∀ j ∈ Finset.Icc i P.s, P.lam i j * (P.D j / P.n + P.low j v / P.n) ≤
        (1 / 4) ^ (j - i) * 2 := by
      intro j hj
      obtain ⟨hij, hj⟩ := Finset.mem_Icc.1 hj
      have h2 : P.D j / P.n ≤ 1 := (div_le_one hn).2 (h.D_le j hj)
      have h3 : P.low j v / P.n ≤ 1 := by
        rw [div_le_one hn]
        unfold Par.low
        split_ifs
        · refine (rpow_le_rpow (Nat.cast_nonneg _) hv (by positivity)).trans (le_of_eq ?_)
          rw [h.m_eq, ← rpow_mul hn.le, mul_one_div_cancel hr.ne', rpow_one]
        · exact hn.le
      have := div_nonneg (h.D_pos j).le hn.le
      have := div_nonneg (P.low_nonneg j v) hn.le
      exact mul_le_mul (h.lam_le hij) (by linarith) (by linarith) (by positivity)
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_mul]
    linarith [geom_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) i P.s]
  have h2 : ((F.filter fun u => G.Adj v u).card : ℝ) / P.m ≤ 1 := by
    rw [div_le_one hm]
    exact le_trans (by exact_mod_cast h.deg v F) hv
  have h3 : ∑ j ∈ Finset.Ioc i P.s, (if v ∈ Φ j then P.lam i j * (P.d v / P.m) +
      4 * (1 / 4) ^ (j - i) / P.m else 0) ≤ 10 := by
    have : ∀ j ∈ Finset.Ioc i P.s, (if v ∈ Φ j then P.lam i j * (P.d v / P.m) +
        4 * (1 / 4) ^ (j - i) / P.m else 0) ≤ (1 / 4) ^ (j - i) * 5 := by
      intro j hj
      have h4 : (0 : ℝ) < (1 / 4) ^ (j - i) := by positivity
      split_ifs
      · have h5 := h.lam_le (Finset.mem_Ioc.1 hj).1.le
        have h6 : (P.d v : ℝ) / P.m ≤ 1 := (div_le_one hm).2 hv
        have h7 := mul_le_mul h5 h6 (by positivity) h4.le
        have h8 : 4 * (1 / 4 : ℝ) ^ (j - i) / P.m ≤ 4 * (1 / 4) ^ (j - i) :=
          div_le_self (by positivity) h.m_ge
        linarith
      · positivity
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_mul]
    linarith [geom_Ioc_le (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) i P.s]
  unfold Par.wt; linarith

end Par.Valid

end BallTouchingBlowups
