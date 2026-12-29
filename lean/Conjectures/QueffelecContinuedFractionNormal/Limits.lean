import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interval of subsequential limits

The block counts at stage `j` are squeezed between an explicit function and that function plus the
last position `m j` before the group. These bounds determine all limits of `p n / n`.
-/

namespace QueffelecContinuedFractionNormal

open Filter Topology

/-- Count bounds for all stages of the construction. -/
structure Stages (p d m a h : ℕ → ℕ) (θ : ℝ) : Prop where
  low : ∀ n, n + 1 ≤ p n
  upper : ∀ j n, d j ≤ n → n ≤ d (j + 1) →
    p n ≤ n + 1 + m j + (n - h j) + min (n - a j) (2 * h j)
  lower : ∀ j n, d j ≤ n → n ≤ a j + 2 * h j →
    n + 1 + (n - h j) + min (n - a j) (2 * h j) ≤ p n
  m_pos : ∀ j, 0 < m j
  md : ∀ j, (j + 1) * m j ≤ d j
  da : ∀ j, d j ≤ a j
  dh : ∀ j, d j ≤ h j
  peak : ∀ j, a j + 2 * h j ≤ d (j + 1)
  ratio : ∀ j : ℕ, |2 + (h j : ℝ) / (a j + 2 * h j) - θ| < 1 / (j + 1)

variable {p d m a h : ℕ → ℕ} {θ : ℝ}

theorem Stages.d_pos (H : Stages p d m a h θ) (j : ℕ) : j + 1 ≤ d j :=
  (Nat.le_mul_of_pos_right _ (H.m_pos j)).trans (H.md j)

theorem Stages.m_div (H : Stages p d m a h θ) (j : ℕ) : (m j : ℝ) / d j ≤ 1 / (j + 1) := by
  have h1 : (0 : ℝ) < d j := by
    have := H.d_pos j
    exact_mod_cast (by omega : 0 < d j)
  rw [div_le_div_iff₀ h1 (by positivity)]
  have := H.md j
  have h2 : ((j + 1 : ℝ)) * m j ≤ d j := by exact_mod_cast this
  linarith

/-- The explicit function has slope at most its value at the peak. -/
theorem shape_le {n a h : ℕ} (hh : 0 < h) :
    ((n + (n - h) + min (n - a) (2 * h) : ℕ) : ℝ) ≤ n * (2 + (h : ℝ) / (a + 2 * h)) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hS : (0 : ℝ) < a + 2 * h := by positivity
  have hn : (0 : ℝ) ≤ n := by positivity
  have hq : (0 : ℝ) ≤ n * (h / (a + 2 * h)) := by positivity
  rcases le_or_gt n h with h1 | h1
  · have h2 : n + (n - h) + min (n - a) (2 * h) ≤ 2 * n := by omega
    have h3 : ((n + (n - h) + min (n - a) (2 * h) : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast h2
    linarith
  rcases le_or_gt n (a + 2 * h) with h2 | h2
  · rcases le_or_gt n a with h3 | h3
    · have h4 : n + (n - h) + min (n - a) (2 * h) ≤ 2 * n := by omega
      have h5 : ((n + (n - h) + min (n - a) (2 * h) : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast h4
      linarith
    · have h4 : n + (n - h) + min (n - a) (2 * h) + (h + a) = 3 * n := by omega
      have h5 : ((n + (n - h) + min (n - a) (2 * h) : ℕ) : ℝ) + (h + a) = 3 * n := by
        exact_mod_cast h4
      have h6 : (n : ℝ) ≤ a + 2 * h := by exact_mod_cast h2
      have h7 : (n : ℝ) * (a + h) / (a + 2 * h) ≤ a + h := by
        rw [div_le_iff₀ hS]
        have : (0 : ℝ) ≤ a + h := by positivity
        nlinarith
      have h8 : (n : ℝ) * (h / (a + 2 * h)) + n * (a + h) / (a + 2 * h) = n := by
        field_simp; ring
      linarith
  · have h4 : n + (n - h) + min (n - a) (2 * h) = 2 * n + h := by omega
    have h5 : ((n + (n - h) + min (n - a) (2 * h) : ℕ) : ℝ) = 2 * n + h := by exact_mod_cast h4
    have h6 : (a + 2 * h : ℝ) ≤ n := by exact_mod_cast h2.le
    have h7 : (h : ℝ) ≤ n * (h / (a + 2 * h)) := by
      rw [mul_div_assoc', le_div_iff₀ hS]
      nlinarith
    linarith

theorem Stages.le_add (H : Stages p d m a h θ) {j n : ℕ} (h1 : d j ≤ n) (h2 : n ≤ d (j + 1)) :
    (p n : ℝ) / n ≤ θ + 3 / (j + 1) := by
  have hdpos := H.d_pos j
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : (0 : ℝ) < d j := by exact_mod_cast (by omega : 0 < d j)
  have hhp : 0 < h j := by have := H.dh j; omega
  have h3 : p n ≤ (n + (n - h j) + min (n - a j) (2 * h j)) + 2 * m j := by
    have := H.upper j n h1 h2
    have := H.m_pos j
    omega
  have h4 : (p n : ℝ) ≤ ((n + (n - h j) + min (n - a j) (2 * h j) : ℕ) : ℝ) + 2 * m j := by
    exact_mod_cast h3
  have h5 := shape_le (n := n) (a := a j) hhp
  have h6 := (abs_lt.1 (H.ratio j)).2
  have h7 := H.m_div j
  have h8 : (m j : ℝ) / n ≤ m j / d j := by
    have : (d j : ℝ) ≤ n := by exact_mod_cast h1
    gcongr
  have h9 : (p n : ℝ) / n ≤ (2 + (h j : ℝ) / (a j + 2 * h j)) + 2 * (m j / n) := by
    rw [div_le_iff₀ hn]
    have : (m j : ℝ) / n * n = m j := by field_simp
    nlinarith
  have h10 : (3 : ℝ) / (j + 1) = 3 * (1 / (j + 1)) := by ring
  rw [h10]
  linarith

theorem Stages.exists_stage (H : Stages p d m a h θ) (J : ℕ) {n : ℕ} (hn : d J ≤ n) :
    ∃ j, J ≤ j ∧ d j ≤ n ∧ n ≤ d (j + 1) := by
  classical
  have hex : ∃ i, n < d i := ⟨n, H.d_pos n⟩
  have h1 := Nat.find_spec hex
  have hmono : Monotone d := monotone_nat_of_le_succ fun j => by
    have := H.peak j; have := H.da j; omega
  have h0 : J < Nat.find hex := by
    by_contra hc
    exact absurd (hmono (not_lt.1 hc)) (by omega)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find hex ≠ 0)
  refine ⟨j, by omega, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  rw [hj] at h1
  exact h1.le

theorem Stages.near (H : Stages p d m a h θ) {y ε : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ θ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (N : ℕ) : ∃ n, N ≤ n ∧ |(p n : ℝ) / n - y| < ε := by
  classical
  obtain ⟨j0, hj0⟩ := exists_nat_gt (8 / ε)
  set j := max N j0
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have hj : 4 / (j + 1 : ℝ) < ε / 2 := by
    have : (j0 : ℝ) ≤ j := by exact_mod_cast le_max_right _ _
    rw [div_lt_iff₀ hε] at hj0
    rw [div_lt_iff₀ hj1]
    nlinarith
  have e4 : (4 : ℝ) / (j + 1) = 4 * (1 / (j + 1)) := by ring
  have hinv : (0 : ℝ) < 1 / (j + 1) := by positivity
  rw [e4] at hj
  set z := y - ε / 2 with hz
  have hz0 : 0 ≤ z := by linarith
  have hdpos := H.d_pos j
  have hNj : N ≤ j := le_max_left _ _
  have hd0 : (0 : ℝ) < d j := by exact_mod_cast (by omega : 0 < d j)
  have hhp : 0 < h j := by have := H.dh j; omega
  have hda := H.da j
  have hdh := H.dh j
  have hpk := H.peak j
  have hmd := H.m_div j
  have hmp := H.m_pos j
  -- the value at the peak
  have hpeak : z * ((a j + 2 * h j : ℕ) : ℝ) ≤ p (a j + 2 * h j) := by
    have q1 := H.lower j (a j + 2 * h j) (by omega) le_rfl
    have q2 : 2 * (a j + 2 * h j) + h j ≤ p (a j + 2 * h j) := by omega
    have q3 : (2 * (a j + 2 * h j) + h j : ℝ) ≤ p (a j + 2 * h j) := by exact_mod_cast q2
    have q4 := (abs_lt.1 (H.ratio j)).1
    have hh' : (0 : ℝ) < h j := by exact_mod_cast hhp
    have q5 : (0 : ℝ) < a j + 2 * h j := by positivity
    have q6 : z ≤ 2 + (h j : ℝ) / (a j + 2 * h j) := by linarith
    push_cast
    calc z * (a j + 2 * h j : ℝ) ≤ (2 + (h j : ℝ) / (a j + 2 * h j)) * (a j + 2 * h j) := by gcongr
      _ = 2 * (a j + 2 * h j) + h j := by field_simp
      _ ≤ _ := q3
  have hex : ∃ n, d j ≤ n ∧ z * (n : ℝ) ≤ p n := ⟨a j + 2 * h j, by omega, hpeak⟩
  set n := Nat.find hex
  obtain ⟨hn1, hn2⟩ := Nat.find_spec hex
  have hnS : n ≤ a j + 2 * h j := Nat.find_min' hex ⟨by omega, hpeak⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmn : (m j : ℝ) / n ≤ 1 / (j + 1) := by
    refine le_trans ?_ hmd
    have : (d j : ℝ) ≤ n := by exact_mod_cast hn1
    gcongr
  refine ⟨n, by omega, ?_⟩
  have g1 : z ≤ (p n : ℝ) / n := by rwa [le_div_iff₀ hn0]
  have hup := H.upper j n hn1 (by omega)
  have hmne : (m j : ℝ) / n * n = m j := by field_simp
  have g2 : (p n : ℝ) / n < y + ε / 2 := by
    rcases Nat.eq_or_lt_of_le hn1 with he | hlt
    · have q1 : p n ≤ n + 2 * m j := by omega
      have q2 : (p n : ℝ) ≤ n + 2 * m j := by exact_mod_cast q1
      have q3 : (p n : ℝ) / n ≤ 1 + 2 * (m j / n) := by
        rw [div_le_iff₀ hn0]; nlinarith
      linarith
    · have q0 := Nat.find_min hex (by omega : n - 1 < n)
      have q1 : (p (n - 1) : ℝ) < z * ((n - 1 : ℕ) : ℝ) := by
        by_contra hc
        exact q0 ⟨by omega, not_lt.1 hc⟩
      have q2 := H.lower j (n - 1) (by omega) (by omega)
      have q3 : p n ≤ p (n - 1) + 4 * m j := by omega
      have q4 : (p n : ℝ) ≤ p (n - 1) + 4 * m j := by exact_mod_cast q3
      have q5 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have q6 : (p n : ℝ) / n ≤ z + 4 * (m j / n) := by
        rw [div_le_iff₀ hn0]; nlinarith
      linarith
  rw [abs_lt]
  constructor <;> linarith

/-- The set of subsequential limits is the whole interval from `1` to `θ`. -/
theorem Stages.limits (H : Stages p d m a h θ) (y : ℝ) :
    (∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => (p (s i) : ℝ) / s i) atTop (𝓝 y)) ↔
      1 ≤ y ∧ y ≤ θ := by
  constructor
  · rintro ⟨s, hs, hy⟩
    constructor
    · refine ge_of_tendsto hy ?_
      filter_upwards [eventually_ge_atTop 1] with i hi
      have h1 := hs.id_le i
      have h2 : (0 : ℝ) < s i := by
        have : 1 ≤ s i := le_trans hi h1
        exact_mod_cast this
      rw [le_div_iff₀ h2, one_mul]
      exact_mod_cast (Nat.le_succ _).trans (H.low (s i))
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨J, hJ⟩ := exists_nat_gt (3 / ε)
      refine le_of_tendsto hy ?_
      filter_upwards [eventually_ge_atTop (d J)] with i hi
      obtain ⟨j, h1, h2, h3⟩ := H.exists_stage J (hi.trans (hs.id_le i))
      refine (H.le_add h2 h3).trans ?_
      have h4 : (J : ℝ) ≤ j := by exact_mod_cast h1
      have h5 : 3 / ((j : ℝ) + 1) ≤ ε := by
        rw [div_lt_iff₀ hε] at hJ
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  · rintro ⟨h1, h2⟩
    have hf : ∀ i : ℕ, ∃ᶠ n in atTop, |(p n : ℝ) / n - y| < 1 / (i + 1) := fun i => by
      refine frequently_atTop.2 fun N => ?_
      exact H.near h1 h2 (by positivity)
        ((div_le_one (by positivity)).2 (by have : (0 : ℝ) ≤ i := by positivity
                                            linarith)) N
    obtain ⟨s, hs, hs2⟩ := extraction_forall_of_frequently hf
    refine ⟨s, hs, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]
    exact (hs2 i).le

end QueffelecContinuedFractionNormal
