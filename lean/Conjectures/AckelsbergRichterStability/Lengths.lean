import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Common approximate periods among separated lengths

`exists_common_period`: for finitely many unit complex numbers `ω j`, all but a bounded number of
the members `H` of a sparse sequence of lengths admit a multiple `Q` of `D` with
`H ≤ Q ≤ (1 + η) H` and `‖ω j ^ Q - 1‖ ≤ γ` for all `j`. The bound does not depend on `ω`.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology

theorem norm_geom_sum_le {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (n : ℕ) :
    ‖∑ r ∈ range n, z ^ r‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq h1, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz]; norm_num

theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : z ^ (n + 1) - 1 = z ^ n * (z - 1) + (z ^ n - 1) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul]
    push_cast
    linarith

theorem re_nonneg_of_near_one {z : ℂ} (h : ‖z - 1‖ ≤ 1) : 0 ≤ z.re := by
  have := (abs_le.1 ((Complex.abs_re_le_norm (z - 1)).trans h)).1
  simp at this
  linarith

theorem half_add_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖(1 + z) / 2‖ ^ 2 = 1 - ‖z - 1‖ ^ 2 / 4 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have h1 : ‖(1 + z) / 2‖ ^ 2 = ((1 + z.re) ^ 2 + z.im ^ 2) / 4 := by
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have h2 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [h1, h2]
  linarith

/-- The real parts of a run of powers of a unit number have large sum unless the distance of this
number to `1` lies in an intermediate range. -/
theorem sum_re_pow_ge {z : ℂ} (hz : ‖z‖ = 1) (a n : ℕ) {c : ℝ} (hc : 0 < c)
    (h : (a + n) * ‖z - 1‖ ≤ 1 ∨ 2 ≤ c * n * ‖z - 1‖) :
    -(c * n) ≤ ∑ r ∈ range n, (z ^ (a + r)).re := by
  rcases h with h | h
  · have : 0 ≤ ∑ r ∈ range n, (z ^ (a + r)).re := by
      refine sum_nonneg fun r hr => re_nonneg_of_near_one ((norm_pow_sub_one_le hz _).trans ?_)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h
      have := (mem_range.1 hr).le
      push_cast
      have : (r : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have h2 : 0 ≤ c * n := by positivity
    linarith
  · have h0 : 0 < ‖z - 1‖ := by
      rcases (norm_nonneg (z - 1)).eq_or_lt with h0 | h0
      · rw [← h0] at h; norm_num at h
      · exact h0
    have h1 : z ≠ 1 := fun h => by simp [h] at h0
    have h2 : ∑ r ∈ range n, (z ^ (a + r)).re = (z ^ a * ∑ r ∈ range n, z ^ r).re := by
      rw [mul_sum, Complex.re_sum]
      simp_rw [pow_add]
    rw [h2]
    have h3 : ‖z ^ a * ∑ r ∈ range n, z ^ r‖ ≤ c * n := by
      rw [norm_mul, norm_pow, hz, one_pow, one_mul]
      refine (norm_geom_sum_le hz h1 n).trans ?_
      rwa [div_le_iff₀ h0]
    exact (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The weights in the binomial expansion of `∏ j, ((1 + ω j) / 2) ^ L`. -/
noncomputable def wt (L : ℕ) (k : σ → Fin (L + 1)) : ℝ := ∏ j, ((L.choose (k j) : ℝ) / 2 ^ L)

/-- The monomials in the binomial expansion. -/
noncomputable def mono (L : ℕ) (ω : σ → ℂ) (k : σ → Fin (L + 1)) : ℂ := ∏ j, ω j ^ (k j : ℕ)

omit [DecidableEq σ] in
theorem wt_nonneg (L : ℕ) (k : σ → Fin (L + 1)) : 0 ≤ wt L k :=
  prod_nonneg fun _ _ => by positivity

theorem sum_wt_mono (L : ℕ) (ω : σ → ℂ) (Q : ℕ) :
    ∑ k, (wt L k : ℂ) * mono L ω k ^ Q = ∏ j, ((1 + ω j ^ Q) / 2) ^ L := by
  have h1 : ∀ j, ((1 + ω j ^ Q) / 2) ^ L
      = ∑ i : Fin (L + 1), ((L.choose i : ℂ) / 2 ^ L) * (ω j ^ Q) ^ (i : ℕ) := by
    intro j
    rw [Fin.sum_univ_eq_sum_range (fun i => ((L.choose i : ℂ) / 2 ^ L) * (ω j ^ Q) ^ i) (L + 1),
      div_pow, add_comm, add_pow, sum_div]
    exact sum_congr rfl fun i _ => by simp; ring
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun k _ => ?_
  rw [prod_mul_distrib, wt, mono, ← prod_pow]
  push_cast
  congr 1
  exact prod_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm]

theorem sum_wt (L : ℕ) : ∑ k : σ → Fin (L + 1), wt L k = 1 := by
  have h := sum_wt_mono (σ := σ) L (fun _ => 1) 0
  simp only [pow_zero, mul_one] at h
  norm_num at h
  exact_mod_cast h

omit [DecidableEq σ] in
theorem norm_mono {L : ℕ} {ω : σ → ℂ} (hω : ∀ j, ‖ω j‖ = 1) (k : σ → Fin (L + 1)) :
    ‖mono L ω k‖ = 1 := by
  rw [mono, norm_prod]
  exact prod_eq_one fun j _ => by rw [norm_pow, hω, one_pow]

theorem normSq_sum_wt (L : ℕ) (ω : σ → ℂ) (Q : ℕ) :
    ‖∏ j, ((1 + ω j ^ Q) / 2) ^ L‖ ^ 2
      = ∑ k : σ → Fin (L + 1), ∑ l : σ → Fin (L + 1), wt L k * wt L l *
        ((mono L ω k * (starRingEnd ℂ) (mono L ω l)) ^ Q).re := by
  rw [← sum_wt_mono, ← Complex.normSq_eq_norm_sq]
  have h : ((Complex.normSq (∑ k, (wt L k : ℂ) * mono L ω k ^ Q) : ℝ) : ℂ)
      = ∑ k : σ → Fin (L + 1), ∑ l : σ → Fin (L + 1), ((wt L k * wt L l : ℝ) : ℂ) *
        (mono L ω k * (starRingEnd ℂ) (mono L ω l)) ^ Q := by
    rw [← Complex.mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  exact sum_congr rfl fun l _ => by rw [Complex.re_ofReal_mul]

/-- If no `Q` in a run of multiples of `D` is a common approximate period, one of finitely many
unit numbers is at an intermediate distance from `1`. -/
theorem intermediate_of_fail {L : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hL : (1 - γ ^ 2 / 4) ^ L < 1 / (2 * (L + 1 : ℝ) ^ Fintype.card σ))
    {ω : σ → ℂ} (hω : ∀ j, ‖ω j‖ = 1) (D a n : ℕ) (hn : 0 < n)
    (hfail : ∀ r < n, ∃ j, γ < ‖ω j ^ (D * (a + r)) - 1‖) :
    ∃ k l : σ → Fin (L + 1),
      1 < (a + n) * ‖(mono L ω k * (starRingEnd ℂ) (mono L ω l)) ^ D - 1‖ ∧
      n * ‖(mono L ω k * (starRingEnd ℂ) (mono L ω l)) ^ D - 1‖
        < 4 * (L + 1 : ℝ) ^ Fintype.card σ := by
  by_contra! hcon
  set P : ℝ := (L + 1 : ℝ) ^ Fintype.card σ
  have hP : 0 < P := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set ψ := fun k l : σ → Fin (L + 1) => (mono L ω k * (starRingEnd ℂ) (mono L ω l)) ^ D
  have hψ : ∀ k l, ‖ψ k l‖ = 1 := fun k l => by
    simp only [ψ, norm_pow, norm_mul, RCLike.norm_conj, norm_mono hω]; norm_num
  have hup : ∀ r < n, ‖∏ j, ((1 + ω j ^ (D * (a + r))) / 2) ^ L‖ ^ 2 ≤ (1 - γ ^ 2 / 4) ^ L := by
    intro r hr
    obtain ⟨j, hj⟩ := hfail r hr
    rw [norm_prod, ← prod_pow]
    have h1 : ∀ i, ‖ω i ^ (D * (a + r))‖ = 1 := fun i => by rw [norm_pow, hω, one_pow]
    have h2 : ∀ i, ‖((1 + ω i ^ (D * (a + r))) / 2) ^ L‖ ^ 2
        = (1 - ‖ω i ^ (D * (a + r)) - 1‖ ^ 2 / 4) ^ L := fun i => by
      rw [norm_pow, ← pow_mul, mul_comm L 2, pow_mul, half_add_sq (h1 i)]
    simp_rw [h2]
    have h3 : ∀ i, 0 ≤ 1 - ‖ω i ^ (D * (a + r)) - 1‖ ^ 2 / 4 := fun i => by
      rw [← half_add_sq (h1 i)]; positivity
    rw [← mul_prod_erase univ _ (mem_univ j)]
    have h4 : ∏ x ∈ univ.erase j, (1 - ‖ω x ^ (D * (a + r)) - 1‖ ^ 2 / 4) ^ L ≤ 1 := by
      refine prod_le_one₀ (fun i _ => pow_nonneg (h3 i) _) fun i _ => pow_le_one₀ (h3 i) ?_
      have : 0 ≤ ‖ω i ^ (D * (a + r)) - 1‖ ^ 2 := by positivity
      linarith
    have h5 : (1 - ‖ω j ^ (D * (a + r)) - 1‖ ^ 2 / 4) ^ L ≤ (1 - γ ^ 2 / 4) ^ L := by
      refine pow_le_pow_left₀ (h3 j) ?_ _
      have : γ ^ 2 ≤ ‖ω j ^ (D * (a + r)) - 1‖ ^ 2 := pow_le_pow_left₀ hγ.le hj.le 2
      linarith
    calc _ ≤ (1 - ‖ω j ^ (D * (a + r)) - 1‖ ^ 2 / 4) ^ L * 1 :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg (h3 j) _)
      _ ≤ _ := by rwa [mul_one]
  have hdiag : 1 / P ≤ ∑ k : σ → Fin (L + 1), wt L k * wt L k := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (σ → Fin (L + 1))))
      (f := fun k => wt L k)
    rw [sum_wt] at h
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    push_cast at h
    rw [div_le_iff₀ hP, mul_comm]
    simpa [sq] using h
  have hlow : ∀ k l, (if k = l then (n : ℝ) else 0) - 1 / (2 * P) * n
      ≤ ∑ r ∈ range n, ((ψ k l) ^ (a + r)).re := by
    intro k l
    split_ifs with h
    · subst h
      have h1 : ψ k k = 1 := by
        simp only [ψ]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mono hω]; norm_num
      rw [h1]
      simp only [one_pow, Complex.one_re, sum_const, card_range, nsmul_eq_mul, mul_one]
      have : 0 ≤ 1 / (2 * P) * (n : ℝ) := by positivity
      linarith
    · rw [zero_sub]
      refine sum_re_pow_ge (hψ k l) a n (by positivity) ?_
      by_cases h1 : (a + n : ℝ) * ‖ψ k l - 1‖ ≤ 1
      · exact .inl h1
      · right
        have := hcon k l (not_le.1 h1)
        have h2 : 1 / (2 * P) * n * ‖ψ k l - 1‖ = (n * ‖ψ k l - 1‖) / (2 * P) := by ring
        rw [h2, le_div_iff₀ (by positivity)]
        linarith
  have hsum : ∑ r ∈ range n, ‖∏ j, ((1 + ω j ^ (D * (a + r))) / 2) ^ L‖ ^ 2
      = ∑ k : σ → Fin (L + 1), ∑ l : σ → Fin (L + 1), wt L k * wt L l *
        ∑ r ∈ range n, ((ψ k l) ^ (a + r)).re := by
    simp_rw [normSq_sum_wt, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
    simp only [ψ]
    rw [← pow_mul]
  have h1 : ∑ r ∈ range n, ‖∏ j, ((1 + ω j ^ (D * (a + r))) / 2) ^ L‖ ^ 2
      ≤ n * (1 - γ ^ 2 / 4) ^ L := by
    have := sum_le_card_nsmul (range n) _ _ fun r hr => hup r (mem_range.1 hr)
    simpa using this
  have h2 : n * (1 / (2 * P)) ≤ ∑ r ∈ range n, ‖∏ j, ((1 + ω j ^ (D * (a + r))) / 2) ^ L‖ ^ 2 := by
    rw [hsum]
    have h3 : ∑ k : σ → Fin (L + 1), ∑ l : σ → Fin (L + 1), wt L k * wt L l *
        ((if k = l then (n : ℝ) else 0) - 1 / (2 * P) * n)
        ≤ ∑ k : σ → Fin (L + 1), ∑ l : σ → Fin (L + 1), wt L k * wt L l *
        ∑ r ∈ range n, ((ψ k l) ^ (a + r)).re :=
      sum_le_sum fun k _ => sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hlow k l) (mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _))
    refine le_trans ?_ h3
    have h4 : ∑ k : σ → Fin (L + 1), ∑ l : σ → Fin (L + 1), wt L k * wt L l *
        ((if k = l then (n : ℝ) else 0) - 1 / (2 * P) * n)
        = n * ∑ k : σ → Fin (L + 1), wt L k * wt L k - 1 / (2 * P) * n := by
      simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      congr 1
      · rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      · simp_rw [← sum_mul, ← mul_sum, sum_wt, mul_one]
        rw [sum_wt, one_mul]
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left hdiag hn'.le
    have h6 : (n : ℝ) * (1 / P) = 2 * (n * (1 / (2 * P))) := by field_simp
    linarith
  have h3 := mul_lt_mul_of_pos_left hL hn'
  linarith

theorem exists_exponent (m : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ L : ℕ, ρ ^ L < 1 / (2 * (L + 1 : ℝ) ^ m) := by
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ m * ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one m h0 h1
  have h3 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ m * ρ ^ n < 1 / (2 * 2 ^ m) :=
    h2.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn, hn1⟩ := (h3.and (eventually_ge_atTop 1)).exists
  refine ⟨n, ?_⟩
  have hn2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [lt_div_iff₀ (by positivity)] at hn ⊢
  have h4 : ((n : ℝ) + 1) ^ m ≤ (2 * n) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  calc ρ ^ n * (2 * ((n : ℝ) + 1) ^ m) ≤ ρ ^ n * (2 * (2 * n) ^ m) := by gcongr
    _ = (n : ℝ) ^ m * ρ ^ n * (2 * 2 ^ m) := by rw [mul_pow]; ring
    _ < 1 := hn

/-- All but boundedly many members of a sparse sequence of lengths admit a common approximate
period that is divisible by `D`. The constants do not depend on the unit numbers `ω j`. -/
theorem exists_common_period (σ : Type*) [Fintype σ] [DecidableEq σ] {γ η : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hη : 0 < η) (D : ℕ) (hD : 0 < D) :
    ∃ J₀ R₀ H₀ : ℕ, 2 ≤ R₀ ∧ 0 < H₀ ∧ ∀ (ω : σ → ℂ), (∀ j, ‖ω j‖ = 1) → ∀ (F : ℕ → ℕ),
      (∀ k, H₀ ≤ F k) → (∀ i j, i < j → R₀ * F i ≤ F j) → ∀ (S : Finset ℕ),
      (∀ k ∈ S, ¬ ∃ Q, D ∣ Q ∧ F k ≤ Q ∧ (Q : ℝ) ≤ (1 + η) * F k ∧ ∀ j, ‖ω j ^ Q - 1‖ ≤ γ) →
      #S ≤ J₀ := by
  classical
  obtain ⟨L, hL⟩ := exists_exponent (Fintype.card σ) (ρ := 1 - γ ^ 2 / 4) (by nlinarith)
    (by nlinarith [pow_pos hγ 2])
  set P : ℝ := (L + 1 : ℝ) ^ Fintype.card σ
  have hP : 0 < P := by positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set R₀ : ℕ := ⌈16 * P * (1 + η) / η⌉₊ + 2
  set H₀ : ℕ := ⌈4 * D / η⌉₊ + 1
  refine ⟨Fintype.card ((σ → Fin (L + 1)) × (σ → Fin (L + 1))), R₀, H₀, by omega, by omega, ?_⟩
  intro ω hω F hF hsep S hS
  have key : ∀ k ∈ S, ∃ p : (σ → Fin (L + 1)) × (σ → Fin (L + 1)),
      D < (1 + η) * F k * ‖(mono L ω p.1 * (starRingEnd ℂ) (mono L ω p.2)) ^ D - 1‖ ∧
      η * F k * ‖(mono L ω p.1 * (starRingEnd ℂ) (mono L ω p.2)) ^ D - 1‖ < 16 * P * D := by
    intro k hk
    have hbig : 4 * D / η ≤ F k := by
      have h1 : 4 * D / η ≤ (⌈4 * D / η⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((H₀ : ℕ) : ℝ) ≤ F k := by exact_mod_cast hF k
      simp only [H₀] at h2
      push_cast at h2
      linarith
    rw [div_le_iff₀ hη] at hbig
    set a := ⌈(F k : ℝ) / D⌉₊
    set n := ⌊η * F k / (2 * D)⌋₊
    have ha1 : (F k : ℝ) ≤ D * a := by
      have : (F k : ℝ) / D ≤ a := Nat.le_ceil _
      rwa [div_le_iff₀ hD', mul_comm] at this
    have ha2 : (D : ℝ) * a < F k + D := by
      have : (a : ℝ) < F k / D + 1 := Nat.ceil_lt_add_one (by positivity)
      calc (D : ℝ) * a < D * (F k / D + 1) := by gcongr
        _ = F k + D := by field_simp
    have hn1 : (D : ℝ) * n ≤ η * F k / 2 := by
      have : (n : ℝ) ≤ η * F k / (2 * D) := Nat.floor_le (by positivity)
      calc (D : ℝ) * n ≤ D * (η * F k / (2 * D)) := by gcongr
        _ = η * F k / 2 := by field_simp
    have hn2 : η * F k / 4 ≤ D * n := by
      have : η * F k / (2 * D) < n + 1 := Nat.lt_floor_add_one _
      have h3 : D * (η * F k / (2 * D)) < D * (n + 1) := by gcongr
      have h4 : D * (η * F k / (2 * D)) = η * F k / 2 := by field_simp
      nlinarith
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hn2
        push_cast at hn2
        nlinarith
      · exact h
    obtain ⟨p, q, h1, h2⟩ := intermediate_of_fail hγ hL hω D a n hn0 (by
      intro r hr
      by_contra! hcon
      refine hS k hk ⟨D * (a + r), dvd_mul_right _ _, ?_, ?_, hcon⟩
      · have : (F k : ℝ) ≤ D * (a + r) := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
        exact_mod_cast this
      · have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr.le
        push_cast
        nlinarith)
    refine ⟨(p, q), ?_, ?_⟩
    · set x := ‖(mono L ω p * (starRingEnd ℂ) (mono L ω q)) ^ D - 1‖
      have hx : 0 ≤ x := norm_nonneg _
      calc (D : ℝ) < D * ((a + n) * x) := by nlinarith
        _ = (D * a + D * n) * x := by ring
        _ ≤ (1 + η) * F k * x := by gcongr; nlinarith
    · set x := ‖(mono L ω p * (starRingEnd ℂ) (mono L ω q)) ^ D - 1‖
      have hx : 0 ≤ x := norm_nonneg _
      calc η * F k * x ≤ 4 * (D * n) * x := mul_le_mul_of_nonneg_right (by linarith) hx
        _ = 4 * D * (n * x) := by ring
        _ < 4 * D * (4 * P) := by gcongr
        _ = 16 * P * D := by ring
  choose! g hg1 hg2 using key
  refine card_le_card_of_injOn g (fun _ _ => mem_univ _) ?_
  have hlt : ∀ i ∈ S, ∀ j ∈ S, i < j → g i ≠ g j := by
    intro i hi j hj hij h
    have h1 := hg1 i hi
    have h2 := hg2 j hj
    rw [← h] at h2
    set x := ‖(mono L ω (g i).1 * (starRingEnd ℂ) (mono L ω (g i).2)) ^ D - 1‖
    have hx : 0 ≤ x := norm_nonneg _
    have h3 : (R₀ : ℝ) * F i ≤ F j := by exact_mod_cast hsep i j hij
    have h4 : 16 * P * (1 + η) / η ≤ R₀ := by
      have : 16 * P * (1 + η) / η ≤ (⌈16 * P * (1 + η) / η⌉₊ : ℝ) := Nat.le_ceil _
      simp only [R₀]; push_cast; linarith
    rw [div_le_iff₀ hη] at h4
    have h5 : 16 * P * ((1 + η) * F i * x) ≤ η * F j * x := by
      calc 16 * P * ((1 + η) * F i * x) = 16 * P * (1 + η) * (F i * x) := by ring
        _ ≤ R₀ * η * (F i * x) := by gcongr
        _ = η * (R₀ * F i) * x := by ring
        _ ≤ η * F j * x := by gcongr
    have h6 : 16 * P * D < 16 * P * ((1 + η) * F i * x) := by gcongr
    linarith
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hlt i hi j hj hij h).elim
  · exact hij
  · exact (hlt j hj i hi hij h.symm).elim

end AckelsbergRichterStability
