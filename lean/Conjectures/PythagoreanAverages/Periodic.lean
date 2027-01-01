import Conjectures.PythagoreanAverages.Counting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Periodic
import Mathlib.Analysis.Complex.Basic

/-!
# Pythagorean averages: periodic functions on the integer triangles

The normalized sums of a periodic function over the integer triangles converge.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology

/-- The sum over one period does not depend on its position. -/
theorem sum_period {d : ℕ} {ψ : ℕ → ℂ} (h : ∀ n, ψ (n + d) = ψ n) (K : ℕ) :
    ∑ i ∈ range d, ψ (K + 1 + i) = ∑ i ∈ range d, ψ (1 + i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 := sum_range_succ (fun i => ψ (K + 1 + i)) d
    have h2 := sum_range_succ' (fun i => ψ (K + 1 + i)) d
    rw [h1, h] at h2
    rw [← ih]
    have h3 := add_right_cancel h2
    rw [h3]
    exact sum_congr rfl fun i _ => by congr 1; ring

/-- Sums of a bounded periodic function differ from a linear function by a bounded amount. -/
theorem sum_periodic {d : ℕ} (hd : 0 < d) {ψ : ℕ → ℂ} (h : ∀ n, ψ (n + d) = ψ n) {C : ℝ}
    (hC : ∀ n, ‖ψ n‖ ≤ C) (K : ℕ) :
    ‖∑ n ∈ Icc 1 K, ψ n - K * ((d : ℂ)⁻¹ * ∑ i ∈ range d, ψ (1 + i))‖ ≤ 2 * d * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set ρ : ℂ := (d : ℂ)⁻¹ * ∑ i ∈ range d, ψ (1 + i) with hρ
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hρC : ‖ρ‖ ≤ C := by
    rw [hρ, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hd)]
    refine (norm_sum_le_of_le _ fun i _ => hC _).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  set D : ℕ → ℂ := fun K => ∑ n ∈ Icc 1 K, ψ n - K * ρ with hD
  have hper : Function.Periodic D d := by
    intro K
    have h1 : ∀ j, ∑ n ∈ Icc 1 (K + j), ψ n = ∑ n ∈ Icc 1 K, ψ n + ∑ i ∈ range j, ψ (K + 1 + i) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, sum_Icc_succ_top (by omega), ih, sum_range_succ, add_assoc]
        congr 3; ring
    have h2 : (d : ℂ) * ρ = ∑ i ∈ range d, ψ (1 + i) := by rw [hρ, mul_inv_cancel_left₀ hd']
    simp only [hD]
    rw [h1, sum_period h, ← h2]; push_cast; ring
  change ‖D K‖ ≤ _
  rw [← hper.map_mod_nat K]
  have hlt : K % d < d := Nat.mod_lt _ hd
  have h3 : ((K % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hlt.le
  simp only [hD]
  refine (norm_sub_le _ _).trans ?_
  have h4 : ‖∑ n ∈ Icc 1 (K % d), ψ n‖ ≤ d * C := by
    refine (norm_sum_le_of_le _ fun i _ => hC _).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right h3 hC0
  have h5 : ‖((K % d : ℕ) : ℂ) * ρ‖ ≤ d * C := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul h3 hρC (norm_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- Weighted sums of a function with bounded partial sums. -/
theorem norm_sum_weight_le {g : ℕ → ℂ} {B : ℝ} (hB : ∀ K, ‖∑ n ∈ Icc 1 K, g n‖ ≤ B) (N : ℕ) :
    ‖∑ m ∈ Icc 1 N, (m : ℂ) * g m‖ ≤ 2 * B * N := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 : ∀ N : ℕ, ∑ m ∈ Icc 1 N, (m : ℂ) * g m =
      N * ∑ n ∈ Icc 1 N, g n - ∑ j ∈ range N, ∑ n ∈ Icc 1 j, g n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_range_succ, ih]
      push_cast; ring
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖(N : ℂ) * ∑ n ∈ Icc 1 N, g n‖ ≤ N * B := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hB N) (Nat.cast_nonneg _)
  have h3 : ‖∑ j ∈ range N, ∑ n ∈ Icc 1 j, g n‖ ≤ N * B := by
    refine (norm_sum_le_of_le _ fun j _ => hB j).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  linarith

theorem sum_tri {c : ℕ} (hc : 0 < c) (N : ℕ) (φ : ℕ × ℕ → ℂ) :
    ∑ x ∈ tri c N, φ x = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 ((m - 1) / c), φ (m, n) := by
  rw [sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1, x.2⟩) (fun y _ => (y.1, y.2)) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl
  · intro x hx
    have h := mem_tri.mp hx
    rw [mem_sigma, mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hc]
    refine ⟨h.1.1, h.1.2.1, ?_⟩
    have := h.2
    rw [mul_comm] at this
    exact Nat.le_sub_one_of_lt this
  · rintro ⟨m, n⟩ hy
    rw [mem_sigma, mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hc] at hy
    obtain ⟨h1, h2, h3⟩ := hy
    have h4 : c * n < m := by
      change n * c ≤ m - 1 at h3
      change 1 ≤ m ∧ m ≤ N at h1
      rw [mul_comm]; omega
    have h5 : n ≤ c * n := Nat.le_mul_of_pos_left n hc
    exact mem_tri.mpr ⟨⟨h1, h2, by change 1 ≤ m ∧ m ≤ N at h1; change n ≤ N; omega⟩, h4⟩

/-- **Periodic averages converge** over the integer triangles. -/
theorem tendsto_periodic {c d : ℕ} (hc : 0 < c) (hd : 0 < d) {φ : ℕ × ℕ → ℂ}
    (h1 : ∀ m n, φ (m + d, n) = φ (m, n)) (h2 : ∀ m n, φ (m, n + d) = φ (m, n)) {C : ℝ}
    (hC : ∀ x, ‖φ x‖ ≤ C) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ tri c N, φ x) atTop (𝓝 L) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  let ρ : ℕ → ℂ := fun m => (d : ℂ)⁻¹ * ∑ i ∈ range d, φ (m, 1 + i)
  have hρper : ∀ m, ρ (m + d) = ρ m := fun m => by simp only [ρ, h1]
  have hρC : ∀ m, ‖ρ m‖ ≤ C := fun m => by
    simp only [ρ]
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hd)]
    refine (norm_sum_le_of_le _ fun i _ => hC _).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  set σ : ℂ := (d : ℂ)⁻¹ * ∑ i ∈ range d, ρ (1 + i)
  refine ⟨σ / (2 * c), ?_⟩
  set B : ℝ := 2 * d * C
  have hB0 : 0 ≤ B := by positivity
  have hrow : ∀ m, 1 ≤ m → ‖∑ n ∈ Icc 1 ((m - 1) / c), φ (m, n) - (c : ℂ)⁻¹ * (m * ρ m)‖ ≤ B + C := by
    intro m hm
    have e1 := sum_periodic hd (fun n => h2 m n) (fun n => hC (m, n)) ((m - 1) / c)
    have e2 : ‖(((m - 1) / c : ℕ) : ℂ) * ρ m - (c : ℂ)⁻¹ * (m * ρ m)‖ ≤ C := by
      have e3 : (((m - 1) / c : ℕ) : ℂ) * ρ m - (c : ℂ)⁻¹ * (m * ρ m) =
          (((((m - 1) / c : ℕ) : ℝ) - m / c : ℝ) : ℂ) * ρ m := by push_cast; field_simp
      rw [e3, norm_mul, Complex.norm_real]
      refine (mul_le_mul ?_ (hρC m) (norm_nonneg _) zero_le_one).trans_eq (one_mul C)
      rw [Real.norm_eq_abs, abs_le]
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
      have e4 := Nat.div_add_mod (m - 1) c
      have e5 := Nat.mod_lt (m - 1) hc
      have e6 : (m : ℝ) = c * (((m - 1) / c : ℕ) : ℝ) + ((m - 1) % c : ℕ) + 1 := by
        exact_mod_cast (by omega : m = c * ((m - 1) / c) + (m - 1) % c + 1)
      have e7 : (((m - 1) % c : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast e5
      have e8 : (((m - 1) / c : ℕ) : ℝ) - m / c = -((((m - 1) % c : ℕ) + 1) / c) := by
        rw [eq_neg_iff_add_eq_zero]; field_simp; linarith
      rw [e8]
      have e9 : ((((m - 1) % c : ℕ) : ℝ) + 1) / c ≤ 1 := by rw [div_le_one hcpos]; exact e7
      have e10 : 0 ≤ ((((m - 1) % c : ℕ) : ℝ) + 1) / c := by positivity
      constructor <;> linarith
    calc _ = ‖(∑ n ∈ Icc 1 ((m - 1) / c), φ (m, n) - (((m - 1) / c : ℕ) : ℂ) * ρ m) +
          ((((m - 1) / c : ℕ) : ℂ) * ρ m - (c : ℂ)⁻¹ * (m * ρ m))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add e1 e2)
  have hcol : ∀ N : ℕ, ‖∑ m ∈ Icc 1 N, (m : ℂ) * (ρ m - σ)‖ ≤ 2 * B * N := by
    refine norm_sum_weight_le fun K => ?_
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact sum_periodic hd hρper hρC K
  have hgauss : ∀ N : ℕ, ∑ m ∈ Icc 1 N, (m : ℂ) = (N : ℂ) ^ 2 / 2 + N / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [sum_Icc_succ_top (by omega), ih]; push_cast; ring
  set A : ℝ := B + C + 2 * B + C
  have hmain : ∀ N : ℕ, ‖∑ x ∈ tri c N, φ x - (N : ℂ) ^ 2 * (σ / (2 * c))‖ ≤ A * N := by
    intro N
    have e1 : ‖∑ m ∈ Icc 1 N, (∑ n ∈ Icc 1 ((m - 1) / c), φ (m, n) - (c : ℂ)⁻¹ * (m * ρ m))‖ ≤
        (B + C) * N := by
      refine (norm_sum_le_of_le _ fun m hm => hrow m (mem_Icc.mp hm).1).trans ?_
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    have e2 : ∑ x ∈ tri c N, φ x - (N : ℂ) ^ 2 * (σ / (2 * c)) =
        ∑ m ∈ Icc 1 N, (∑ n ∈ Icc 1 ((m - 1) / c), φ (m, n) - (c : ℂ)⁻¹ * (m * ρ m)) +
          (c : ℂ)⁻¹ * ∑ m ∈ Icc 1 N, (m : ℂ) * (ρ m - σ) + (c : ℂ)⁻¹ * ((N / 2 : ℂ) * σ) := by
      have e3 : ∑ m ∈ Icc 1 N, (m : ℂ) * (ρ m - σ) =
          ∑ m ∈ Icc 1 N, (m : ℂ) * ρ m - ((N : ℂ) ^ 2 / 2 + N / 2) * σ := by
        rw [← hgauss, sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun m _ => by ring
      rw [sum_tri hc, sum_sub_distrib, ← mul_sum, e3]
      field_simp; ring
    rw [e2]
    have hcinv : ‖(c : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ hc1
    have e4 : ‖(c : ℂ)⁻¹ * ∑ m ∈ Icc 1 N, (m : ℂ) * (ρ m - σ)‖ ≤ 2 * B * N := by
      rw [norm_mul]
      exact (mul_le_mul hcinv (hcol N) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hσC : ‖σ‖ ≤ C := by
      simp only [σ]
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hd)]
      refine (norm_sum_le_of_le _ fun i _ => hρC _).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
    have e5 : ‖(c : ℂ)⁻¹ * ((N / 2 : ℂ) * σ)‖ ≤ C * N := by
      rw [norm_mul]
      refine (mul_le_mul hcinv le_rfl (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hσC this, norm_nonneg σ, mul_nonneg this (norm_nonneg σ)]
    refine (norm_add₃_le).trans ?_
    simp only [A]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun N : ℕ => A * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (by omega : N ≠ 0))
  have e : ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ tri c N, φ x - σ / (2 * c) =
      ((N : ℂ) ^ 2)⁻¹ * (∑ x ∈ tri c N, φ x - (N : ℂ) ^ 2 * (σ / (2 * c))) := by
    rw [mul_sub, inv_mul_cancel_left₀ hN2]
  rw [e, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  refine (hmain N).trans (le_of_eq ?_)
  field_simp

/-- A sequence that can be approximated by convergent sequences converges. -/
theorem exists_lim_of_approx {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {u : ℕ → E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (v : ℕ → E) (L : E), Tendsto v atTop (𝓝 L) ∧
      ∀ᶠ N in atTop, ‖u N - v N‖ ≤ ε) : ∃ L, Tendsto u atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨v, L, hv, he⟩ := h (ε / 5) (by positivity)
  have h1 := he.and (Metric.tendsto_nhds.mp hv (ε / 5) (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h1
  have h2 : ∀ N ≥ N₀, dist (u N) L ≤ 2 * (ε / 5) := fun N hN => by
    have h3 := hN₀ N hN
    have h4 := dist_triangle (u N) (v N) L
    have h5 : dist (u N) (v N) ≤ ε / 5 := (dist_eq_norm _ _).trans_le h3.1
    linarith [h3.2]
  refine ⟨N₀, fun N hN => ?_⟩
  have h3 := dist_triangle_right (u N) (u N₀) L
  linarith [h2 N hN, h2 N₀ le_rfl]

end PythagoreanAverages

end
