import Conjectures.BugeaudCantorSelfNormal.Words
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Orbits with a changing parameter

For a nondecreasing family of bases `β y` and starting points `ξ y`, `y ∈ [0, 1]`, the words of the
first `n` digits are lexicographically nondecreasing in `y`, and on the parameters with a common
word the `n`-th orbit point is close to an affine function.
-/

open Set PisotRajchmanNormality

namespace BugeaudCantorSelfNormal

/-- The `n`-th orbit point for the parameter `y`. -/
noncomputable def orb (β ξ : ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ := (greedy (β y))^[n] (ξ y)

/-- The first `n` digits for the parameter `y`. -/
noncomputable def word (β ξ : ℝ → ℝ) (n : ℕ) (y : ℝ) : List ℕ := digs (β y) n (ξ y)

/-- A nondecreasing, uniformly differentiable family of bases and starting points on `[0, 1]`. -/
structure Family (β ξ β' ξ' : ℝ → ℝ) (A B D κ : ℝ) : Prop where
  one_lt : 1 < A
  base : ∀ y ∈ Icc (0 : ℝ) 1, β y ∈ Icc A B
  start : ∀ y ∈ Icc (0 : ℝ) 1, ξ y ∈ Icc (0 : ℝ) 1
  mono_base : MonotoneOn β (Icc 0 1)
  mono_start : MonotoneOn ξ (Icc 0 1)
  D_nonneg : 0 ≤ D
  base_lip : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |β y - β s| ≤ D * |y - s|
  start_lip : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |ξ y - ξ s| ≤ D * |y - s|
  base_deriv : ∀ y ∈ Icc (0 : ℝ) 1, β' y ∈ Icc 0 D
  start_deriv : ∀ y ∈ Icc (0 : ℝ) 1, ξ' y ∈ Icc 0 D
  approx : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |y - s| ≤ δ →
    |β y - β s - β' s * (y - s)| ≤ ε * |y - s| ∧ |ξ y - ξ s - ξ' s * (y - s)| ≤ ε * |y - s|
  κ_pos : 0 < κ
  nondeg : ∀ y ∈ Icc (0 : ℝ) 1, κ ≤ ξ' y + β' y * ξ y

lemma word_add (β ξ : ℝ → ℝ) (n k : ℕ) (y : ℝ) :
    word β ξ (n + k) y = word β ξ n y ++ digs (β y) k (orb β ξ n y) := digs_add _ _ _ _

/-- The weighted sum of the earlier orbit points. -/
noncomputable def hist (β ξ : ℝ → ℝ) (n : ℕ) (b s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (b⁻¹) ^ (j + 1) * orb β ξ j s

lemma sum_inv_le {b : ℝ} (hb : 1 < b) (n : ℕ) :
    ∑ j ∈ Finset.range n, (b⁻¹) ^ (j + 1) ≤ (b - 1)⁻¹ := by
  have hb1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hb0 : 0 < b⁻¹ := by positivity
  have h1 := (hasSum_geometric_of_lt_one hb0.le hb1).mul_right b⁻¹
  have h2 : (1 - b⁻¹)⁻¹ * b⁻¹ = (b - 1)⁻¹ := by
    have : b ≠ 0 := by linarith
    have : b - 1 ≠ 0 := by linarith
    field_simp
  rw [h2] at h1
  simp only [pow_succ]
  exact sum_le_hasSum _ (fun j _ => by positivity) h1

/-- The weights for two bases differ by at most a multiple of the difference of the bases. -/
lemma sum_inv_sub_le {A b b' : ℝ} (hA : 1 < A) (hb : A ≤ b) (hbb : b ≤ b') (n : ℕ) :
    ∑ j ∈ Finset.range n, ((b⁻¹) ^ (j + 1) - (b'⁻¹) ^ (j + 1)) ≤ ((A - 1)⁻¹) ^ 2 * (b' - b) := by
  have hs : ∀ {b : ℝ}, 1 < b → HasSum (fun j : ℕ => (b⁻¹) ^ (j + 1)) (b - 1)⁻¹ := by
    intro b hb
    have hb0 : 0 < b⁻¹ := by positivity
    have h1 := (hasSum_geometric_of_lt_one hb0.le (inv_lt_one_of_one_lt₀ hb)).mul_right b⁻¹
    have h2 : (1 - b⁻¹)⁻¹ * b⁻¹ = (b - 1)⁻¹ := by
      have : b ≠ 0 := by linarith
      have : b - 1 ≠ 0 := by linarith
      field_simp
    rw [h2] at h1
    simpa only [pow_succ] using h1
  have h1 := (hs (hA.trans_le hb)).sub (hs (hA.trans_le (hb.trans hbb)))
  refine (sum_le_hasSum _ (fun j _ => ?_) h1).trans ?_
  · have : b'⁻¹ ≤ b⁻¹ := inv_anti₀ (by linarith) hbb
    have h3 : 0 ≤ b'⁻¹ := inv_nonneg.2 (by linarith)
    exact sub_nonneg.2 (by gcongr)
  · have h2 : 0 < b - 1 := by linarith
    have h3 : 0 < b' - 1 := by linarith
    have h4 : (b - 1)⁻¹ - (b' - 1)⁻¹ = (b - 1)⁻¹ * (b' - 1)⁻¹ * (b' - b) := by field_simp; ring
    rw [h4, sq]
    have : 0 < A - 1 := by linarith
    have : 0 ≤ b' - b := by linarith
    gcongr
    linarith

namespace Family

variable {β ξ β' ξ' : ℝ → ℝ} {A B D κ : ℝ} (F : Family β ξ β' ξ' A B D κ)
include F

lemma one_lt_base {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : 1 < β y := F.one_lt.trans_le (F.base y hy).1

lemma orb_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) : orb β ξ n y ∈ Icc (0 : ℝ) 1 :=
  iterate_greedy_mem _ (F.start y hy) n

omit F in
lemma orb_mem' {y : ℝ} {n : ℕ} (hn : 1 ≤ n) : orb β ξ n y ∈ Ico (0 : ℝ) 1 :=
  iterate_greedy_mem' _ _ hn

lemma word_mono (n : ℕ) {y s : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (h : y ≤ s) :
    word β ξ n y ≤ word β ξ n s :=
  digs_mono (by linarith [F.one_lt_base hy]) (F.mono_base hy hs h) n (F.start y hy).1
    (F.mono_start hy hs h)

/-- Exact difference of the orbit points for two parameters with the same digits. -/
lemma orb_sub {y s : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (h : word β ξ n y = word β ξ n s) :
    orb β ξ n y - orb β ξ n s
      = β y ^ n * (ξ y - ξ s + (β y - β s) * hist β ξ n (β y) s) := by
  have hb : β y ≠ 0 := by linarith [F.one_lt_base hy]
  induction n with
  | zero => simp [orb, hist]
  | succ n ih =>
    rw [word_add, word_add] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [word])
    have ih := ih h1
    have h3 : ⌊β y * orb β ξ n y⌋₊ = ⌊β s * orb β ξ n s⌋₊ := by simpa [digs] using h2
    have h4 := nfloor_add_greedy (by linarith [F.one_lt_base hy] : 0 ≤ β y) (F.orb_mem hy n).1
    have h5 := nfloor_add_greedy (by linarith [F.one_lt_base hs] : 0 ≤ β s) (F.orb_mem hs n).1
    have h6 : ∀ z, orb β ξ (n + 1) z = greedy (β z) (orb β ξ n z) := fun z =>
      Function.iterate_succ_apply' _ _ _
    have h7 : β y ^ (n + 1) * (β y)⁻¹ ^ (n + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
    rw [h6, h6, hist, Finset.sum_range_succ, ← hist]
    rw [h3] at h4
    have h8 : greedy (β y) (orb β ξ n y) - greedy (β s) (orb β ξ n s)
        = β y * (orb β ξ n y - orb β ξ n s) + (β y - β s) * orb β ξ n s := by linarith
    rw [h8, ih, pow_succ]
    rw [pow_succ] at h7
    linear_combination (-(β y - β s) * orb β ξ n s) * h7

lemma hist_mem {b s : ℝ} (hb : A ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    hist β ξ n b s ∈ Icc 0 (A - 1)⁻¹ := by
  have hA := F.one_lt
  have hb0 : 0 < b⁻¹ := inv_pos.2 (by linarith)
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (F.orb_mem hs j).1, ?_⟩
  refine le_trans ?_ ((sum_inv_le (hA.trans_le hb) n).trans (inv_anti₀ (by linarith) (by linarith)))
  exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (by positivity) (F.orb_mem hs j).2

lemma hist_sub_le {b b' s : ℝ} (hb : A ≤ b) (hb' : A ≤ b') (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |hist β ξ n b s - hist β ξ n b' s| ≤ ((A - 1)⁻¹) ^ 2 * |b - b'| := by
  wlog h : b ≤ b' generalizing b b'
  · rw [abs_sub_comm, abs_sub_comm b]; exact this hb' hb (le_of_not_ge h)
  have hA := F.one_lt
  have h0 : ∀ j : ℕ, 0 ≤ (b⁻¹) ^ (j + 1) - (b'⁻¹) ^ (j + 1) := fun j => by
    have : b'⁻¹ ≤ b⁻¹ := inv_anti₀ (by linarith) h
    have h3 : 0 ≤ b'⁻¹ := inv_nonneg.2 (by linarith)
    exact sub_nonneg.2 (by gcongr)
  have h1 : hist β ξ n b s - hist β ξ n b' s
      = ∑ j ∈ Finset.range n, ((b⁻¹) ^ (j + 1) - (b'⁻¹) ^ (j + 1)) * orb β ξ j s := by
    rw [hist, hist, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (h0 j) (F.orb_mem hs j).1),
    abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ b' - b)]
  exact (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (h0 j) (F.orb_mem hs j).2).trans
    (sum_inv_sub_le hA hb h n)

/-- The Lipschitz constant of the orbit points relative to the power of the base. -/
lemma orb_lip {y s : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (h : word β ξ n y = word β ξ n s) :
    |orb β ξ n y - orb β ξ n s| ≤ β y ^ n * (D * (1 + (A - 1)⁻¹) * |y - s|) := by
  have hA := F.one_lt
  have h1 := F.hist_mem (F.base y hy).1 hs n
  have hb : 0 ≤ β y := by linarith [F.one_lt_base hy]
  have hD := F.D_nonneg
  rw [F.orb_sub hy hs n h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β y ^ n)]
  gcongr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h1.1]
  have h2 := F.start_lip y hy s hs
  have h3 : |β y - β s| * hist β ξ n (β y) s ≤ D * |y - s| * (A - 1)⁻¹ :=
    mul_le_mul (F.base_lip y hy s hs) h1.2 h1.1 (by positivity)
  linarith

/-- The slope of the affine approximation, relative to the power of the base. -/
lemma slope_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ξ' s + β' s * hist β ξ n (β s) s ∈ Icc (κ / B) (D * (1 + (A - 1)⁻¹)) := by
  have hA := F.one_lt
  have hb := F.base s hs
  have hb0 : 0 < β s := by linarith [hb.1]
  have hB0 : 0 < B := hb0.trans_le hb.2
  have h1 := F.hist_mem hb.1 hs n
  have h2 := F.start_deriv s hs
  have h3 := F.base_deriv s hs
  have hD := F.D_nonneg
  have h4 := F.start s hs
  constructor
  · have h5 : (β s)⁻¹ * ξ s ≤ hist β ξ n (β s) s := by
      have := Finset.single_le_sum (f := fun j => ((β s)⁻¹) ^ (j + 1) * orb β ξ j s)
        (fun j _ => mul_nonneg (by positivity) (F.orb_mem hs j).1) (Finset.mem_range.2 hn)
      simpa [orb, hist] using this
    have h6 : B⁻¹ * ξ s ≤ (β s)⁻¹ * ξ s :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hb0 hb.2) h4.1
    have h7 := mul_le_mul_of_nonneg_left (h6.trans h5) h3.1
    have h8 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hb.1, hb.2])
    have h9 : B⁻¹ * ξ' s ≤ ξ' s := mul_le_of_le_one_left h2.1 h8
    rw [div_eq_inv_mul]
    calc _ ≤ B⁻¹ * (ξ' s + β' s * ξ s) := by gcongr; exact F.nondeg s hs
      _ = B⁻¹ * ξ' s + β' s * (B⁻¹ * ξ s) := by ring
      _ ≤ _ := by linarith
  · have := mul_le_mul h3.2 h1.2 h1.1 hD
    linarith [h2.2]

/-- **Affine approximation** on the parameters with a common word. -/
lemma affine_approx {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ n, word β ξ n y = word β ξ n s → |y - s| ≤ δ → |β y ^ n - β s ^ n| ≤ δ * β s ^ n →
      |orb β ξ n y - (orb β ξ n s + β s ^ n * (ξ' s + β' s * hist β ξ n (β s) s) * (y - s))|
        ≤ ε * (β s ^ n * |y - s|) := by
  have hA := F.one_lt
  have hD := F.D_nonneg
  set G := (A - 1)⁻¹ with hG
  have hG0 : 0 < G := inv_pos.2 (by linarith)
  set V := D * (1 + G) with hV
  have hV0 : 0 ≤ V := by positivity
  set ε₁ := ε / (4 * (1 + G)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁, hap⟩ := F.approx ε₁ hε₁0
  set W := 2 * (D * (G ^ 2 * D)) + V + 1 with hW
  have hW0 : 0 < W := by positivity
  refine ⟨min δ₁ (min 1 (ε / (2 * W))), by positivity, fun y hy s hs n hw hys hpow => ?_⟩
  set δ := min δ₁ (min 1 (ε / (2 * W)))
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ * W ≤ ε / 2 := by
    calc _ ≤ ε / (2 * W) * W := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = _ := by field_simp
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hys
  obtain ⟨h1, h2⟩ := hap y hy s hs (hys.trans hδ1)
  have hby := F.base y hy
  have hbs := F.base s hs
  have hbs0 : 0 < β s ^ n := pow_pos (by linarith [hbs.1]) n
  have hby0 : 0 < β y ^ n := pow_pos (by linarith [hby.1]) n
  have h3 := F.hist_mem hby.1 hs n
  have h4 := F.hist_mem hbs.1 hs n
  have h5 := F.hist_sub_le hby.1 hbs.1 hs n
  have h6 := F.base_deriv s hs
  set Sy := hist β ξ n (β y) s
  set S0 := hist β ξ n (β s) s
  set Δ := y - s with hΔ
  have hsl : |ξ' s + β' s * S0| ≤ V := by
    have h8 := F.start_deriv s hs
    rw [abs_of_nonneg (add_nonneg h8.1 (mul_nonneg h6.1 h4.1))]
    have := mul_le_mul h6.2 h4.2 h4.1 hD
    linarith [h8.2]
  have hP2 : β y ^ n ≤ 2 * β s ^ n := by
    have := (abs_le.1 hpow).2
    nlinarith
  have e1 : orb β ξ n y - (orb β ξ n s + β s ^ n * (ξ' s + β' s * S0) * Δ)
      = β y ^ n * ((ξ y - ξ s - ξ' s * Δ) + (β y - β s - β' s * Δ) * Sy + β' s * Δ * (Sy - S0))
        + (β y ^ n - β s ^ n) * ((ξ' s + β' s * S0) * Δ) := by
    have := F.orb_sub hy hs n hw
    linear_combination this
  have h9 : |β' s * Δ * (Sy - S0)| ≤ D * (G ^ 2 * D) * δ * |Δ| := by
    rw [abs_mul, abs_mul, abs_of_nonneg h6.1]
    have h10 : |Sy - S0| ≤ G ^ 2 * D * δ := by
      calc _ ≤ G ^ 2 * |β y - β s| := h5
        _ ≤ G ^ 2 * (D * |y - s|) := by gcongr; exact F.base_lip y hy s hs
        _ ≤ G ^ 2 * (D * δ) := by gcongr
        _ = _ := by ring
    calc _ ≤ D * |Δ| * (G ^ 2 * D * δ) := by gcongr; exact h6.2
      _ = _ := by ring
  have h11 : |(β y - β s - β' s * Δ) * Sy| ≤ ε₁ * |Δ| * G := by
    rw [abs_mul, abs_of_nonneg h3.1]
    exact mul_le_mul h1 h3.2 h3.1 (by positivity)
  rw [e1]
  calc _ ≤ β y ^ n * (ε₁ * |Δ| + ε₁ * |Δ| * G + D * (G ^ 2 * D) * δ * |Δ|)
        + δ * β s ^ n * (V * |Δ|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hby0]
          gcongr
          exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h2 h11) h9)
        · rw [abs_mul, abs_mul]; gcongr
    _ ≤ 2 * β s ^ n * (ε₁ * |Δ| + ε₁ * |Δ| * G + D * (G ^ 2 * D) * δ * |Δ|)
        + δ * β s ^ n * (V * |Δ|) := by gcongr
    _ = (2 * (ε₁ * (1 + G)) + δ * (2 * (D * (G ^ 2 * D)) + V)) * (β s ^ n * |Δ|) := by ring
    _ ≤ ε * (β s ^ n * |Δ|) := by
        gcongr
        have h12 : ε₁ * (1 + G) = ε / 4 := by rw [hε₁]; field_simp
        have h13 : δ * (2 * (D * (G ^ 2 * D)) + V) ≤ δ * W := by gcongr; rw [hW]; linarith
        linarith

end Family

end BugeaudCantorSelfNormal
