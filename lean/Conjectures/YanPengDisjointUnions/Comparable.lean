import Conjectures.YanPengDisjointUnions.Estimates
import Conjectures.YanPengDisjointUnions.Exchange

/-!
# Bounded gain and comparable orders
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

set_option maxHeartbeats 1000000 in
/-- One side: a sufficient score gives a dense part. -/
theorem side_bounded {r : ℕ} (hr : 3 ≤ r) {α₀ γ₀ K c₀ : ℝ} (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hK : 0 ≤ K) (hc₀ : 1 ≤ c₀) : ∃ N₀ : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ)
      (w : V → ℝ) (E : Finset (Finset V)) (X : Finset V) (α u : ℝ), N₀ ≤ N →
      Cfg r N P w E → Est c₀ r N P w E → MM univ w ≤ K → α₀ ≤ α → α ≤ 1 → |u - α * N| ≤ 1 →
      u + γ₀ * MM univ w - c₀ * MM univ w / N ≤
        ss X w + MM X w - (1 / α) ^ (r - 2) * QQ r N w E X →
      Dense r E X u := by
  obtain ⟨c, hc, hd⟩ := dense_of_gain hr
  have hC := CC_ge hr
  -- constants
  set c'' : ℝ := c * (2 / α₀ + 4 / α₀ ^ 2) with hc''
  have hc''0 : 0 ≤ c'' := by positivity
  set B : ℝ := 1 + 2 / α₀ with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [show 0 < 2 / α₀ by positivity]
  set T : ℝ := 2 * (c₀ + 1 + B ^ (r - 2) * 2) + 1 with hT
  have hTB : 0 ≤ B ^ (r - 2) := by positivity
  have hT0 : c₀ ≤ T := by rw [hT]; linarith
  have hT1 : 0 ≤ T := by linarith
  set c3 : ℝ := c * (c₀ * (2 / α₀)) with hc3
  have hc30 : 0 ≤ c3 := by positivity
  set e : ℝ := (T * K + 1) * (2 / α₀ ^ 2) with he
  have he0 : 0 ≤ e := by positivity
  set c5 : ℝ := c₀ + T * c'' + c3 + e * r * B ^ (r - 2) * 2 with hc5
  have hc50 : 0 ≤ c5 := by positivity
  refine ⟨1 + c₀ / γ₀ + (2 / α₀) * (2 + c₀ * K) + 2 * c'' + c3 + c5 / γ₀, ?_⟩
  intro V _ _ N P w E X α u hN h hE hMK hα hα1 hu hscore
  have p1 : 0 ≤ c₀ / γ₀ := by positivity
  have p2 : 0 ≤ (2 / α₀) * (2 + c₀ * K) := by positivity
  have p3 : 0 ≤ c5 / γ₀ := by positivity
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  set M := MM univ w with hM
  have hM0 := hE.M0
  have hα0 : 0 < α := by linarith
  have hQX0 := QQ_nonneg hr hN0 h.w0 E X
  have hQX : QQ r N w E X ≤ 2 * M := (QQ_mono hr hN0 h.w0 E (subset_univ X)).trans hE.q
  have hUX : UU X w ≤ c₀ * M := (UU_mono (subset_univ X) w).trans hE.U
  have hMX := (abs_le.1 ((abs_MM_le X w).trans hUX))
  have hN2 : (2 / α₀) * (2 + c₀ * K) ≤ N := by linarith
  have hαN : 2 * (2 + c₀ * K) ≤ α₀ * N := by
    have := mul_le_mul_of_nonneg_left hN2 hα₀.le
    have e1 : α₀ * ((2 / α₀) * (2 + c₀ * K)) = 2 * (2 + c₀ * K) := by field_simp
    linarith
  have hαN2 : α₀ * N ≤ α * N := by gcongr
  have hαN3 : α * N ≤ N := mul_le_of_le_one_left hN0.le hα1
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hcK : 0 ≤ c₀ * K := by positivity
  have hcMK : c₀ * M ≤ c₀ * K := by gcongr
  have hu3 : α₀ * N / 2 ≤ u := by linarith
  have hu4 : 1 ≤ u := by linarith
  set s := ss X w with hs
  have hsN : s ≤ N := by
    rw [hs, ← h.sum]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => h.w0 i
  have hgg : c₀ * M / N ≤ γ₀ * M := by
    rw [div_le_iff₀ hN0]
    have h1 : c₀ / γ₀ ≤ N := by linarith
    rw [div_le_iff₀ hγ₀] at h1
    have := mul_le_mul_of_nonneg_right h1 hM0.le
    linarith
  have hρ0 : 0 ≤ (1 / α) ^ (r - 2) * QQ r N w E X := by positivity
  have ht : -(c₀ * M) ≤ s - u := by linarith
  have hs3 : α₀ * N / 2 ≤ s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hu0 : 0 < u := by linarith
  have hαN0 : 0 < α₀ * N := by positivity
  have hiu : 1 / u ≤ (2 / α₀) / N := by
    rw [div_div, div_le_div_iff₀ hu0 hαN0]; linarith
  have his : 1 / s ≤ (2 / α₀) / N := by
    rw [div_div, div_le_div_iff₀ hs0 hαN0]; linarith
  have herr : c * (1 / u + s / u ^ 2) ≤ c'' / N := by
    have h1 : s / u ^ 2 ≤ N * ((2 / α₀) / N) ^ 2 := by
      have : s / u ^ 2 = s * (1 / u) ^ 2 := by field_simp
      rw [this]; gcongr
    calc c * (1 / u + s / u ^ 2) ≤ c * ((2 / α₀) / N + N * ((2 / α₀) / N) ^ 2) := by gcongr
      _ = c'' / N := by rw [hc'']; field_simp; ring
  have hEU : c * (UU X w / s) ≤ c3 * M / N := by
    calc c * (UU X w / s) = c * (UU X w * (1 / s)) := by ring
      _ ≤ c * ((c₀ * M) * ((2 / α₀) / N)) := by gcongr
      _ = _ := by rw [hc3]; ring
  have hNs : N / s ≤ B := by
    have : N / s = N * (1 / s) := by ring
    rw [this]
    calc N * (1 / s) ≤ N * ((2 / α₀) / N) := by gcongr
      _ = 2 / α₀ := by field_simp
      _ ≤ B := by rw [hB]; linarith
  apply hd N w E X u hN0 h.w0 h.wW hs1 hu4
  rw [← hs]
  have hsq : s - u ≤ s / u * (s - u) := by
    have : s / u * (s - u) = (s - u) + (s - u) ^ 2 / u := by field_simp; ring
    rw [this]; have : 0 ≤ (s - u) ^ 2 / u := by positivity
    linarith
  have habs := abs_nonneg (s - u)
  have herr2 : c * |s - u| * (1 / u + s / u ^ 2) ≤ |s - u| * (c'' / N) := by
    calc _ = |s - u| * (c * (1 / u + s / u ^ 2)) := by ring
      _ ≤ _ := by gcongr
  rcases le_or_gt (T * M) (s - u) with hcase | hcase
  · have ht0 : 0 ≤ s - u := le_trans (by positivity) hcase
    rw [abs_of_nonneg ht0] at herr2 ⊢
    have h1 : (s - u) * (c'' / N) ≤ (s - u) * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ ht0
      rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
    have h2 : c3 * M / N ≤ M := by
      rw [div_le_iff₀ hN0, mul_comm M N]
      exact mul_le_mul_of_nonneg_right (by linarith) hM0.le
    have h3 : (N / s) ^ (r - 2) * QQ r N w E X ≤ B ^ (r - 2) * (2 * M) := by gcongr
    have h4 : T * M = 2 * (c₀ * M + M + B ^ (r - 2) * (2 * M)) + M := by rw [hT]; ring
    linarith [hMX.1]
  · have ht2 : |s - u| ≤ T * M := by
      rw [abs_le]; constructor
      · have : c₀ * M ≤ T * M := by gcongr
        linarith
      · exact hcase.le
    have h1 : |s - u| * (c'' / N) ≤ T * c'' * M / N := by
      calc |s - u| * (c'' / N) ≤ T * M * (c'' / N) := by gcongr
        _ = _ := by ring
    have hTK : |s - u| ≤ T * K := ht2.trans (by gcongr)
    have h2 : |N / s - 1 / α| ≤ e / N := by
      have e1 : N / s - 1 / α = (α * N - s) * ((1 / s) * (1 / α)) := by field_simp
      have e2 : |α * N - s| ≤ T * K + 1 := by
        have : α * N - s = -((s - u) + (u - α * N)) := by ring
        rw [this, abs_neg]; exact (abs_add_le _ _).trans (by linarith)
      rw [e1, abs_mul, abs_of_pos (by positivity : 0 < 1 / s * (1 / α))]
      calc _ ≤ (T * K + 1) * (((2 / α₀) / N) * (1 / α₀)) := by gcongr
        _ = e / N := by rw [he]; field_simp
    have h3 : (N / s) ^ (r - 2) - (1 / α) ^ (r - 2) ≤ e / N * r * B ^ (r - 2) := by
      have hmax : max |N / s| |1 / α| ≤ B := by
        refine max_le ?_ ?_
        · rw [abs_of_pos (by positivity)]; exact hNs
        · rw [abs_of_pos (by positivity)]
          have : 1 / α ≤ 1 / α₀ := by gcongr
          have e3 : 2 / α₀ = 2 * (1 / α₀) := by ring
          have : 0 < 1 / α₀ := by positivity
          rw [hB]; linarith
      refine (le_abs_self _).trans ((abs_pow_sub_pow_le _ _ _).trans ?_)
      have hr2 : ((r - 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 2
      calc _ ≤ e / N * r * B ^ (r - 2 - 1) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
    have h4 : (N / s) ^ (r - 2) * QQ r N w E X ≤
        (1 / α) ^ (r - 2) * QQ r N w E X + e * r * B ^ (r - 2) * 2 * M / N := by
      have h5 : 0 ≤ e / N * r * B ^ (r - 2) := by positivity
      calc _ = (1 / α) ^ (r - 2) * QQ r N w E X +
            ((N / s) ^ (r - 2) - (1 / α) ^ (r - 2)) * QQ r N w E X := by ring
        _ ≤ (1 / α) ^ (r - 2) * QQ r N w E X + (e / N * r * B ^ (r - 2)) * (2 * M) := by
            gcongr
        _ = _ := by ring
    have h6 : c5 * M / N < γ₀ * M := by
      rw [div_lt_iff₀ hN0]
      have h7 : c5 / γ₀ < N := by linarith
      rw [div_lt_iff₀ hγ₀] at h7
      have := mul_lt_mul_of_pos_right h7 hM0
      linarith
    have h8 : c5 * M / N = c₀ * M / N + T * c'' * M / N + c3 * M / N +
        e * r * B ^ (r - 2) * 2 * M / N := by rw [hc5]; ring
    linarith

theorem pol_const {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {N P : ℝ} {w : V → ℝ}
    {E : Finset (Finset V)} (h : Cfg r N P w E) (c : Finset V → ℝ) (α : ℝ) :
    pol E id c (fun _ => α) = α ^ r * ∑ e ∈ E, c e := by
  unfold pol; rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [prod_const, id, h.card e he, mul_comm]

theorem QQ_univ {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (N : ℝ) (w : V → ℝ)
    (E : Finset (Finset V)) : QQ r N w E univ = ∑ e ∈ E, ell r N w e := by
  unfold QQ; rw [pol_ind, filter_true_of_mem (fun e _ => subset_univ _)]

theorem pol_smul {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (c : Finset V → ℝ) (a : ℝ) (z : V → ℝ) :
    pol E id (fun e => a * c e) z = a * pol E id c z := by
  unfold pol; rw [mul_sum]; exact sum_congr rfl fun e _ => by ring

/-- Splitting when the smaller order is a positive proportion and the gain is bounded. -/
theorem split_comparable {r : ℕ} (hr : 3 ≤ r) {p₀ K c₀ : ℝ} (hp₀ : 0 < p₀)
    (hK : 0 ≤ K) (hc₀ : 1 ≤ c₀) : ∃ N₀ : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ)
      (w : V → ℝ) (E : Finset (Finset V)) (p : ℝ), N₀ ≤ N →
      Cfg r N P w E → Est c₀ r N P w E → MM univ w ≤ K → p₀ ≤ p → p ≤ 2 / 3 →
      ∃ A B : Finset V, Disjoint A B ∧ Dense r E A (p * N - 1) ∧ Dense r E B ((1 - p) * N) := by
  obtain ⟨N1, h1⟩ := side_bounded hr (α₀ := min p₀ (1 / 3)) (γ₀ := p₀ / 3)
    (lt_min hp₀ (by norm_num)) (by positivity) hK hc₀
  refine ⟨max N1 1, ?_⟩
  intro V _ _ N P w E p hN h hE hMK hp hp3
  have hN1 : N1 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hell : ∀ e ∈ E, 0 ≤ ell r N w e := fun e _ => ell_nonneg hr hN0 h.w0 e
  have hrr : ∀ α : ℝ, 0 < α → (1 / α) ^ (r - 2) * α ^ r = α ^ 2 := by
    intro α hα
    have : α ^ r = α ^ (r - 2) * α ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [this, one_div, inv_pow]; field_simp
  obtain ⟨A, B, hAB, hA, hB⟩ := det_round (E := E) (S := id) (g := fun i => w i + mm w i)
    (c := fun e => (1 / p) ^ (r - 2) * ell r N w e)
    (c' := fun e => (1 / (1 - p)) ^ (r - 2) * ell r N w e)
    (fun e he => mul_nonneg (by positivity) (hell e he))
    (fun e he => mul_nonneg (by positivity) (hell e he))
    (fun i => by unfold mm; nlinarith [sq_nonneg (w i - 1)])
    (x := fun _ => p) (y := fun _ => 1 - p) (fun i => ⟨hp0.le, hq0.le, by linarith⟩)
  have hstart : ∀ α : ℝ, 0 < α → score E id (fun i => w i + mm w i)
      (fun e => (1 / α) ^ (r - 2) * ell r N w e) (fun _ => α) =
      α * (N + MM univ w) - α ^ 2 * QQ r N w E univ := by
    intro α hα
    unfold score
    rw [pol_const h, ← mul_sum, ← QQ_univ, ← sum_mul, sum_add_distrib]
    have e1 : ∑ i, w i = N := h.sum
    have e2 : ∑ i, mm w i = MM univ w := rfl
    rw [e1, e2, ← hrr α hα]; ring
  have hend : ∀ (α : ℝ) (X : Finset V), score E id (fun i => w i + mm w i)
      (fun e => (1 / α) ^ (r - 2) * ell r N w e) (ind X) =
      ss X w + MM X w - (1 / α) ^ (r - 2) * QQ r N w E X := by
    intro α X
    unfold score
    rw [pol_smul, sum_ind, sum_add_distrib]; rfl
  have hQ : QQ r N w E univ ≤ MM univ w + c₀ * MM univ w / N := by
    have := hE.g; have := hE.g0; have := (abs_le.1 hE.ex).2; linarith
  have hM0 := hE.M0
  have hcM : 0 ≤ c₀ * MM univ w / N := by positivity
  have hgain : ∀ α : ℝ, 0 < α → α ≤ 1 → p₀ / 3 ≤ α * (1 - α) →
      α * N + p₀ / 3 * MM univ w - c₀ * MM univ w / N ≤
        α * (N + MM univ w) - α ^ 2 * QQ r N w E univ := by
    intro α h0 h1 h2
    have e1 : α ^ 2 * QQ r N w E univ ≤ α ^ 2 * (MM univ w + c₀ * MM univ w / N) := by gcongr
    have e2 : α ^ 2 * (c₀ * MM univ w / N) ≤ 1 * (c₀ * MM univ w / N) := by
      gcongr; exact pow_le_one₀ h0.le h1
    have e3 := mul_le_mul_of_nonneg_right h2 hM0.le
    nlinarith
  have hpq : p₀ / 3 ≤ p * (1 - p) := by nlinarith
  rw [hstart p hp0, hend] at hA
  rw [hstart (1 - p) hq0, hend] at hB
  refine ⟨A, B, hAB, ?_, ?_⟩
  · refine h1 N P w E A p _ hN1 h hE hMK ((min_le_left _ _).trans hp) (by linarith)
      (by simp) ?_
    have := hgain p hp0 (by linarith) hpq
    linarith
  · refine h1 N P w E B (1 - p) _ hN1 h hE hMK ((min_le_right _ _).trans (by linarith))
      (by linarith) (by simp) ?_
    have := hgain (1 - p) hq0 (by linarith) (by linarith)
    linarith

end YanPengDisjointUnions
