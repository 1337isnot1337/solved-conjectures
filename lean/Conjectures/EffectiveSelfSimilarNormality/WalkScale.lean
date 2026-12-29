import Conjectures.EffectiveSelfSimilarNormality.Walk
import Conjectures.EffectiveSelfSimilarNormality.Lazy
import Conjectures.EffectiveSelfSimilarNormality.Asymp

/-!
# The walk lemma

The two choices of the delay `K` and of the number `L` of letters.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M m : ℕ} {p l : Fin M → ℝ} {a : Fin m → ℝ}
  {c : Fin M → Fin m → ℕ}

lemma exists_weight_lower (hp : Weights p) : ∃ w, 0 < w ∧ ∀ k, w ≤ p k := by
  rcases (univ : Finset (Fin M)).eq_empty_or_nonempty with he | he
  · exact ⟨1, one_pos, fun k => absurd (mem_univ k) (by simp [he])⟩
  · obtain ⟨j, -, hj⟩ := exists_min_image univ p he
    exact ⟨p j, hp.pos j, fun k => hj k (mem_univ k)⟩

lemma Table.sub_eq (ht : Table l a c) (j : Fin m) : ∃ α β, l β - l α = a j := by
  obtain ⟨α, β, h⟩ := ht.pair j
  refine ⟨α, β, ?_⟩
  rw [ht.eq, ht.eq, ← sum_sub_distrib]
  simp [h, add_mul]

/-- **Walk lemma, first case.** No denominator up to `Q` gives a simultaneous approximation with
error `N ^ (-1/16)`. The delay is `⌈log_b Q / 3⌉` and `⌈√N⌉` letters are averaged. -/
theorem walk_lemma_one {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {D : ℝ}
    (hD : ∀ᵐ u ∂μ, |u| ≤ D) (hp : Weights p) (ht : Table l a c) {b : ℝ} (hb : 1 < b) (A : ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, 2 ≤ Q → (Q : ℝ) ≤ (N : ℝ) ^ (σ / 1000) →
      (∀ h : ℕ, 1 ≤ h → h ≤ Q → ∃ i, (N : ℝ) ^ (-(1 / 16) : ℝ) < nrm (h * a i)) →
      ∀ u B : ℝ, C₀⁻¹ ≤ B → B ≤ C₀ * (Q : ℝ) ^ (1 / 2 : ℝ) →
        ∫ ω, perio μ b A (B * b ^ ⌈Real.logb b ((Q : ℝ) ^ (1 / 3 : ℝ))⌉₊)
          (u + len l ω ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊) ∂codeLaw p ≤ C * (Q : ℝ) ^ (-(σ / 3)) := by
  have hpr := hp.isProbabilityMeasure_code
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_walk_mixing hσ0.le hσ1 hμ hD
  obtain ⟨w, hw0, hw⟩ := exists_weight_lower hp
  have hb0 : 0 < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hC₀0 : 0 < C₀ := by linarith
  set c₁ := Real.log b / (3 * b ^ (A : ℝ)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  -- the threshold for `Q`
  have hthr : ∀ᶠ Q : ℕ in atTop, c₁ * (C₀ * b) ≤ (Q : ℝ) ^ (1 / 6 : ℝ) ∧
      C₀ * (1 + c₁⁻¹) ≤ (Q : ℝ) ^ (1 / 3 : ℝ) :=
    (eventually_le_rpow (by norm_num) _).and (eventually_le_rpow (by norm_num) _)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 hthr
  set C₂ := A * (C₁ * (24 / c₁) * (Real.log b + 1) * C₀) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₂ + A * (Q₀ : ℝ) ^ (σ / 3), by positivity, ?_⟩
  filter_upwards [eventually_pow_mul_exp_le 1 (c := 4 * w) (s := 3 / 8) (by positivity)
    (by norm_num) one_pos, eventually_ge_atTop 1] with N hN hN1 Q hQ2 hQN hQa u B hB1 hB2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hQs : (0 : ℝ) < (Q : ℝ) ^ (-(σ / 3)) := Real.rpow_pos_of_pos hQ0 _
  rcases lt_or_ge Q Q₀ with hlt | hge
  · -- small `Q`
    calc _ ≤ (A : ℝ) := by
          refine (integral_mono_of_nonneg (ae_of_all _ fun ω => perio_nonneg _ _ _ _)
            (integrable_const (A : ℝ)) (ae_of_all _ fun ω => perio_le _ _ _ _)).trans (by simp)
      _ ≤ A * ((Q₀ : ℝ) ^ (σ / 3) * (Q : ℝ) ^ (-(σ / 3))) := by
          refine le_mul_of_one_le_right (Nat.cast_nonneg A) ?_
          rw [Real.rpow_neg hQ0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact Real.rpow_le_rpow hQ0.le (by exact_mod_cast hlt.le) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ C₂ * (Q : ℝ) ^ (-(σ / 3)) := mul_nonneg hC₂0 hQs.le
          linarith
  obtain ⟨hthr1, hthr2⟩ := hQ₀ Q hge
  set Q3 := (Q : ℝ) ^ (1 / 3 : ℝ) with hQ3
  have hQ31 : 1 ≤ Q3 := Real.one_le_rpow hQ1 (by norm_num)
  obtain ⟨hK1, hK2⟩ := pow_ceil_logb_bounds hb hQ31
  set T := B * b ^ ⌈Real.logb b Q3⌉₊ with hT
  have hB0 : 0 < B := lt_of_lt_of_le (inv_pos.2 hC₀0) hB1
  have hTlow : Q3 / C₀ ≤ T := by
    rw [div_eq_inv_mul, hT]; gcongr
  have hT1 : 1 + c₁⁻¹ ≤ T := by
    refine le_trans ?_ hTlow
    rw [le_div_iff₀ hC₀0, mul_comm]; exact hthr2
  have hci : 0 < c₁⁻¹ := inv_pos.2 hc₁0
  have hT0 : 0 < T := by linarith
  have hT1' : 1 ≤ T := by linarith
  have hcT : 1 ≤ c₁ * T := by
    have : c₁ * c₁⁻¹ ≤ c₁ * T := by gcongr; linarith
    rwa [mul_inv_cancel₀ hc₁0.ne'] at this
  have hTup : c₁ * T ≤ Q := by
    have e1 : (Q : ℝ) = (Q : ℝ) ^ (1 / 6 : ℝ) * ((Q : ℝ) ^ (1 / 2 : ℝ) * Q3) := by
      rw [hQ3, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; norm_num
    calc c₁ * T ≤ c₁ * ((C₀ * (Q : ℝ) ^ (1 / 2 : ℝ)) * (b * Q3)) := by rw [hT]; gcongr
      _ = c₁ * (C₀ * b) * ((Q : ℝ) ^ (1 / 2 : ℝ) * Q3) := by ring
      _ ≤ (Q : ℝ) ^ (1 / 6 : ℝ) * ((Q : ℝ) ^ (1 / 2 : ℝ) * Q3) := by gcongr
      _ = Q := e1.symm
  set H := ⌊c₁ * T⌋₊ with hH
  have hH1 : 1 ≤ H := Nat.one_le_floor_iff _ |>.2 hcT
  have hH1' : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hH2 : (H : ℝ) ≤ c₁ * T := Nat.floor_le (by positivity)
  have hH3 : c₁ * T / 2 ≤ H := by linarith [Nat.lt_floor_add_one (c₁ * T)]
  have hHQ : (H : ℝ) ≤ Q := hH2.trans hTup
  set L := ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊
  have h1 := hC₁ hp w hw0.le hw l b hb A T hT0 L H hH1 ((N : ℝ) ^ (-(1 / 16) : ℝ)) (by positivity)
    (by
      calc 3 * H * b ^ (A : ℝ) ≤ 3 * (c₁ * T) * b ^ (A : ℝ) := by gcongr
        _ = _ := by rw [hc₁]; field_simp)
    (fun h h1 h2 => by
      obtain ⟨i, hi⟩ := hQa h h1 (by exact_mod_cast (Nat.cast_le (α := ℝ).2 h2.le).trans hHQ)
      obtain ⟨α, β, hαβ⟩ := ht.sub_eq i
      exact ⟨α, β, by rw [hαβ]; exact hi.le⟩) u
  refine h1.trans ?_
  have hexp : H * Real.exp (-(4 * w * L * ((N : ℝ) ^ (-(1 / 16) : ℝ)) ^ 2)) ≤ 1 := by
    refine le_trans ?_ hN
    rw [Real.rpow_one]
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
    · refine hHQ.trans (hQN.trans ?_)
      calc _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
        _ = _ := Real.rpow_one _
    · rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, mul_assoc (4 * w)]
      suffices h : (N : ℝ) ^ (3 / 8 : ℝ) ≤ L * ((N : ℝ) ^ (-(1 / 16) : ℝ)) ^ 2 from
        mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) hw0.le)
      calc (N : ℝ) ^ (3 / 8 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (-(1 / 16) : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
            norm_num
        _ ≤ _ := by gcongr; exact Nat.le_ceil _
  have hpow : (T * Real.log b + 1) ^ (1 - σ) ≤ (Real.log b + 1) * T ^ (1 - σ) := by
    calc _ ≤ ((Real.log b + 1) * T) ^ (1 - σ) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
      _ = (Real.log b + 1) ^ (1 - σ) * T ^ (1 - σ) := Real.mul_rpow (by positivity) hT0.le
      _ ≤ (Real.log b + 1) ^ (1 : ℝ) * T ^ (1 - σ) := by
          gcongr
          · linarith
          · linarith
      _ = _ := by rw [Real.rpow_one]
  have hTσ : T ^ (-σ) ≤ C₀ * (Q : ℝ) ^ (-(σ / 3)) := by
    calc T ^ (-σ) ≤ (Q3 / C₀) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hTlow (by linarith)
      _ = C₀ ^ σ * (Q : ℝ) ^ (-(σ / 3)) := by
          rw [Real.div_rpow (by positivity) hC₀0.le, hQ3, ← Real.rpow_mul hQ0.le,
            Real.rpow_neg hC₀0.le, div_inv_eq_mul, mul_comm]
          congr 2; ring
      _ ≤ C₀ ^ (1 : ℝ) * (Q : ℝ) ^ (-(σ / 3)) := by gcongr
      _ = _ := by rw [Real.rpow_one]
  calc _ ≤ A * (C₁ * (4 / (c₁ * T / 2) * (1 + 2 * 1)) * ((Real.log b + 1) * T ^ (1 - σ))) := by
        gcongr
    _ = A * (C₁ * (24 / c₁) * (Real.log b + 1)) * T ^ (-σ) := by
        rw [show (1 : ℝ) - σ = 1 + -σ by ring, Real.rpow_add hT0, Real.rpow_one]
        field_simp; ring
    _ ≤ A * (C₁ * (24 / c₁) * (Real.log b + 1)) * (C₀ * (Q : ℝ) ^ (-(σ / 3))) := by gcongr
    _ = C₂ * (Q : ℝ) ^ (-(σ / 3)) := by rw [hC₂]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

/-- **Walk lemma, second case.** The numbers `a i` are within `d` of fractions with a common
denominator `q ≤ Q`, and this error is attained. The delay is `⌈log_b (1/d)⌉` and `⌈N ^ (1/16)⌉`
letters are averaged. -/
theorem walk_lemma_two {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {D₀ : ℝ}
    (hD₀ : ∀ᵐ u ∂μ, |u| ≤ D₀) (hp : Weights p) (ht : Table l a c) {b : ℝ} (hb : 1 < b) (A : ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, 2 ≤ Q → (Q : ℝ) ≤ (N : ℝ) ^ (σ / 1000) →
      ∀ (q : ℕ) (P : Fin m → ℤ) (d : ℝ), 1 ≤ q → q ≤ Q → 0 < d →
      d ≤ (N : ℝ) ^ (-(1 / 16) : ℝ) → (∀ i, |a i - P i / q| ≤ d) → (∃ i, |a i - P i / q| = d) →
      ∀ u B : ℝ, C₀⁻¹ ≤ B → B ≤ C₀ * (Q : ℝ) ^ (1 / 2 : ℝ) →
        ∫ ω, perio μ b A (B * b ^ ⌈Real.logb b (1 / d)⌉₊)
          (u + len l ω ⌈(N : ℝ) ^ (1 / 16 : ℝ)⌉₊) ∂codeLaw p ≤ C * (Q : ℝ) ^ (-(σ / 3)) := by
  have hpr := hp.isProbabilityMeasure_code
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_walk_error hσ0.le hσ1 hμ hD₀
  obtain ⟨w, hw0, hw⟩ := exists_weight_lower hp
  have hb0 : 0 < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hC₀0 : 0 < C₀ := by linarith
  set c₁ := max 1 (b ^ (A : ℝ) * C₀ / Real.log b) with hc₁
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_concentration hw0 (le_max_left 1 (b ^ (A : ℝ) * C₀ / Real.log b))
  set s := σ / 1000 with hs
  have hs0 : 0 < s := by positivity
  set C₃ := 1 + 2 * Real.log b * (C₀ * b) with hC₃
  have hC₃1 : 1 ≤ C₃ := by have : 0 < 2 * Real.log b * (C₀ * b) := by positivity
                           linarith
  refine ⟨A * 2 + A * (2 * (C₁ * C₂ * C₃)), by positivity, ?_⟩
  filter_upwards [eventually_pow_mul_exp_le s (c := 1 / 64) (s := 2 * s) (by norm_num)
    (by positivity) one_pos, eventually_rpow_le (s := -(1 / 32) + s) (ε := 1 / 8) (by linarith)
      (by norm_num), eventually_ge_atTop 1] with N hN hNϱ hN1 Q hQ2 hQN q P d hq1 hqQ hd0 hdN hda hdi
        u B hB1 hB2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hd1 : d ≤ 1 := hdN.trans (Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num))
  have hB0 : 0 < B := lt_of_lt_of_le (inv_pos.2 hC₀0) hB1
  obtain ⟨hK1, hK2⟩ := pow_ceil_logb_bounds hb ((one_le_div hd0).2 hd1)
  set T := B * b ^ ⌈Real.logb b (1 / d)⌉₊ with hT
  have hT0 : 0 < T := by positivity
  have hTlow : C₀⁻¹ / d ≤ T := by
    rw [hT, div_eq_mul_one_div]; gcongr
  have hTup : T * d ≤ C₀ * b * (Q : ℝ) ^ (1 / 2 : ℝ) := by
    calc T * d ≤ (C₀ * (Q : ℝ) ^ (1 / 2 : ℝ)) * (b * (1 / d)) * d := by rw [hT]; gcongr
      _ = _ := by field_simp
  set L := ⌈(N : ℝ) ^ (1 / 16 : ℝ)⌉₊ with hL
  have hLa : (N : ℝ) ^ (1 / 16 : ℝ) ≤ L := Nat.le_ceil _
  have hN16 : 1 ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hNr (by norm_num)
  have hLb : (L : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 16 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) ^ (1 / 16 : ℝ))]
  have hL1 : (1 : ℝ) ≤ L := hN16.trans hLa
  have hLpos : 0 < L := by exact_mod_cast (by linarith : (0 : ℝ) < L)
  have hsqN : √((N : ℝ) ^ (1 / 16 : ℝ)) = (N : ℝ) ^ (1 / 32 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; norm_num
  have hsL1 : (N : ℝ) ^ (1 / 32 : ℝ) ≤ √L := by rw [← hsqN]; exact Real.sqrt_le_sqrt hLa
  have hsL2 : √L ≤ 2 * (N : ℝ) ^ (1 / 32 : ℝ) := by
    calc √L ≤ √(4 * (N : ℝ) ^ (1 / 16 : ℝ)) := Real.sqrt_le_sqrt hLb
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num), hsqN, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hsL0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  set ϱ := d * √L * (N : ℝ) ^ s with hϱ
  have hϱ0 : 0 ≤ ϱ := by positivity
  have hϱ1 : 2 * ϱ < 1 := by
    have : ϱ ≤ 2 * (N : ℝ) ^ (-(1 / 32) + s) := by
      calc ϱ ≤ (N : ℝ) ^ (-(1 / 16) : ℝ) * (2 * (N : ℝ) ^ (1 / 32 : ℝ)) * (N : ℝ) ^ s := by
            rw [hϱ]; gcongr
        _ = 2 * ((N : ℝ) ^ (-(1 / 16) : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) * (N : ℝ) ^ s) := by ring
        _ = _ := by
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
    linarith
  -- the errors of the letters
  let D : Fin M → ℝ := fun k => ∑ j, (c k j : ℝ) * (a j - P j / q)
  let P' : Fin M → ℤ := fun k => ∑ j, (c k j : ℤ) * P j
  have hl : ∀ k, l k = D k + P' k / q := by
    intro k
    simp only [D, P']
    rw [ht.eq]; push_cast
    rw [sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hDb : ∀ k, |D k| ≤ 2 * d := by
    intro k
    calc |D k| ≤ ∑ j, (c k j : ℝ) * d := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hda j) (Nat.cast_nonneg _))
      _ = ((∑ j, c k j : ℕ) : ℝ) * d := by rw [← sum_mul]; push_cast; rfl
      _ ≤ _ := by gcongr; exact_mod_cast ht.sum_le k
  obtain ⟨i, hi⟩ := hdi
  obtain ⟨α, β, hαβ⟩ := ht.pair i
  have hDD : |D β - D α| = d := by
    rw [← hi]; congr 1
    simp only [D]
    rw [← sum_sub_distrib]
    simp [hαβ, add_mul]
  have hκ : ∀ x, (codeLaw p).real {ω | x ≤ len D ω L ∧
      len D ω L ≤ x + b ^ (A : ℝ) / (T * Real.log b)} ≤ C₂ / √L := by
    intro x
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
      (hC₂ hp hw D α β d hd0 hDD L hLpos x)
    refine ⟨hω.1, hω.2.trans ?_⟩
    gcongr
    calc b ^ (A : ℝ) / (T * Real.log b) ≤ b ^ (A : ℝ) / (C₀⁻¹ / d * Real.log b) := by gcongr
      _ = b ^ (A : ℝ) * C₀ / Real.log b * d := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hε : (codeLaw p).real {ω | ϱ < |len D ω L - L * ∑ k, p k * D k|}
      ≤ 2 * Real.exp (-(1 / 64) * (N : ℝ) ^ (2 * s)) := by
    refine (measureReal_len_sub_le hp D (d := 2 * d) (by positivity) hDb L hϱ0).trans ?_
    gcongr 2 * ?_
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity), hϱ,
      mul_pow (d * √L), mul_pow d, mul_pow 2, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast ((N : ℝ) ^ s), ← Real.rpow_mul hN0.le]
    rw [show s * ((2 : ℕ) : ℝ) = 2 * s by push_cast; ring]
    have : 0 < d ^ 2 * (N : ℝ) ^ (2 * s) := by positivity
    nlinarith
  set R := 1 + T * (2 * ϱ * Real.log b) with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ T * (2 * ϱ * Real.log b) := by positivity
                         linarith
  have h1 := hC₁ hp l D P' q hq1 hl b hb A T hT0 L (L * ∑ k, p k * D k) ϱ _ (C₂ / √L) R hϱ0 hϱ1
    hε hκ hR1 (by linarith) u
  refine h1.trans ?_
  -- the size of `R`
  have hNs1 : 1 ≤ (N : ℝ) ^ s := Real.one_le_rpow hNr hs0.le
  have hQh : (Q : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ s :=
    (Real.rpow_le_self_of_one_le hQ1 (by norm_num)).trans hQN
  have hQh1 : 1 ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hsL11 : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  have hRb : R ≤ C₃ * ((N : ℝ) ^ (2 * s) * √L) := by
    have e1 : T * (2 * ϱ * Real.log b) ≤ 2 * Real.log b * (C₀ * b) * ((N : ℝ) ^ (2 * s) * √L) := by
      calc _ = 2 * Real.log b * (T * d) * (√L * (N : ℝ) ^ s) := by rw [hϱ]; ring
        _ ≤ 2 * Real.log b * (C₀ * b * (N : ℝ) ^ s) * (√L * (N : ℝ) ^ s) := by
            have : T * d ≤ C₀ * b * (N : ℝ) ^ s := hTup.trans (by gcongr)
            gcongr
        _ = _ := by rw [two_mul s, Real.rpow_add hN0]; ring
    have e2 : 1 ≤ (N : ℝ) ^ (2 * s) * √L :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hNr (by positivity)) hsL11
    rw [hR, hC₃, add_mul, one_mul]
    exact add_le_add e2 e1
  have hRp : R ^ (1 - σ) ≤ C₃ * ((N : ℝ) ^ (2 * s) * √L ^ (1 - σ)) := by
    have h0 : (0 : ℝ) ≤ 1 - σ := by linarith
    calc R ^ (1 - σ) ≤ (C₃ * ((N : ℝ) ^ (2 * s) * √L)) ^ (1 - σ) :=
          Real.rpow_le_rpow (by linarith) hRb h0
      _ = C₃ ^ (1 - σ) * (((N : ℝ) ^ (2 * s)) ^ (1 - σ) * √L ^ (1 - σ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ _ := by
          gcongr
          · exact Real.rpow_le_self_of_one_le hC₃1 (by linarith)
          · exact Real.rpow_le_self_of_one_le (Real.one_le_rpow hNr (by positivity)) (by linarith)
  have hQlow : (N : ℝ) ^ (-s) ≤ (Q : ℝ) ^ (-(σ / 3)) := by
    calc (N : ℝ) ^ (-s) = ((N : ℝ) ^ s) ^ (-1 : ℝ) := by rw [← Real.rpow_mul hN0.le]; congr 1; ring
      _ ≤ (Q : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos hQ0 hQN (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hfirst : Real.exp (-(1 / 64) * (N : ℝ) ^ (2 * s)) ≤ (Q : ℝ) ^ (-(σ / 3)) := by
    refine le_trans ?_ hQlow
    rw [Real.rpow_neg hN0.le, ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hN
  have hsecond : (N : ℝ) ^ s * ((N : ℝ) ^ (2 * s) * √L ^ (-σ)) ≤ (Q : ℝ) ^ (-(σ / 3)) := by
    refine le_trans ?_ hQlow
    calc _ ≤ (N : ℝ) ^ s * ((N : ℝ) ^ (2 * s) * ((N : ℝ) ^ (1 / 32 : ℝ)) ^ (-σ)) := by
          gcongr ?_ * (?_ * ?_)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hsL1 (by linarith)
      _ = (N : ℝ) ^ (s + (2 * s + 1 / 32 * -σ)) := by
          rw [← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNr (by rw [hs]; linarith)
  have hsplit : √(L : ℝ) ^ (1 - σ) = √L * √L ^ (-σ) := by
    rw [show (1 : ℝ) - σ = 1 + -σ by ring, Real.rpow_add hsL0, Real.rpow_one]
  calc _ ≤ A * (2 * (Q : ℝ) ^ (-(σ / 3))) + A * ((N : ℝ) ^ s *
        (2 * (C₁ * (C₂ / √L) * (C₃ * ((N : ℝ) ^ (2 * s) * √L ^ (1 - σ)))))) := by
        have hqN : (q : ℝ) ≤ (N : ℝ) ^ s := le_trans (by exact_mod_cast hqQ) hQN
        gcongr
    _ = A * (2 * (Q : ℝ) ^ (-(σ / 3))) + A * (2 * (C₁ * C₂ * C₃)) *
        ((N : ℝ) ^ s * ((N : ℝ) ^ (2 * s) * √L ^ (-σ))) := by
        have e : C₂ / √L * √L = C₂ := div_mul_cancel₀ _ hsL0.ne'
        rw [hsplit]
        linear_combination (A * (N : ℝ) ^ s * 2 * C₁ * C₃ * (N : ℝ) ^ (2 * s) * √L ^ (-σ)) * e
    _ ≤ A * (2 * (Q : ℝ) ^ (-(σ / 3))) + A * (2 * (C₁ * C₂ * C₃)) * (Q : ℝ) ^ (-(σ / 3)) := by
        gcongr
    _ = _ := by ring

end EffectiveSelfSimilarNormality
