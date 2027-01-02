import Conjectures.AckelsbergRichterStability.Circle
import Conjectures.AckelsbergRichterStability.Lengths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.ModEq

/-!
# Residue classes in intervals

The multiples of a point of the circle by the members of a residue class in an interval are
equidistributed if the interval is long compared with the reciprocal distances of the multiples of
this point to zero (`equi_interval`), or if the interval is a full period (`equi_period`).
-/

namespace AckelsbergRichterStability

open Finset Filter Topology

local notation "𝕋" => UnitAddCircle

/-- The members of `[a, b)` in the residue class of `x` modulo `h`. -/
def cls (a b h x : ℕ) : Finset ℕ := (Ico a b).filter fun t => t % h = x

theorem mem_cls {a b h x t : ℕ} : t ∈ cls a b h x ↔ (a ≤ t ∧ t < b) ∧ t % h = x := by
  simp [cls]

theorem cls_eq {a b h x : ℕ} (hx : x < h) (hab : a ≤ b) : ∃ t₀ m : ℕ,
    cls a b h x = (range m).image (fun j => t₀ + h * j) ∧
      (b - a : ℝ) / h - 1 ≤ m ∧ (m : ℝ) ≤ (b - a) / h + 1 := by
  have hh : 0 < h := by omega
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  set s := (x + h - a % h) % h
  have hs : s < h := Nat.mod_lt _ hh
  have ha := Nat.mod_lt a hh
  have hmod : (a + s) % h = x := by
    have h0 := Nat.div_add_mod a h
    rcases le_or_gt (a % h) x with h1 | h1
    · have h2 : s = x - a % h := by
        simp only [s]
        rw [show x + h - a % h = (x - a % h) + h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h2, show a + (x - a % h) = x + h * (a / h) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx]
    · have h2 : s = x + h - a % h := Nat.mod_eq_of_lt (by omega)
      rw [h2, show a + (x + h - a % h) = x + h + h * (a / h) by omega, Nat.add_mul_mod_self_left,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  set m := (b - (a + s) + (h - 1)) / h
  have hm1 := Nat.div_mul_le_self (b - (a + s) + (h - 1)) h
  have hm2 := Nat.lt_div_mul_add hh (a := b - (a + s) + (h - 1))
  change m * h ≤ _ at hm1
  change _ < m * h + h at hm2
  refine ⟨a + s, m, ?_, ?_, ?_⟩
  · ext t
    rw [mem_cls, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : a + s ≤ t := by
        by_contra hlt
        have h5 : t ≡ a + s [MOD h] := by rw [Nat.ModEq, h3, hmod]
        have h6 := (Nat.modEq_iff_dvd' (by omega)).1 h5
        have := Nat.le_of_dvd (by omega) h6
        omega
      have h5 : a + s ≡ t [MOD h] := by rw [Nat.ModEq, h3, hmod]
      obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' h4).1 h5
      refine ⟨j, mem_range.2 ?_, by omega⟩
      by_contra hjm
      have := Nat.mul_le_mul_right h (not_lt.1 hjm)
      rw [mul_comm j h] at this
      omega
    · rintro ⟨j, hj, rfl⟩
      have hj := mem_range.1 hj
      refine ⟨⟨by omega, ?_⟩, by rw [Nat.add_mul_mod_self_left, hmod]⟩
      have : (j + 1) * h ≤ m * h := Nat.mul_le_mul_right h hj
      rw [add_mul, one_mul, mul_comm j h] at this
      omega
  · rw [sub_le_iff_le_add, div_le_iff₀ hh']
    have : b ≤ a + (m * h + h) := by omega
    have : (b : ℝ) ≤ a + (m * h + h) := by exact_mod_cast this
    linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ hh']
    have : m * h + a ≤ b + h := by omega
    have : (m : ℝ) * h + a ≤ b + h := by exact_mod_cast this
    linarith

theorem card_cls {a b h x : ℕ} (hx : x < h) (hab : a ≤ b) :
    (b - a : ℝ) / h - 1 ≤ #(cls a b h x) ∧ (#(cls a b h x) : ℝ) ≤ (b - a) / h + 1 := by
  obtain ⟨t₀, m, h1, h2⟩ := cls_eq hx hab
  rw [h1, card_image_of_injective _ fun i j hij => by
    have h3 : h * i = h * j := by simpa using hij
    exact Nat.eq_of_mul_eq_mul_left (by omega) h3, card_range]
  exact h2

theorem fourier_nsmul (k : ℤ) (t : ℕ) (θ : 𝕋) :
    (fourier k (t • θ) : ℂ) = (fourier k θ : ℂ) ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [succ_nsmul, fourier_add_point', ih, pow_succ]
where
  fourier_add_point' {x y : 𝕋} : (fourier k (x + y) : ℂ) = fourier k x * fourier k y := by
    simp [fourier_apply, AddCircle.toCircle_add]

theorem norm_fourier (k : ℤ) (θ : 𝕋) : ‖(fourier k θ : ℂ)‖ = 1 := Circle.norm_coe _

theorem four_mul_norm_le (x : 𝕋) : 4 * ‖x‖ ≤ ‖(fourier 1 x : ℂ) - 1‖ := by
  obtain ⟨s, rfl, h1, h2⟩ := exists_lift x
  rw [← h1, fourier_coe_apply]
  have e : Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * s / (1 : ℝ))
      = Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * s / 2 = Real.pi * s by ring]
  have h3 : |Real.sin (Real.pi * s)| = Real.sin (Real.pi * |s|) := by
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [abs_of_nonneg h] at h2; nlinarith [Real.pi_pos]
    · rw [abs_of_neg h, mul_neg, Real.sin_neg, abs_of_nonpos]
      refine Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos]) ?_
      rw [abs_of_neg h] at h2; nlinarith [Real.pi_pos]
  rw [h3]
  have h4 := Real.mul_le_sin (x := Real.pi * |s|) (by positivity) (by nlinarith [Real.pi_pos])
  have h5 : 2 / Real.pi * (Real.pi * |s|) = 2 * |s| := by field_simp
  linarith

theorem fourier_pow_ge (k : ℤ) (h : ℕ) (θ : 𝕋) :
    4 * ‖(k.natAbs * h) • θ‖ ≤ ‖(fourier k θ : ℂ) ^ h - 1‖ := by
  rw [← fourier_nsmul]
  have h1 : (fourier k (h • θ) : ℂ) = fourier 1 (k • (h • θ)) := by simp [fourier_apply]
  rw [h1]
  refine le_trans (le_of_eq ?_) (four_mul_norm_le _)
  congr 1
  rcases Int.natAbs_eq k with h2 | h2
  · rw [h2]; simp [mul_smul]
  · rw [h2]; simp [mul_smul]

theorem sum_cls_eq {a b h x : ℕ} (hx : x < h) (hab : a ≤ b) (z : ℂ) : ∃ t₀ m : ℕ,
    ∑ t ∈ cls a b h x, z ^ t = z ^ t₀ * ∑ j ∈ range m, (z ^ h) ^ j := by
  obtain ⟨t₀, m, h1, -⟩ := cls_eq hx hab
  refine ⟨t₀, m, ?_⟩
  rw [h1, sum_image fun i _ j _ hij => ?_, mul_sum]
  · exact sum_congr rfl fun j _ => by rw [pow_add, pow_mul]
  · have h3 : h * i = h * j := by simpa using hij
    exact Nat.eq_of_mul_eq_mul_left (by omega) h3

variable {ι : Type*}

/-- Equidistribution in a residue class of a long interval. -/
theorem equi_interval {L : Filter ι} {a b : ι → ℕ} {h x : ℕ} (hx : x < h) {θ : ι → 𝕋}
    (hab : ∀ᶠ w in L, a w ≤ b w)
    (hlarge : ∀ k : ℕ, 0 < k → Tendsto (fun w => ((b w : ℝ) - a w) * ‖(k * h) • θ w‖) L atTop) :
    EquiAlong L (fun w => cls (a w) (b w) h x) θ := by
  have hh : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hcard : ∀ᶠ w in L, 1 ≤ (b w - a w : ℝ) / h - 1 ∧
      ((b w : ℝ) - a w) / (2 * h) ≤ #(cls (a w) (b w) h x) := by
    filter_upwards [hab, (hlarge 1 one_pos).eventually_ge_atTop (2 * h)] with w h1 h2
    have h3 : (a w : ℝ) ≤ b w := by exact_mod_cast h1
    have h4 : (2 : ℝ) * h ≤ b w - a w := by
      refine h2.trans ?_
      have := norm_le_half ((1 * h) • θ w)
      nlinarith [norm_nonneg ((1 * h) • θ w)]
    have h5 : (2 : ℝ) ≤ (b w - a w) / h := by rwa [le_div_iff₀ hh]
    have h6 : ((b w : ℝ) - a w) / (2 * h) = (b w - a w) / h / 2 := by field_simp
    exact ⟨by linarith, by rw [h6]; linarith [(card_cls hx h1).1]⟩
  refine ⟨?_, fun k hk => ?_⟩
  · filter_upwards [hab, hcard] with w h1 h2
    rw [← card_pos]
    have := (card_cls hx h1).1
    have : (0 : ℝ) < #(cls (a w) (b w) h x) := by linarith [h2.1]
    exact_mod_cast this
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hk' : 0 < k.natAbs := Int.natAbs_pos.2 hk
    have hlim := (hlarge _ hk').const_mul_atTop (show (0 : ℝ) < 1 / h by positivity)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim.inv_tendsto_atTop
    filter_upwards [hab, hcard, (hlarge _ hk').eventually_gt_atTop 0] with w h1 h2 h3
    have hpos : 0 < ((b w : ℝ) - a w) := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (norm_nonneg ((k.natAbs * h) • θ w))
      linarith
    have hn : 0 < ‖(k.natAbs * h) • θ w‖ := pos_of_mul_pos_right h3 hpos.le
    have h4 := fourier_pow_ge k h (θ w)
    have hne : (fourier k (θ w) : ℂ) ^ h ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at h4; linarith
    obtain ⟨t₀, m, h5⟩ := sum_cls_eq hx h1 (fourier k (θ w))
    have h6 : ‖∑ t ∈ cls (a w) (b w) h x, (fourier k (t • θ w) : ℂ)‖
        ≤ 2 / (4 * ‖(k.natAbs * h) • θ w‖) := by
      simp_rw [fourier_nsmul]
      rw [h5, norm_mul, norm_pow, norm_fourier, one_pow, one_mul]
      refine (norm_geom_sum_le (by rw [norm_pow, norm_fourier, one_pow]) hne m).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
    have hc : 0 < (#(cls (a w) (b w) h x) : ℝ) := lt_of_lt_of_le (by positivity) h2.2
    rw [avgPt, norm_mul, norm_inv, Complex.norm_natCast]
    calc (#(cls (a w) (b w) h x) : ℝ)⁻¹ * ‖∑ t ∈ cls (a w) (b w) h x, (fourier k (t • θ w) : ℂ)‖
        ≤ (((b w : ℝ) - a w) / (2 * h))⁻¹ * (2 / (4 * ‖(k.natAbs * h) • θ w‖)) := by
          refine mul_le_mul (inv_anti₀ (by positivity) h2.2) h6 (norm_nonneg _) (by positivity)
      _ = (1 / (h : ℝ) * (((b w : ℝ) - a w) * ‖(k.natAbs * h) • θ w‖))⁻¹ := by
          field_simp; norm_num

/-- Equidistribution in a residue class of a full period. -/
theorem equi_period {L : Filter ι} {Q : ι → ℕ} {h x : ℕ} (hx : x < h) {θ : ι → 𝕋}
    (hQ : ∀ᶠ w in L, 0 < Q w ∧ h ∣ Q w ∧ Q w • θ w = 0)
    (hk : ∀ k : ℕ, 0 < k → ∀ᶠ w in L, (k * h) • θ w ≠ 0) :
    EquiAlong L (fun w => cls 0 (Q w) h x) θ := by
  refine ⟨?_, fun k hk0 => ?_⟩
  · filter_upwards [hQ] with w h1
    exact ⟨x, mem_cls.2 ⟨⟨Nat.zero_le _, hx.trans_le (Nat.le_of_dvd h1.1 h1.2.1)⟩,
      Nat.mod_eq_of_lt hx⟩⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hQ, hk _ (Int.natAbs_pos.2 hk0)] with w ⟨h1, ⟨m, hm⟩, h3⟩ h4
    have h5 := fourier_pow_ge k h (θ w)
    have h6 : 0 < ‖(k.natAbs * h) • θ w‖ := norm_pos_iff.2 h4
    have hne : (fourier k (θ w) : ℂ) ^ h ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at h5; linarith
    have hcl : cls 0 (Q w) h x = (range m).image fun j => x + h * j := by
      ext t
      rw [mem_cls, mem_image]
      constructor
      · rintro ⟨⟨-, h7⟩, h8⟩
        have h9 := Nat.div_add_mod t h
        refine ⟨t / h, mem_range.2 ?_, by omega⟩
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hm] at h7; rwa [mul_comm]
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨Nat.zero_le _, ?_⟩, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]⟩
        have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt (mem_range.1 hj))
        rw [Nat.mul_succ] at this
        rw [hm]; omega
    have h7 : ∑ t ∈ cls 0 (Q w) h x, (fourier k (t • θ w) : ℂ) = 0 := by
      simp_rw [fourier_nsmul]
      rw [hcl, sum_image fun i _ j _ hij => by
        have h3 : h * i = h * j := by simpa using hij
        exact Nat.eq_of_mul_eq_mul_left (by omega) h3]
      simp_rw [pow_add, pow_mul]
      have h8 : (fourier k (θ w) : ℂ) ^ Q w = 1 := by rw [← fourier_nsmul, h3]; simp
      rw [← mul_sum, geom_sum_eq hne, ← pow_mul, ← hm, h8]
      simp
    rw [avgPt, h7, mul_zero]

end AckelsbergRichterStability
