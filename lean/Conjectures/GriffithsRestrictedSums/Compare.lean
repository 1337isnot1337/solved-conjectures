import Conjectures.GriffithsRestrictedSums.Alternate
import Conjectures.GriffithsRestrictedSums.Scale
import Conjectures.GriffithsRestrictedSums.Weights

/-!
# Comparison of consecutive layers

The averaged difference `P A j - P A (j - 1)` is a combination of the drops of the expected
fraction `g`. After division by the largest weight, its limit is governed by the alternating sum
`FF x` and by the position of `j` relative to the middle layer.
-/

namespace GriffithsRestrictedSums

open Finset Filter Topology

/-- The coefficient of a drop in the averaged difference. -/
noncomputable def cf (N j t : ℕ) : ℝ := q N j t * ((j - t) / j) - q N j (t + 1) * ((t + 1) / j)

/-- The averaged difference, written as in `avg_diff`. -/
noncomputable def Sd (G : ℕ → ℝ) (N j : ℕ) : ℝ := ∑ s ∈ range (j + 1), q N j s *
  ((j - s) / j * (G s - G (s + 1)) - s / j * (G (s - 1) - G s))

lemma Sd_eq (G : ℕ → ℝ) (N j : ℕ) :
    Sd G N j = ∑ t ∈ range j, (G t - G (t + 1)) * cf N j t := by
  have h1 : ∑ s ∈ range (j + 1), q N j s * ((j - s) / j * (G s - G (s + 1))) =
      ∑ t ∈ range j, (G t - G (t + 1)) * (q N j t * ((j - t) / j)) := by
    rw [sum_range_succ, sub_self, zero_div, zero_mul, mul_zero, add_zero]
    exact sum_congr rfl fun t _ => by ring
  have h2 : ∑ s ∈ range (j + 1), q N j s * (s / j * (G (s - 1) - G s)) =
      ∑ t ∈ range j, (G t - G (t + 1)) * (q N j (t + 1) * ((t + 1) / j)) := by
    rw [sum_range_succ', Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun t _ => ?_
    rw [Nat.add_sub_cancel]; push_cast; ring
  unfold Sd cf
  simp only [mul_sub (q N j _), mul_sub (G _ - G _), sum_sub_distrib, h1, h2]

lemma abs_cf_le {N j t : ℕ} (ht : t < j) : |cf N j t| ≤ q N j (mode N j) := by
  have hj : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have ht' : (t : ℝ) + 1 ≤ j := by exact_mod_cast ht
  have h1 := q_nonneg N j t
  have h2 := q_nonneg N j (t + 1)
  have a1 : 0 ≤ (j - t : ℝ) / j := div_nonneg (by linarith) hj.le
  have a2 : (j - t : ℝ) / j ≤ 1 := by
    rw [div_le_one hj]; have : (0 : ℝ) ≤ t := by positivity
    linarith
  have a3 : (t + 1 : ℝ) / j ≤ 1 := by rwa [div_le_one hj]
  have b1 := (mul_le_of_le_one_right h1 a2).trans (q_le_mode N j t)
  have b2 := (mul_le_of_le_one_right h2 a3).trans (q_le_mode N j (t + 1))
  have b3 := mul_nonneg h1 a1
  have b4 : 0 ≤ q N j (t + 1) * ((t + 1) / j) := by positivity
  unfold cf
  rw [abs_le]; constructor <;> linarith

lemma Sd_lower {G : ℕ → ℝ} (hG : Antitone G) (h0 : G 0 ≤ 1) (hn : ∀ s, 0 ≤ G s) {N j r : ℕ}
    (hr : r = mode N j) (hq : 0 < q N j r) {D : Finset ℤ}
    (hD : ∀ d ∈ D, 0 ≤ (r : ℤ) + d ∧ (r + d).toNat < j) :
    ∑ d ∈ D, (G (r + d).toNat - G ((r + d).toNat + 1)) * (cf N j (r + d).toNat / q N j r + 1) - 1 ≤
      Sd G N j / q N j r := by
  set f : ℕ → ℝ := fun t => (G t - G (t + 1)) * (cf N j t / q N j r + 1)
  have hinj : Set.InjOn (fun d : ℤ => (r + d).toNat) D := by
    intro a ha b hb h
    have := (hD a ha).1
    have := (hD b hb).1
    simp only at h
    omega
  have h1 : ∑ d ∈ D, f (r + d).toNat = ∑ t ∈ D.image fun d : ℤ => (r + d).toNat, f t :=
    (sum_image hinj).symm
  have h2 : ∑ t ∈ D.image fun d : ℤ => (r + d).toNat, f t ≤ ∑ t ∈ range j, f t := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun t ht _ => ?_
    · intro t ht
      obtain ⟨d, hd, rfl⟩ := mem_image.1 ht
      exact mem_range.2 (hD d hd).2
    · have h3 := abs_cf_le (N := N) (mem_range.1 ht)
      rw [← hr] at h3
      have h4 : -1 ≤ cf N j t / q N j r := by
        rw [le_div_iff₀ hq]; linarith [(abs_le.1 h3).1]
      exact mul_nonneg (sub_nonneg.2 (hG (Nat.le_succ t))) (by linarith)
  have h5 : ∑ t ∈ range j, f t = Sd G N j / q N j r + (G 0 - G j) := by
    simp only [f, mul_add, mul_one, sum_add_distrib, sum_range_sub', Sd_eq, sum_div,
      mul_div_assoc]
  change ∑ d ∈ D, f (r + d).toNat - 1 ≤ _
  have := hn j
  linarith

/-! ### Limits of the coefficients -/

lemma prod_lim {I : Type*} {l : Filter I} {Q u α : I → ℝ} (hQ : Tendsto Q l (𝓝 1))
    (hu : Tendsto (fun i => u i - α i) l (𝓝 0)) (hα : ∀ᶠ i in l, |α i| ≤ 1) :
    Tendsto (fun i => Q i * u i - α i) l (𝓝 0) := by
  have h1 : Tendsto (fun i => Q i - 1) l (𝓝 0) := by simpa using hQ.sub_const 1
  have h2 : Tendsto (fun i => (Q i - 1) * α i) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using h1.abs)
    filter_upwards [hα] with i hi
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  have h3 := ((h1.mul hu).add h2).add hu
  simp only [mul_zero, add_zero] at h3
  exact h3.congr fun i => by ring

lemma tendsto_q_even (i : ℤ) : Tendsto (fun x : ℕ × ℕ =>
    q x.1 x.2 (mode x.1 x.2 + 2 * i).toNat / q x.1 x.2 (mode x.1 x.2)) orders (𝓝 1) := by
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · refine (tendsto_q_up n).congr fun x => ?_
    congr 2
  · refine (tendsto_q_down n).congr fun x => ?_
    congr 2; omega

/-- The relative order of the layer. -/
noncomputable def ra (x : ℕ × ℕ) : ℝ := x.2 / (2 * x.1)

lemma ra_bounds : ∀ᶠ x in orders, 1 / 4 ≤ ra x ∧ ra x ≤ 1 / 2 := by
  filter_upwards [orders_large 1] with x ⟨h0, h1, h2⟩
  have h0' : (0 : ℝ) < x.1 := by exact_mod_cast h0
  have h1' : (x.1 : ℝ) ≤ 2 * x.2 := by exact_mod_cast h1
  have h2' : (x.2 : ℝ) ≤ x.1 := by exact_mod_cast h2
  unfold ra
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

lemma tendsto_pos (d : ℤ) : Tendsto (fun x : ℕ × ℕ =>
    ((mode x.1 x.2 : ℝ) + d) / x.2 - (1 - ra x)) orders (𝓝 0) := by
  have h1 : Tendsto (fun x : ℕ × ℕ => (d : ℝ) / x.2) orders (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_orders (2 * |(d : ℝ)|))
    filter_upwards [orders_large 1] with x ⟨h0, h1, h2⟩
    have h0' : (0 : ℝ) < x.1 := by exact_mod_cast h0
    have h1' : (x.1 : ℝ) ≤ 2 * x.2 := by exact_mod_cast h1
    have h2' : (0 : ℝ) < x.2 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2', div_le_div_iff₀ h2' h0']
    nlinarith [abs_nonneg (d : ℝ)]
  have h2 := tendsto_mode_div.add h1
  rw [add_zero] at h2
  exact h2.congr fun x => by unfold ra; ring

/-- Eventually `mode + d` lies strictly inside the range of summation. -/
lemma pos_inside (d : ℤ) : ∀ᶠ x in orders, 0 ≤ (mode x.1 x.2 : ℤ) + d ∧
    (mode x.1 x.2 + d).toNat < x.2 := by
  filter_upwards [tendsto_mode.eventually_ge_atTop d.natAbs, orders_large 1, ra_bounds,
    (tendsto_pos d).eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with x h1 h2 h3 h4
  have h0 : 0 ≤ (mode x.1 x.2 : ℤ) + d := by omega
  refine ⟨h0, ?_⟩
  have hj : (0 : ℝ) < x.2 := by exact_mod_cast (by omega : 0 < x.2)
  have h5 : ((mode x.1 x.2 : ℝ) + d) / x.2 < 1 := by linarith [h3.1]
  rw [div_lt_one hj] at h5
  have h6 : (mode x.1 x.2 : ℤ) + d < x.2 := by exact_mod_cast h5
  omega

lemma q_odd {N j t : ℕ} (hr : 0 < q N j (mode N j)) (ht : (t + mode N j) % 2 = 1) :
    q N j t = 0 := by
  have h1 : (j - mode N j) % 2 = 0 := by
    by_contra h
    rw [q_parity h] at hr
    exact lt_irrefl _ hr
  have h2 := mode_le N j
  by_cases h : j < t
  · exact q_of_gt h
  · exact q_parity (by omega)

lemma tendsto_cf (d : ℤ) : Tendsto (fun x : ℕ × ℕ =>
    cf x.1 x.2 (mode x.1 x.2 + d).toNat / q x.1 x.2 (mode x.1 x.2) + (1 / 2 - ra x))
    orders (𝓝 ((-1) ^ d / 2)) := by
  have hq : ∀ᶠ x : ℕ × ℕ in orders, 0 < q x.1 x.2 (mode x.1 x.2) := by
    filter_upwards [orders_large 5] with x hx
    exact q_mode_pos (by omega) hx.1
  have hcast : ∀ᶠ x : ℕ × ℕ in orders,
      (((mode x.1 x.2 + d).toNat : ℕ) : ℝ) = mode x.1 x.2 + d := by
    filter_upwards [pos_inside d] with x hx
    have : (((mode x.1 x.2 + d).toNat : ℕ) : ℤ) = mode x.1 x.2 + d := Int.toNat_of_nonneg hx.1
    exact_mod_cast this
  rcases Int.even_or_odd' d with ⟨i, rfl | rfl⟩
  · have h1 := prod_lim (tendsto_q_even i) (u := fun x => 1 - ((mode x.1 x.2 : ℝ) + (2 * i : ℤ)) / x.2)
      (α := ra) (by
        have := (tendsto_pos (2 * i)).neg
        rw [neg_zero] at this
        exact this.congr fun x => by ring) (by
        filter_upwards [ra_bounds] with x hx
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    have h2 := h1.add_const (1 / 2)
    rw [zero_add] at h2
    rw [(even_two_mul i).neg_one_zpow]
    refine h2.congr' ?_
    filter_upwards [hq, hcast, pos_inside (2 * i)] with x a1 a2 a3
    have hj : (0 : ℝ) < x.2 := by exact_mod_cast (by omega : 0 < x.2)
    unfold cf
    rw [q_odd (t := (mode x.1 x.2 + 2 * i).toNat + 1) a1 (by omega), a2]
    field_simp
    ring
  · have h1 := prod_lim (tendsto_q_even (i + 1))
      (u := fun x => ((mode x.1 x.2 : ℝ) + (2 * i + 2 : ℤ)) / x.2)
      (α := fun x => 1 - ra x) (tendsto_pos (2 * i + 2)) (by
        filter_upwards [ra_bounds] with x hx
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    have h2 := h1.neg.add_const (-1 / 2)
    rw [neg_zero, zero_add] at h2
    rw [(odd_two_mul_add_one i).neg_one_zpow]
    refine h2.congr' ?_
    filter_upwards [hq, hcast, pos_inside (2 * i + 1)] with x a1 a2 a3
    have hj : (0 : ℝ) < x.2 := by exact_mod_cast (by omega : 0 < x.2)
    have e : (mode x.1 x.2 + 2 * (i + 1)).toNat = (mode x.1 x.2 + (2 * i + 1)).toNat + 1 := by omega
    unfold cf
    rw [q_odd (t := (mode x.1 x.2 + (2 * i + 1)).toNat) a1 (by omega), a2, e]
    push_cast
    field_simp
    ring

/-! ### The averaged difference -/

lemma law_nonempty {x : ℝ} {r : ℕ} (h1 : 1 ≤ kap r) (h2 : 1 ≤ qq x r) (h3 : 1 ≤ r) :
    Nonempty (Fin (kap r ^ 7) × Fin (LL x r)) :=
  ⟨⟨0, pow_pos h1 7⟩, ⟨0, Nat.mul_pos h2 (pow_pos h3 2)⟩⟩

lemma tendsto_drop {x : ℝ} (hx : 0 < x) (d : ℤ) : Tendsto (fun y : ℕ × ℕ =>
    g (law x (mode y.1 y.2)) (mode y.1 y.2 + d).toNat -
      g (law x (mode y.1 y.2)) ((mode y.1 y.2 + d).toNat + 1)) orders (𝓝 (DD (2 ^ d * x))) := by
  have h1 := ((tendsto_g_law hx d).sub (tendsto_g_law hx (d + 1))).comp tendsto_mode
  have e : GG (2 ^ d * x) - GG (2 ^ (d + 1) * x) = DD (2 ^ d * x) := by
    unfold DD; rw [zpow_add_one₀ (by norm_num)]; congr 2; ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [pos_inside d] with y hy
  simp only [Function.comp]
  congr 2; omega

theorem Sd_eventually {x : ℝ} (hx : 0 < x) (hF : 0 < FF x) : ∀ᶠ y in orders,
    q y.1 y.2 (mode y.1 y.2) * (FF x / 4 - (1 / 2 - ra y)) ≤
      Sd (g (law x (mode y.1 y.2))) y.1 y.2 := by
  have h1 : HasSum (fun d : ℤ => DD (2 ^ d * x) * ((-1) ^ d / 2 + 1)) (FF x / 2 + 1) := by
    have := ((summable_FF hx).hasSum.div_const 2).add (hasSum_DD hx)
    exact this.congr_fun fun d => by ring
  obtain ⟨D, hD⟩ := (h1.eventually_const_lt
    (show 3 * FF x / 8 + 1 < FF x / 2 + 1 by linarith)).exists
  have h2 : Tendsto (fun y : ℕ × ℕ => ∑ d ∈ D,
      (g (law x (mode y.1 y.2)) (mode y.1 y.2 + d).toNat -
        g (law x (mode y.1 y.2)) ((mode y.1 y.2 + d).toNat + 1)) *
      (cf y.1 y.2 (mode y.1 y.2 + d).toNat / q y.1 y.2 (mode y.1 y.2) + (1 / 2 - ra y) + 1))
      orders (𝓝 (∑ d ∈ D, DD (2 ^ d * x) * ((-1) ^ d / 2 + 1))) :=
    tendsto_finsetSum D fun d _ => (tendsto_drop hx d).mul ((tendsto_cf d).add_const 1)
  have h3 : ∀ᶠ y in orders, ∀ d ∈ D, 0 ≤ (mode y.1 y.2 : ℤ) + d ∧
      (mode y.1 y.2 + d).toNat < y.2 := (eventually_all_finset D).2 fun d _ => pos_inside d
  have h4 : Tendsto (fun y : ℕ × ℕ => ∑ d ∈ D,
      (g (law x (mode y.1 y.2)) (mode y.1 y.2 + d).toNat -
        g (law x (mode y.1 y.2)) ((mode y.1 y.2 + d).toNat + 1)))
      orders (𝓝 (∑ d ∈ D, DD (2 ^ d * x))) :=
    tendsto_finsetSum D fun d _ => tendsto_drop hx d
  have h5 : ∑ d ∈ D, DD (2 ^ d * x) ≤ 1 :=
    sum_le_hasSum D (fun d _ => DD_nonneg (by positivity)) (hasSum_DD hx)
  filter_upwards [h2.eventually_const_lt hD, h3,
    h4.eventually_lt_const (show _ < 1 + FF x / 4 by linarith), ra_bounds, orders_large 5,
    (tendsto_kap.comp tendsto_mode).eventually_ge_atTop 1,
    ((tendsto_qq hx).comp tendsto_mode).eventually_ge_atTop 1,
    tendsto_mode.eventually_ge_atTop 1] with y a1 a2 a3 a4 a5 a6 a7 a8
  have : Nonempty (Fin (kap (mode y.1 y.2) ^ 7) × Fin (LL x (mode y.1 y.2))) :=
    law_nonempty a6 a7 a8
  have hq : 0 < q y.1 y.2 (mode y.1 y.2) := q_mode_pos (by omega) a5.1
  have h6 := Sd_lower (g_antitone (law x (mode y.1 y.2))) (g_zero _).le (g_nonneg _) rfl hq a2
  simp only [add_right_comm _ (1 / 2 - ra y) (1 : ℝ)] at a1
  simp only [mul_add _ _ (1 / 2 - ra y), sum_add_distrib, ← sum_mul] at a1
  rw [mul_comm, ← le_div_iff₀ hq]
  nlinarith [a4.1, a4.2]


end GriffithsRestrictedSums
