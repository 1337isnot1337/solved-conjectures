import Conjectures.AckelsbergRichterStability.Arcs
import Conjectures.AckelsbergRichterStability.Grid

/-!
# The phases rotate quickly

`Arcs.fast` states that `H ‖(k h) θ‖` tends to infinity for every `k > 0`.  Otherwise the
phases of each class of a bounded modulus drift slowly, so that the first set fills whole classes
of this modulus in short intervals, which its density does not allow.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

/-- The number of integers of a class in an interval of positive proportion. -/
theorem card_cls_ge {a L p r : ℕ} (hr : r < p) : (L : ℝ) / p - 1 ≤ #(cls a (a + L) p r) := by
  have := (card_cls (a := a) (b := a + L) hr (by omega)).1
  push_cast at this
  rwa [add_sub_cancel_left] at this

/-- Except for finitely many times, a moving point is not on the boundary of an arc. -/
theorem exists_time {p : ℕ} (φ : ℕ → 𝕋) {l r : ℝ} (hl : l ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ ∀ i < p, ‖φ i + ((τ * l : ℝ) : 𝕋)‖ ≠ r := by
  set m : ℝ := min (1 / 2) (1 / (2 * |l|))
  have hl' : 0 < |l| := abs_pos.2 hl
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hm2 : m * |l| ≤ 1 / 2 := by
    calc m * |l| ≤ 1 / (2 * |l|) * |l| := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  have hinj : ∀ (q : 𝕋), {τ | τ ∈ Set.Ioc 0 m ∧ ((τ * l : ℝ) : 𝕋) = q}.Subsingleton := by
    rintro q τ ⟨h1, h2⟩ τ' ⟨h3, h4⟩
    have h5 : ((τ * l - τ' * l : ℝ) : 𝕋) = 0 := by rw [AddCircle.coe_sub, h2, h4, sub_self]
    have h6 : |τ * l - τ' * l| ≤ 1 / 2 := by
      rw [← sub_mul, abs_mul]
      refine le_trans ?_ hm2
      gcongr
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    have h7 := norm_coe_of_le h6
    rw [h5, norm_zero, eq_comm, abs_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero] at h7
    exact h7.resolve_right hl
  have hfin : (⋃ i ∈ range p, ({τ | τ ∈ Set.Ioc 0 m ∧ ((τ * l : ℝ) : 𝕋) = ((r : ℝ) : 𝕋) - φ i} ∪
      {τ | τ ∈ Set.Ioc 0 m ∧ ((τ * l : ℝ) : 𝕋) = ((-r : ℝ) : 𝕋) - φ i})).Finite :=
    (range p).finite_toSet.biUnion fun i _ => (hinj _).finite.union (hinj _).finite
  obtain ⟨τ, h1, h2⟩ := (Set.Ioc_infinite hm).exists_notMem_finite hfin
  refine ⟨τ, h1.1, h1.2.trans (min_le_left _ _), fun i hi h3 => h2 ?_⟩
  simp only [Set.mem_iUnion]
  refine ⟨i, mem_range.2 hi, ?_⟩
  obtain ⟨s, hs, hs', -⟩ := exists_lift (φ i + ((τ * l : ℝ) : 𝕋))
  rw [h3] at hs'
  rcases abs_cases s with h4 | h4
  · left
    exact ⟨h1, by rw [← hs', h4.1, hs]; abel⟩
  · right
    exact ⟨h1, by rw [← hs', h4.1, neg_neg, hs]; abel⟩

variable {α β : ℝ} {A B : ℕ → Set ℕ} {N H n : ℕ × ℕ → ℕ} {wit : ℕ → ℕ}
  {bad : ℕ × ℕ → Finset ℕ} {h x y : ℕ} {θ : ℕ × ℕ → 𝕋} {c e : 𝕋}

/-- Slow rotation: the data extracted if some product `H ‖(k h) θ‖` stays bounded. -/
theorem slow_phases (D : Arcs α β A B H n h x y θ c e)
    (hH : Tendsto H bilim atTop) {k : ℕ} (hk : 0 < k)
    (hslow : ¬ Tendsto (fun w => (H w : ℝ) * ‖(k * h) • θ w‖) bilim atTop) :
    ∃ (θ₀ : 𝕋) (q : ℕ) (l M : ℝ) (s : ℕ × ℕ → ℝ), 0 < q ∧ addOrderOf (h • θ₀) = q ∧ l ≠ 0 ∧
      Tendsto θ bilim (𝓝 θ₀) ∧ Tendsto (fun w => H w * s w) bilim (𝓝 l) ∧
      (∀ᶠ w in (bilim : Filter (ℕ × ℕ)), |H w * s w| ≤ M) ∧
      ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ((s w : ℝ) : 𝕋) = (h * q) • θ w := by
  have hHR : Tendsto (fun w => (H w : ℝ)) bilim atTop := tendsto_natCast_atTop_atTop.comp hH
  rw [tendsto_atTop] at hslow
  push Not at hslow
  obtain ⟨M, hM⟩ := hslow
  obtain ⟨θ₀, hθ₀⟩ := exists_lim bilim θ
  have hpos : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 0 < H w := hH.eventually_gt_atTop 0
  have hM' : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ‖(k * h) • θ w‖ ≤ M / H w := by
    filter_upwards [hM, hpos] with w h1 h2
    rw [le_div_iff₀ (Nat.cast_pos.2 h2)]; linarith
  have hlim0 : ∀ m : ℕ, Tendsto (fun w => m • θ w) bilim (𝓝 (m • θ₀)) := fun m =>
    ((continuous_nsmul m).tendsto θ₀).comp hθ₀
  have hkg : k • (h • θ₀) = 0 := by
    rw [← mul_nsmul']
    refine tendsto_nhds_unique (hlim0 (k * h)) ?_
    exact squeeze_zero_norm' hM' (hHR.const_div_atTop M)
  set q := addOrderOf (h • θ₀)
  have hqk : q ∣ k := addOrderOf_dvd_of_nsmul_eq_zero hkg
  have hq : 0 < q := Nat.pos_of_dvd_of_pos hqk hk
  obtain ⟨m, rfl⟩ := hqk
  have hm : 0 < m := Nat.pos_of_mul_pos_left hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg0 : (h * q) • θ₀ = 0 := by
    rw [mul_comm, mul_nsmul']; exact addOrderOf_nsmul_eq_zero _
  have hsmall : Tendsto (fun w => ‖(h * q) • θ w‖) bilim (𝓝 0) := by
    have := (hlim0 (h * q)).norm
    rwa [hg0, norm_zero] at this
  choose s hs1 hs2 _ using fun w => exists_lift ((h * q) • θ w)
  have hbd : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), |H w * s w| ≤ M := by
    filter_upwards [hM, hsmall.eventually_lt_const (show (0 : ℝ) < 1 / (2 * m) by positivity)]
      with w h1 h2
    have h3 : m * ‖(h * q) • θ w‖ ≤ 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h2; linarith
    have h4 := norm_nsmul_of_small h3
    rw [← mul_nsmul', show m * (h * q) = q * m * h by ring] at h4
    rw [abs_mul, Nat.abs_cast, hs2]
    rw [h4] at h1
    refine le_trans ?_ h1.le
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) hm1
  obtain ⟨l, -, hl⟩ := exists_lim_Icc bilim (hbd.mono fun w hw => abs_le.1 hw)
  refine ⟨θ₀, q, l, M, s, hq, rfl, ?_, hθ₀, hl, hbd, Eventually.of_forall hs1⟩
  obtain ⟨Q, hQ, hQH⟩ := D.period
  have h1 : Tendsto (fun w => |H w * s w| * ((Q w : ℝ) / H w)) bilim (𝓝 (|l| * 1)) :=
    hl.abs.mul hQH
  have h2 : (1 : ℝ) ≤ |l| * 1 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [hQ, D.order q hq, hpos] with w h3 h4 h5
    have h6 := one_le_mul_norm (x := (h * q) • θ w) h3.1
      (by rw [← mul_nsmul', mul_comm, mul_nsmul', h3.2, nsmul_zero]) (by rwa [mul_comm h q])
    have h7 : (H w : ℝ) ≠ 0 := by exact_mod_cast h5.ne'
    rw [abs_mul, Nat.abs_cast, hs2]
    calc (1 : ℝ) ≤ _ := h6
      _ = _ := by field_simp
  intro h0
  rw [h0] at h2; norm_num at h2

/-- In a short interval the phases of a class are almost constant. -/
theorem phase_near {p : ℕ} (hp : 0 < p) {θ₀ : 𝕋} {l M : ℝ} {s : ℕ × ℕ → ℝ}
    (hH : Tendsto H bilim atTop) (hθ : Tendsto θ bilim (𝓝 θ₀))
    (hl : Tendsto (fun w => H w * s w) bilim (𝓝 l))
    (hM : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), |H w * s w| ≤ M)
    (hs : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ((s w : ℝ) : 𝕋) = p • θ w) {τ ζ ρ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hζ : 0 < ζ) (hζM : ζ * M ≤ ρ / 4) (hρ : 0 < ρ) :
    ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∀ r < p, ∀ t : ℕ, t % p = r → τ * H w ≤ t →
      (t : ℝ) ≤ (τ + ζ) * H w → ‖t • θ w - (r • θ₀ + ((τ * (l / p) : ℝ) : 𝕋))‖ ≤ ρ := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hHR : Tendsto (fun w => (H w : ℝ)) bilim atTop := tendsto_natCast_atTop_atTop.comp hH
  have h1 := eventually_forall_lt (W := (bilim : Filter (ℕ × ℕ)))
    (p := fun w r => ‖r • θ w - r • θ₀‖ < ρ / 4) p fun r _ => by
      have := Metric.tendsto_nhds.1 (((continuous_nsmul r).tendsto θ₀).comp hθ) (ρ / 4) (by positivity)
      simpa only [dist_eq_norm, Function.comp_apply] using this
  filter_upwards [h1, hM, hs, Metric.tendsto_nhds.1 hl (ρ / 4) (by positivity),
    (hHR.const_div_atTop (p * M)).eventually_lt_const (show (0 : ℝ) < ρ / 4 by positivity),
    hH.eventually_gt_atTop 0] with w a1 a2 a3 a4 a5 a6 r hr t ht ht1 ht2
  have hHw : (0 : ℝ) < H w := Nat.cast_pos.2 a6
  have hM0 : 0 ≤ M := (abs_nonneg _).trans a2
  have h2 : t • θ w = r • θ w + (((t / p : ℕ) * s w : ℝ) : 𝕋) := by
    conv_lhs => rw [← Nat.mod_add_div t p, ht, add_nsmul, mul_comm, mul_nsmul', ← a3]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  have h3 : ((t / p : ℕ) : ℝ) = (t - r) / p := by
    have : (r : ℝ) + p * (t / p : ℕ) = t := by rw [← ht]; exact_mod_cast Nat.mod_add_div t p
    field_simp; linarith
  rw [h2, add_sub_add_comm, ← AddCircle.coe_sub]
  refine (norm_add_le _ _).trans ?_
  have h4 : |((t / p : ℕ) * s w : ℝ) - τ * (l / p)| ≤ 3 * (ρ / 4) := by
    have e : ((t / p : ℕ) * s w : ℝ) - τ * (l / p) = (((t - τ * H w) / H w) * (H w * s w)
        + τ * (H w * s w - l) - r / H w * (H w * s w)) / p := by
      rw [h3]; field_simp; ring
    rw [e, abs_div, abs_of_pos hp0]
    refine (div_le_self (abs_nonneg _) hp').trans ?_
    have b1 : |((t : ℝ) - τ * H w) / H w * (H w * s w)| ≤ ρ / 4 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) hHw.le)]
      refine le_trans ?_ hζM
      gcongr
      rw [div_le_iff₀ hHw]; linarith
    have b2 : |τ * (H w * s w - l)| ≤ ρ / 4 := by
      rw [abs_mul, abs_of_nonneg hτ0]
      rw [Real.dist_eq] at a4
      calc τ * |H w * s w - l| ≤ 1 * |H w * s w - l| := by gcongr
        _ ≤ _ := by linarith
    have b3 : |(r : ℝ) / H w * (H w * s w)| ≤ ρ / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine le_trans ?_ a5.le
      have : (r : ℝ) ≤ p := by exact_mod_cast hr.le
      calc (r : ℝ) / H w * |H w * s w| ≤ p / H w * M := by gcongr
        _ = _ := by ring
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le (((t : ℝ) - τ * H w) / H w * (H w * s w)) (τ * (H w * s w - l))]
  linarith [norm_coe_le (((t / p : ℕ) * s w : ℝ) - τ * (l / p)), a1 r hr]

/-- **The phases rotate quickly.** -/
theorem Arcs.fast (D : Arcs α β A B H n h x y θ c e) (B0 : Base α β A B N H n h x y)
    (S : Scale α β A B N H wit bad) (R : Rows α β A B N) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun w => (H w : ℝ) * ‖(k * h) • θ w‖) bilim atTop := by
  classical
  by_contra hslow
  have hh : 0 < h := by have := B0.hx; omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  obtain ⟨θ₀, q, l, M, s, hq, hord, hl0, hθ, hl, hM, hs⟩ := slow_phases D S.top hk hslow
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  set p := h * q
  have hp : 0 < p := Nat.mul_pos hh hq
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set u := (h : ℝ) * α
  set v := (h : ℝ) * β - h + 1
  have huv : u + v < 1 := by
    have : u + v = 1 - h * (1 - (α + β)) := by simp only [u, v]; ring
    rw [this]
    have := mul_pos hhR (sub_pos.2 R.hσ)
    linarith
  have hM0 : 0 ≤ M := by obtain ⟨w, hw⟩ := hM.exists; exact (abs_nonneg _).trans hw
  have hgrid : 1 - 1 / (q : ℝ) ≤ v := by
    have h1 : ∀ i < q, ‖y • θ₀ + i • (h • θ₀) - e‖ ≤ v / 2 := by
      intro i hi
      have hr : y + h * i < p := by
        have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at this
        have := B0.hy
        omega
      have e1 : y • θ₀ + i • (h • θ₀) = (y + h * i) • θ₀ := by
        rw [add_nsmul, ← mul_nsmul', mul_comm i h]
      rw [e1]
      refine le_of_forall_pos_le_add fun ρ hρ => ?_
      obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, η ≤ ρ / 2 ∧ η * M ≤ ρ / 2 / 4 := by
        refine ⟨min (ρ / 2) (ρ / 8 / (M + 1)), lt_min (by positivity) (by positivity),
          min_le_left _ _, ?_⟩
        calc _ ≤ ρ / 8 / (M + 1) * (M + 1) := by gcongr; exacts [min_le_right _ _, by linarith]
          _ = _ := by field_simp; norm_num
      obtain ⟨w, ⟨b, b1, b2, b3⟩, h3⟩ := ((D.grid p hp (dvd_mul_right h q) _ hr (by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt B0.hy]) η hη).and
        (phase_near hp S.top hθ hl hM hs le_rfl zero_le_one hη hη2 (half_pos hρ))).exists
      have h4 := h3 _ hr b b1 (by rw [zero_mul]; positivity) (by rwa [zero_add])
      rw [zero_mul, AddCircle.coe_zero, add_zero, norm_sub_rev] at h4
      rw [← sub_add_sub_cancel _ (b • θ w)]
      exact (norm_add_le _ _).trans (by linarith)
    have := coset_arc hq hord h1
    linarith
  have huq : u * q < 1 := by
    have h1 : u < 1 / q := by linarith
    rwa [lt_div_iff₀ hq'] at h1
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_time (p := p) (fun r => r • θ₀ - c) (r := u / 2)
    (div_ne_zero hl0 hpR.ne')
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ r < p,
      2 * ρ ≤ |‖r • θ₀ - c + ((τ * (l / p) : ℝ) : 𝕋)‖ - u / 2| := by
    obtain ⟨r, hr, hmin⟩ := exists_min_image (range p)
      (fun r => |‖r • θ₀ - c + ((τ * (l / p) : ℝ) : 𝕋)‖ - u / 2|) ⟨0, mem_range.2 hp⟩
    have h1 := abs_pos.2 (sub_ne_zero.2 (hτ r (mem_range.1 hr)))
    exact ⟨_, half_pos h1, fun r' hr' => by
      rw [mul_div_cancel₀ _ two_ne_zero]; exact hmin r' (mem_range.2 hr')⟩
  obtain ⟨ζ, hζ, hζ1, hζ2⟩ : ∃ ζ > 0, 2 * ζ ≤ 1 / 2 ∧ 2 * ζ * M ≤ ρ / 4 := by
    refine ⟨min (1 / 4) (ρ / 8 / (M + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · linarith [min_le_left (1 / 4) (ρ / 8 / (M + 1))]
    · calc _ ≤ 2 * (ρ / 8 / (M + 1)) * (M + 1) := by
            gcongr; exacts [min_le_right _ _, by linarith]
        _ = _ := by field_simp; norm_num
  have hnear := phase_near hp S.top hθ hl hM hs hτ0.le (by linarith) (by linarith : 0 < 2 * ζ)
    hζ2 hρ
  set a : ℕ × ℕ → ℕ := fun w => ⌈τ * H w⌉₊
  set L : ℕ × ℕ → ℕ := fun w => ⌊ζ * H w⌋₊
  have hHR : Tendsto (fun w => (H w : ℝ)) bilim atTop := tendsto_natCast_atTop_atTop.comp S.top
  have ha1 : ∀ w, τ * H w ≤ a w := fun w => Nat.le_ceil _
  have ha2 : ∀ w, (a w : ℝ) ≤ τ * H w + 1 := fun w => (Nat.ceil_lt_add_one (by positivity)).le
  have hL1 : ∀ w, (L w : ℝ) ≤ ζ * H w := fun w => Nat.floor_le (by positivity)
  have hL2 : ∀ w, ζ * H w ≤ L w + 1 := fun w => (Nat.lt_floor_add_one _).le
  have hlarge : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 1 ≤ ζ * H w :=
    (hHR.const_mul_atTop hζ).eventually_ge_atTop 1
  have hend : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∀ t ∈ Ico (a w) (a w + L w),
      t < H w ∧ τ * H w ≤ t ∧ (t : ℝ) ≤ (τ + 2 * ζ) * H w := by
    filter_upwards [hlarge, S.pos] with w h1 h2 t ht
    obtain ⟨h3, h4⟩ := mem_Ico.1 ht
    have h3 : (a w : ℝ) ≤ t := by exact_mod_cast h3
    have h4 : (t : ℝ) < a w + L w := by exact_mod_cast h4
    have h5 := ha1 w
    have h6 := ha2 w
    have h7 := hL1 w
    have h8 : (t : ℝ) < (τ + 2 * ζ) * H w := by linarith
    have hHw : (0 : ℝ) < H w := Nat.cast_pos.2 h2
    refine ⟨?_, by linarith, h8.le⟩
    have : (t : ℝ) < H w := by nlinarith
    exact_mod_cast this
  have hAw : Tendsto (fun w => ((#(window (A w.1) (n w + a w) (L w)) : ℝ) - α * L w) / H w) bilim
      (𝓝 0) := by
    refine window_lim S.discA ?_
    filter_upwards [B0.start, S.lt R (show (0 : ℝ) < 1 / 4 by norm_num), hend, hlarge, S.pos]
      with w h1 h2 h3 h4 h5
    have h6 : (a w : ℝ) + L w ≤ 2 * H w := by
      have := ha2 w; have := hL1 w
      have hHw : (0 : ℝ) < H w := Nat.cast_pos.2 h5
      have h1H : (1 : ℝ) ≤ H w := by exact_mod_cast h5
      nlinarith
    have h7 : a w + L w ≤ 2 * H w := by exact_mod_cast h6
    have h8 : 4 * H w < N w := by
      have : (4 : ℝ) * H w < N w := by linarith
      exact_mod_cast this
    omega
  have hshift : ∀ w, #((Ico (a w) (a w + L w)).filter fun t => n w + t ∈ A w.1)
      = #(window (A w.1) (n w + a w) (L w)) := by
    intro w
    refine card_nbij' (fun t => t - a w) (fun t => a w + t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      have h1 := mem_Ico.1 h1
      have h3 : t - a w < L w := by omega
      refine mem_coe.2 (mem_window.2 ⟨h3, ?_⟩)
      change n w + a w + (t - a w) ∈ A w.1
      rwa [show n w + a w + (t - a w) = n w + t by omega]
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_window.1 (mem_coe.1 ht)
      have h3 : a w ≤ a w + t ∧ a w + t < a w + L w := by omega
      refine mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 h3, ?_⟩)
      change n w + (a w + t) ∈ A w.1
      rwa [← add_assoc]
    · intro t ht
      have h1 := mem_Ico.1 (mem_filter.1 (mem_coe.1 ht)).1
      exact Nat.add_sub_cancel' h1.1
    · intro t _; exact Nat.add_sub_cancel_left _ _
  have hinv : Tendsto (fun w => 2 / (H w : ℝ)) bilim (𝓝 0) := hHR.const_div_atTop 2
  by_cases hin : ∃ r < p, r % h = x ∧ ‖r • θ₀ - c + ((τ * (l / p) : ℝ) : 𝕋)‖ < u / 2
  · obtain ⟨r, hr, hrx, hru⟩ := hin
    have hru' : ‖r • θ₀ - c + ((τ * (l / p) : ℝ) : 𝕋)‖ ≤ u / 2 - 2 * ρ := by
      have := hρ' r hr
      rw [abs_of_neg (by linarith)] at this
      linarith
    have key : ζ / p ≤ α * ζ := by
      have e1 := (hAw.add D.fullA).add hinv
      rw [add_zero, add_zero] at e1
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨w, h1, h2, h3, h4⟩ := ((e1.eventually_lt_const hε).and (hnear.and (hend.and
        S.pos))).exists
      have hHw : (0 : ℝ) < H w := Nat.cast_pos.2 h4
      have h5 : cls (a w) (a w + L w) p r ⊆ ((Ico (a w) (a w + L w)).filter
          fun t => n w + t ∈ A w.1) ∪ (range (H w)).filter fun t => (t % h = x ∧
            ‖t • θ w - c‖ ≤ u / 2) ∧ n w + t ∉ A w.1 := by
        intro t ht
        obtain ⟨g1, g2⟩ := mem_cls.1 ht
        have g3 := h3 t (mem_Ico.2 g1)
        by_cases g4 : n w + t ∈ A w.1
        · exact mem_union_left _ (mem_filter.2 ⟨mem_Ico.2 g1, g4⟩)
        · refine mem_union_right _ (mem_filter.2 ⟨mem_range.2 g3.1, ⟨?_, ?_⟩, g4⟩)
          · rw [← Nat.mod_mod_of_dvd t (dvd_mul_right h q), g2, hrx]
          · have g5 := h2 r hr t g2 g3.2.1 g3.2.2
            have g6 : t • θ w - c = (t • θ w - (r • θ₀ + ((τ * (l / p) : ℝ) : 𝕋)))
              + (r • θ₀ - c + ((τ * (l / p) : ℝ) : 𝕋)) := by abel
            rw [g6]
            exact (norm_add_le _ _).trans (by linarith)
      have h6 := (card_le_card h5).trans (card_union_le _ _)
      rw [hshift] at h6
      have h7 := card_cls_ge (a := a w) (L := L w) hr
      have h8 : (#(cls (a w) (a w + L w) p r) : ℝ) ≤ #(window (A w.1) (n w + a w) (L w))
        + #((range (H w)).filter fun t => (t % h = x ∧
            ‖t • θ w - c‖ ≤ u / 2) ∧ n w + t ∉ A w.1) := by exact_mod_cast h6
      rw [← add_div, ← add_div, div_lt_iff₀ hHw] at h1
      have h9 : (ζ * H w - 1) / p ≤ L w / p := by gcongr; linarith [hL2 w]
      have h10 : (1 : ℝ) / p ≤ 1 := by
        rw [div_le_one hpR]; exact_mod_cast hp
      have h11 : α * L w ≤ α * (ζ * H w) := by have := R.hα; gcongr; exact hL1 w
      have h12 : ζ / p * H w ≤ (α * ζ + ε) * H w := by
        have : ζ / p * H w = (ζ * H w - 1) / p + 1 / p := by ring
        rw [this]; linarith
      exact le_of_mul_le_mul_right h12 hHw
    rw [div_le_iff₀ hpR] at key
    have h1 : (p : ℝ) = h * q := by simp only [p]; push_cast; ring
    have h2 : ζ * 1 ≤ ζ * (u * q) := by
      calc ζ * 1 ≤ α * ζ * p := by linarith
        _ = _ := by rw [h1]; simp only [u]; ring
    have := le_of_mul_le_mul_left h2 hζ
    linarith
  · push Not at hin
    have key : α * ζ ≤ 0 := by
      have e1 := ((D.inA (ρ / 2) (half_pos hρ)).sub hAw).add (hinv.const_mul α)
      rw [sub_zero, mul_zero, add_zero] at e1
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨w, h1, h2, h3, h4⟩ := ((e1.eventually_lt_const hε).and (hnear.and (hend.and
        S.pos))).exists
      have hHw : (0 : ℝ) < H w := Nat.cast_pos.2 h4
      have h5 : (Ico (a w) (a w + L w)).filter (fun t => n w + t ∈ A w.1)
          ⊆ (window (A w.1) (n w) (H w)).filter fun t =>
            ¬ (t % h = x ∧ ‖t • θ w - c‖ ≤ u / 2 + ρ / 2) := by
        intro t ht
        obtain ⟨g1, g2⟩ := mem_filter.1 ht
        have g3 := h3 t g1
        refine mem_filter.2 ⟨mem_window.2 ⟨g3.1, g2⟩, fun ⟨g4, g5⟩ => ?_⟩
        have hr := Nat.mod_lt t hp
        have g6 := h2 _ hr t rfl g3.2.1 g3.2.2
        have g7 := hin _ hr (by rw [Nat.mod_mod_of_dvd t (dvd_mul_right h q), g4])
        have g8 := hρ' _ hr
        rw [abs_of_nonneg (by linarith)] at g8
        have g9 : (t % p) • θ₀ - c + ((τ * (l / p) : ℝ) : 𝕋)
            = (t • θ w - c) - (t • θ w - ((t % p) • θ₀ + ((τ * (l / p) : ℝ) : 𝕋))) := by abel
        rw [g9] at g8
        have := norm_sub_le (t • θ w - c) (t • θ w - ((t % p) • θ₀ + ((τ * (l / p) : ℝ) : 𝕋)))
        linarith
      have h6 := card_le_card h5
      rw [hshift] at h6
      have h8 : (#(window (A w.1) (n w + a w) (L w)) : ℝ)
        ≤ #((window (A w.1) (n w) (H w)).filter fun t =>
            ¬ (t % h = x ∧ ‖t • θ w - c‖ ≤ u / 2 + ρ / 2)) := by exact_mod_cast h6
      rw [← sub_div, mul_div_assoc', ← add_div, div_lt_iff₀ hHw] at h1
      have h11 : α * (ζ * H w) ≤ α * (L w + 1) := by have := R.hα; gcongr; exact hL2 w
      have h12 : α * ζ * H w ≤ (0 + ε) * H w := by
        have := R.hα
        nlinarith
      exact le_of_mul_le_mul_right h12 hHw
    have := mul_pos R.hα hζ
    linarith

end AckelsbergRichterStability
