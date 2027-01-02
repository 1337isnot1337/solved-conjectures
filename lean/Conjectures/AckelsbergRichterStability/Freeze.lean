import Conjectures.AckelsbergRichterStability.Gap

/-!
# Freezing the frequency

In each row the frequencies converge.  The limit describes the whole sets of the row, and a set of
positive density cannot follow a rational limit.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology

local notation "𝕋" => UnitAddCircle

/-- A set of positive density has elements in long intervals of fixed shape. -/
theorem no_long_gap {ι : Type*} {F : Filter ι} [F.NeBot] {A : Set ℕ} {α p r : ℝ} (hα : 0 < α)
    (hd : HasDensity A α) (hp : 0 < p) (hpr : p < r) {e : ι → ℝ} (he : Tendsto e F (𝓝 0))
    (hpos : ∀ᶠ s in F, 0 < e s) (h : ∀ᶠ s in F, ∀ a ∈ A, p ≤ a * e s → a * e s ≤ r → False) :
    False := by
  classical
  have hinv : Tendsto (fun s => (e s)⁻¹) F atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨he, hpos⟩)
  have key : ∀ c > 0, Tendsto (fun s => (cnt A ⌊c * (e s)⁻¹⌋₊ : ℝ) * e s) F (𝓝 (α * c)) := by
    intro c hc
    have h1 : Tendsto (fun s => c * (e s)⁻¹) F atTop := hinv.const_mul_atTop hc
    have h2 := hd.comp (tendsto_nat_floor_atTop.comp h1)
    have h3 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp h1
    have h4 := (h2.mul h3).mul_const c
    rw [mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [hpos] with s hs
    simp only [Function.comp_apply]
    rw [cnt_eq_dens]
    field_simp
  have hr := hp.trans hpr
  have h1 := key p hp
  have h2 := key r hr
  have h3 : α * r = α * p := by
    refine tendsto_nhds_unique (h2.congr' ?_) h1
    filter_upwards [hpos, h] with s hs h'
    congr 2
    refine le_antisymm (card_le_card fun a ha => ?_) (cnt_mono_right A (Nat.floor_le_floor ?_))
    · obtain ⟨b1, b2⟩ := mem_filter.1 ha
      obtain ⟨b3, b4⟩ := mem_Icc.1 b1
      refine mem_filter.2 ⟨mem_Icc.2 ⟨b3, ?_⟩, b2⟩
      rw [Nat.le_floor_iff (by positivity)] at b4 ⊢
      rw [← div_eq_mul_inv, le_div_iff₀ hs] at b4 ⊢
      by_contra hcon
      exact h' a b2 (not_le.1 hcon).le b4
    · have := inv_pos.2 hs
      gcongr
  have := mul_lt_mul_of_pos_left hpr hα
  linarith

/-- A set of positive density that follows convergent frequencies inside a class and inside a
sufficiently short arc forces the limit to have infinite order. -/
theorem not_rational {A : Set ℕ} {α ρ : ℝ} (hα : 0 < α) (hd : HasDensity A α) {L : ℕ → ℕ}
    {θ : ℕ → 𝕋} {θ₀ d : 𝕋} {h r q : ℕ} (hh : 0 < h) (hq : 0 < q) (hqh : q • (h • θ₀) = 0)
    (hθ : Tendsto θ nu (𝓝 θ₀))
    (hA : ∀ᶠ s in (nu : Filter ℕ), ∀ a ∈ pre A (L s), a % h = r ∧ ‖a • θ s - d‖ ≤ ρ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / (2 * q))
    (hfast : ∀ᶠ s in (nu : Filter ℕ), (3 * h : ℝ) ≤ L s * ‖(q * h) • θ s‖) : False := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hh' : (0 : ℝ) < h := Nat.cast_pos.2 hh
  set ξ := (1 / (2 * q) - ρ) / 2 with hξdef
  have hξ : 0 < ξ := half_pos (sub_pos.2 hρ)
  have hqξ : q * ξ ≤ 1 / 4 := by
    have h1 : (q : ℝ) * (1 / (2 * q)) = 1 / 2 := by field_simp
    have h2 : (q : ℝ) * ξ = (q * (1 / (2 * q)) - q * ρ) / 2 := by rw [hξdef]; ring
    have := mul_nonneg hq'.le hρ0
    rw [h2, h1]; linarith
  choose e he1 he2 _ using fun s => exists_lift (θ s - θ₀)
  have he0 : Tendsto (fun s => |e s|) nu (𝓝 0) := by
    have := (hθ.sub_const θ₀).norm
    rw [sub_self, norm_zero] at this
    exact this.congr fun s => (he2 s).symm
  have hlarge : ∀ᶠ s in (nu : Filter ℕ), 3 ≤ q * (L s * |e s|) := by
    filter_upwards [hfast] with s hs
    have h1 : (q * h) • θ s = (q * h) • (θ s - θ₀) := by
      rw [nsmul_sub, mul_nsmul' θ₀ q h, hqh, sub_zero]
    have h2 : ‖(q * h) • θ s‖ ≤ (q * h) * |e s| := by
      rw [h1, he2]
      refine (norm_nsmul_le).trans_eq ?_
      push_cast; ring
    have h3 : (3 : ℝ) * h ≤ q * (L s * |e s|) * h := by
      refine hs.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq ?_)
      ring
    exact le_of_mul_le_mul_right h3 hh'
  have hepos : ∀ᶠ s in (nu : Filter ℕ), 0 < |e s| := by
    filter_upwards [hlarge] with s hs
    refine lt_of_le_of_ne (abs_nonneg _) fun h0 => ?_
    rw [← h0, mul_zero, mul_zero] at hs
    norm_num at hs
  obtain ⟨σ, hσ, hσe⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ s in (nu : Filter ℕ),
      e s = σ * |e s| := by
    have h1 : ∀ᶠ s in (nu : Filter ℕ), e s = |e s| ∨ e s = -|e s| :=
      Eventually.of_forall fun s => eq_or_eq_neg_of_abs_eq rfl
    rcases Ultrafilter.eventually_or.1 h1 with h2 | h2
    · exact ⟨1, .inl rfl, h2.mono fun s hs => by simpa using hs⟩
    · exact ⟨-1, .inr rfl, h2.mono fun s hs => by simpa using hs⟩
  have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ3 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨t, ht1, -, ht2⟩ := exists_lift (q • (d - r • θ₀) + ((1 / 2 : ℝ) : 𝕋))
  have hσt : |(σ : ℝ) * t| ≤ 1 / 2 := by rw [abs_mul, hσ3, one_mul]; exact ht2
  obtain ⟨hσt1, hσt2⟩ := abs_le.1 hσt
  set P := ((σ : ℝ) * t + 1) / q with hP
  have hqP : q * P = σ * t + 1 := by rw [hP]; field_simp
  have hξP : ξ < P := by
    have h1 : q * ξ < q * P := by rw [hqP]; linarith
    exact lt_of_mul_lt_mul_left h1 hq'.le
  refine no_long_gap hα hd (p := P - ξ) (r := P + ξ) (by linarith) (by linarith) he0 hepos ?_
  filter_upwards [hA, hlarge, hepos, hσe] with s a1 a2 a3 a4 a ha b1 b2
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [Nat.cast_zero, zero_mul] at b1; linarith
    · exact h
  have haL : a ≤ L s := by
    have h1 : q * (a * |e s|) ≤ q * (L s * |e s|) := by
      refine le_trans ?_ a2
      have := mul_le_mul_of_nonneg_left b2 hq'.le
      rw [mul_add, hqP] at this
      linarith
    have h2 := le_of_mul_le_mul_left h1 hq'
    exact_mod_cast le_of_mul_le_mul_right h2 a3
  obtain ⟨c1, c2⟩ := a1 a (mem_pre.2 ⟨⟨hapos, haL⟩, ha⟩)
  set ζ : ℝ := q * (σ * (a * |e s| - P))
  have hζ : |ζ| ≤ q * ξ := by
    have h1 : |a * |e s| - P| ≤ ξ := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [ζ]
    rw [abs_mul, abs_mul, hσ3, one_mul, abs_of_pos hq']
    gcongr
  have hreal : q * (a * e s) = ζ + t + σ := by
    have h1 : (q : ℝ) * (a * e s) = q * (σ * (a * |e s|)) := by
      conv_lhs => rw [a4]
      ring
    have h2 : (q : ℝ) * (σ * P) = t + σ := by
      calc (q : ℝ) * (σ * P) = σ * (q * P) := by ring
        _ = σ * σ * t + σ := by rw [hqP]; ring
        _ = _ := by rw [hσ2, one_mul]
    rw [h1]
    have h3 : ζ = q * (σ * (a * |e s|)) - q * (σ * P) := by simp only [ζ]; ring
    rw [h3, h2]; ring
  have hphase : q • (a • θ s - d) = ((1 / 2 : ℝ) : 𝕋) + ((ζ : ℝ) : 𝕋) := by
    have h1 : a • θ s = r • θ₀ + (a / h) • (h • θ₀) + ((a * e s : ℝ) : 𝕋) := by
      have h2 : a • θ₀ = r • θ₀ + (a / h) • (h • θ₀) := by
        conv_lhs => rw [← Nat.mod_add_div a h, c1, add_nsmul, mul_comm, mul_nsmul']
      rw [← h2, ← nsmul_eq_mul, AddCircle.coe_nsmul, he1, ← nsmul_add, add_sub_cancel]
    have h3 : q • ((a * e s : ℝ) : 𝕋) = ((ζ : ℝ) : 𝕋) + (t : 𝕋) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, hreal, AddCircle.coe_add, AddCircle.coe_add]
      have : ((σ : ℝ) : 𝕋) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨σ, by simp⟩
      rw [this, add_zero]
    have h4 : q • ((a / h) • (h • θ₀)) = 0 := by rw [nsmul_left_comm, hqh, nsmul_zero]
    have h5 : ((1 / 2 : ℝ) : 𝕋) + ((1 / 2 : ℝ) : 𝕋) = 0 := by
      rw [← AddCircle.coe_add]; norm_num
    rw [h1, nsmul_sub, nsmul_add, nsmul_add, h4, h3, ht1, nsmul_sub]
    have h6 : q • r • θ₀ + 0 + ((ζ : ℝ) : 𝕋) + (q • d - q • r • θ₀ + ((1 / 2 : ℝ) : 𝕋)) - q • d
      = ((1 / 2 : ℝ) : 𝕋) + ((ζ : ℝ) : 𝕋) := by abel
    rw [← h6]; abel
  have h1 : ‖((1 / 2 : ℝ) : 𝕋)‖ = 1 / 2 := by
    rw [norm_coe_of_le (abs_of_pos (by norm_num)).le, abs_of_pos (by norm_num)]
  have h2 : 1 / 2 - q * ξ ≤ ‖q • (a • θ s - d)‖ := by
    rw [hphase]
    have := norm_sub_norm_le ((1 / 2 : ℝ) : 𝕋) (-((ζ : ℝ) : 𝕋))
    rw [norm_neg, sub_neg_eq_add, h1] at this
    linarith [norm_coe_le ζ]
  have h3 : ‖q • (a • θ s - d)‖ ≤ q * ρ := norm_nsmul_le.trans (by gcongr)
  have h4 : (q : ℝ) * ξ = (1 / 2 - q * ρ) / 2 := by rw [hξdef]; field_simp
  have h5 : 0 < (q : ℝ) * ξ := mul_pos hq' hξ
  linarith

variable {α β : ℝ} {A B : ℕ → Set ℕ} {N H n : ℕ × ℕ → ℕ} {wit : ℕ → ℕ}
  {bad : ℕ × ℕ → Finset ℕ} {h x y : ℕ} {θ : ℕ × ℕ → 𝕋} {c e : 𝕋}

/-- **The structure in a late row.** -/
theorem Arcs.frozen (D : Arcs α β A B H n h x y θ c e) (B0 : Base α β A B N H n h x y)
    (S : Scale α β A B N H wit bad) (R : Rows α β A B N) (hv : 0 < h * β - h + 1) :
    ∃ r₀ < h, ∃ d : 𝕋, ∀ η > 0, ∀ᶠ i in (nu : Filter ℕ), ∃ θ₀ : 𝕋, ¬ IsOfFinAddOrder θ₀ ∧
      (∀ a ∈ A i, a % h = r₀ ∧ ‖a • θ₀ - d‖ ≤ h * α / 2 + η) ∧
      ∀ b ∈ B i, b % h = y → ‖b • θ₀ - e‖ ≤ (h * β - h + 1) / 2 + η := by
  obtain ⟨L, P⟩ := D.exists_prefix B0 S R
  obtain ⟨r₀, hr₀, d, hpre⟩ := D.prefixes B0 S R P hv
  refine ⟨r₀, hr₀, d, ?_⟩
  have hh : 0 < h := by omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  set u := (h : ℝ) * α
  set v := (h : ℝ) * β - h + 1
  have hu : 0 < u := mul_pos hhR R.hα
  set w₀ := 1 - u - v with hw₀
  have hw : 0 < w₀ := by
    have : w₀ = h * (1 - (α + β)) := by simp only [hw₀, u, v]; ring
    rw [this]; exact mul_pos hhR (sub_pos.2 R.hσ)
  choose θ₀ hθ₀ using fun i => exists_lim nu fun s => θ (i, s)
  have hcont : ∀ η > 0, ∀ᶠ i in (nu : Filter ℕ),
      (∀ a ∈ A i, a % h = r₀ ∧ ‖a • θ₀ i - d‖ ≤ u / 2 + η) ∧
      ∀ b ∈ B i, b % h = y → ‖b • θ₀ i - e‖ ≤ v / 2 + η := by
    intro η hη
    filter_upwards [eventually_bilim.1 (hpre η hη)] with i hi
    have hlim : ∀ (a : ℕ) (d : 𝕋), Tendsto (fun s => ‖a • θ (i, s) - d‖) nu
        (𝓝 ‖a • θ₀ i - d‖) := fun a d =>
      ((((continuous_nsmul a).tendsto (θ₀ i)).comp (hθ₀ i)).sub_const d).norm
    refine ⟨fun a ha => ?_, fun b hb hby => ?_⟩
    · have hmem : ∀ᶠ s in (nu : Filter ℕ), a ∈ pre (A i) (L (i, s)) := by
        filter_upwards [(P.row i).eventually_ge_atTop a] with s hs
        exact mem_pre.2 ⟨⟨Nat.one_le_iff_ne_zero.2 fun h => R.posA i (h ▸ ha), hs⟩, ha⟩
      have h1 := hi.and hmem
      obtain ⟨s, h2, h3⟩ := h1.exists
      refine ⟨(h2.1 a h3).1, le_of_tendsto (hlim a d) ?_⟩
      filter_upwards [h1] with s hs using (hs.1.1 a hs.2).2
    · have hmem : ∀ᶠ s in (nu : Filter ℕ), b ∈ pre (B i) (L (i, s)) := by
        filter_upwards [(P.row i).eventually_ge_atTop b] with s hs
        exact mem_pre.2 ⟨⟨Nat.one_le_iff_ne_zero.2 fun h => R.posB i (h ▸ hb), hs⟩, hb⟩
      refine le_of_tendsto (hlim b e) ?_
      filter_upwards [hi, hmem] with s h1 h2 using h1.2 b h2 hby
  have hirr : ∀ᶠ i in (nu : Filter ℕ), ¬ IsOfFinAddOrder (θ₀ i) := by
    have hfast := eventually_forall_lt (W := (bilim : Filter (ℕ × ℕ)))
      (p := fun w k => 0 < k → (3 * h : ℝ) ≤ L w * ‖(k * h) • θ w‖) (⌈1 / u⌉₊ + 1) fun k _ => by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact Eventually.of_forall fun w h => by omega
        · exact ((P.fast k h0).eventually_ge_atTop _).mono fun w hw _ => hw
    have hη : 0 < w₀ / 8 := by positivity
    filter_upwards [hcont _ hη, eventually_bilim.1 (hpre _ hη), eventually_bilim.1 hfast]
      with i h1 h2 h3 hfin
    have hfin' : IsOfFinAddOrder (h • θ₀ i) := hfin.nsmul
    set q := addOrderOf (h • θ₀ i) with hqdef
    have hq : 0 < q := hfin'.addOrderOf_pos
    have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
    have h4 : 1 - 1 / (q : ℝ) ≤ 2 * (v / 2 + w₀ / 8) := by
      refine coset_arc (g := h • θ₀ i) (p := y • θ₀ i) (e := e) hq rfl fun j hj => ?_
      obtain ⟨b, hb, hb'⟩ := R.meets i (h * q) (Nat.mul_pos hh hq) (y + h * j)
      have h5 : b % h = y := by
        have := hb'.of_dvd (dvd_mul_right h q)
        rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt B0.hy] at this
        exact this
      have h6 : y • θ₀ i + j • (h • θ₀ i) = b • θ₀ i := by
        rw [← mul_nsmul', ← add_nsmul, mul_comm j h]
        have h7 : addOrderOf (θ₀ i) ∣ h * q := by
          rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_comm, mul_nsmul']
          exact addOrderOf_nsmul_eq_zero _
        exact (nsmul_eq_nsmul_iff_modEq.2 (hb'.of_dvd h7)).symm
      rw [h6]
      exact h1.2 b hb h5
    have h5 : u + 3 / 4 * w₀ ≤ 1 / q := by linarith
    have h6 : q < ⌈1 / u⌉₊ + 1 := by
      have : (q : ℝ) ≤ 1 / u := by
        rw [le_div_iff₀ hu, mul_comm, ← le_div_iff₀ hq']; linarith
      have := this.trans (Nat.le_ceil _)
      exact Nat.lt_succ_of_le (by exact_mod_cast this)
    refine not_rational (ρ := u / 2 + w₀ / 8) R.hα (R.densA i) hh hq
      (addOrderOf_nsmul_eq_zero _) (hθ₀ i) (h2.mono fun s hs => hs.1) (by positivity) ?_
      (h3.mono fun s hs => hs q h6 hq)
    have : 1 / (2 * (q : ℝ)) = 1 / q / 2 := by field_simp
    rw [this]; linarith
  intro η hη
  filter_upwards [hcont η hη, hirr] with i h1 h2 using ⟨θ₀ i, h2, h1⟩

end AckelsbergRichterStability
