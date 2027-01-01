import Conjectures.PartialCubeProfiles.BoxPath

/-! # The law of the cells

With probability at least `1 - exp (-Q r ^ (d - 2))`, for every length of the walk the trace of a pattern
in the cells of side `δ r` is given by the occupation of the cells. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ} {w : Site d → ℝ} {K : Finset (Site d)}

/-- The total discrepancy of a family of cells after `N` steps. -/
noncomputable def disc [NeZero d] (w : Site d → ℝ) (K : Finset (Site d)) (s : ℝ) (B : Finset (Site d))
    (x : Site d) (ω : Steps d) (N : ℕ) : ℝ :=
  ∑ β ∈ B, |∑ z ∈ cell s β, prodW w x ω N z -
    cnt s β * Real.exp (-(capW w K * (vis s x ω N β / cnt s β)))|

lemma abs_exp_neg_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |Real.exp (-p) - Real.exp (-q)| ≤ |p - q| := by
  have aux : ∀ p q : ℝ, 0 ≤ p → p ≤ q → |Real.exp (-p) - Real.exp (-q)| ≤ |p - q| := fun p q hp hpq => by
    have g1 : Real.exp (-q) ≤ Real.exp (-p) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (sub_nonneg.2 g1), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hpq)]
    have g2 : Real.exp (-q) = Real.exp (-p) * Real.exp (p - q) := by rw [← Real.exp_add]; ring_nf
    have g3 := Real.add_one_le_exp (p - q)
    have g4 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have g5 := Real.exp_pos (-p)
    rw [g2]; nlinarith
  rcases le_total p q with h3 | h3
  · exact aux p q hp h3
  · rw [abs_sub_comm, abs_sub_comm p q]; exact aux q p hq h3

/-- The discrepancy changes little within a piece. -/
lemma IsPat.disc_add [NeZero d] (h : IsPat w K) {s : ℝ} (hs : 2 ≤ s) (B : Finset (Site d)) (x : Site d)
    (ω : Steps d) (a b : ℕ) :
    disc w K s B x ω (a + b) ≤ disc w K s B x ω a + (K.card + capW w K) * b := by
  have hs0 : 0 < s := by linarith
  have hc0 := h.capW_nonneg
  let y := x + pos ω a
  let ω' := shift a ω
  have h1 : ∀ β ∈ B, |∑ z ∈ cell s β, prodW w x ω (a + b) z -
      cnt s β * Real.exp (-(capW w K * (vis s x ω (a + b) β / cnt s β)))| ≤
      |∑ z ∈ cell s β, prodW w x ω a z - cnt s β * Real.exp (-(capW w K * (vis s x ω a β / cnt s β)))| +
      (∑ z ∈ cell s β, (1 - prodW w y ω' b z) + capW w K * vis s y ω' b β) := fun β _ => by
    have hcp := cnt_pos hs β
    set p := ∑ z ∈ cell s β, prodW w x ω (a + b) z
    set p' := ∑ z ∈ cell s β, prodW w x ω a z
    set q := Real.exp (-(capW w K * (vis s x ω (a + b) β / cnt s β)))
    set q' := Real.exp (-(capW w K * (vis s x ω a β / cnt s β)))
    have a1 : |p - p'| ≤ ∑ z ∈ cell s β, (1 - prodW w y ω' b z) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [prodW_add]
      have b1 := h.prodW_nonneg x ω a z
      have b2 := h.prodW_le_one x ω a z
      have b3 : 0 ≤ 1 - prodW w y ω' b z := sub_nonneg.2 (h.prodW_le_one _ _ _ _)
      rw [show prodW w x ω a z * prodW w (x + pos ω a) (shift a ω) b z - prodW w x ω a z =
        -(prodW w x ω a z * (1 - prodW w y ω' b z)) by simp only [y, ω']; ring, abs_neg,
        abs_of_nonneg (mul_nonneg b1 b3)]
      exact mul_le_of_le_one_left b3 b2
    have a2 : |cnt s β * q - cnt s β * q'| ≤ capW w K * vis s y ω' b β := by
      rw [← mul_sub, abs_mul, abs_of_pos hcp]
      have b1 : ∀ N, 0 ≤ capW w K * (vis s x ω N β / cnt s β) := fun N =>
        mul_nonneg hc0 (div_nonneg (vis_nonneg _ _ _ _ _) hcp.le)
      refine (mul_le_mul_of_nonneg_left (abs_exp_neg_sub (b1 _) (b1 _)) hcp.le).trans (le_of_eq ?_)
      rw [vis_add, show capW w K * ((vis s x ω a β + vis s (x + pos ω a) (shift a ω) b β) / cnt s β) -
        capW w K * (vis s x ω a β / cnt s β) = capW w K * vis s y ω' b β / cnt s β by
          simp only [y, ω']; ring, abs_of_nonneg (div_nonneg (mul_nonneg hc0 (vis_nonneg _ _ _ _ _)) hcp.le)]
      field_simp
    have a3 : p - cnt s β * q = (p' - cnt s β * q') + ((p - p') - (cnt s β * q - cnt s β * q')) := by ring
    rw [a3]
    exact (abs_add_le _ _).trans (add_le_add_right ((abs_sub _ _).trans (add_le_add a1 a2)) _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, add_mul,
    sum_cells hs0 B fun _ z => 1 - prodW w y ω' b z]
  exact add_le_add_right (add_le_add (h.trace_le _ _ _ _)
    (mul_le_mul_of_nonneg_left (sum_vis_le _ _ _ _ _) hc0)) _

lemma mem_cell_bounds {s : ℝ} (hs : 0 < s) {z : Site d} {H r δ : ℝ} (hsr : s = δ * r) (hr : 0 < r)
    (hδ1 : δ ≤ 1) (h : ∀ i, |((bx s z) i : ℝ)| * δ ≤ H) (i : Fin d) : |(z i : ℝ)| ≤ (H + 1) * r := by
  have h1 := Int.floor_le ((z i : ℝ) / s)
  have h2 := Int.lt_floor_add_one ((z i : ℝ) / s)
  have h3 := h i
  simp only [bx] at h3
  rw [le_div_iff₀ hs] at h1
  rw [div_lt_iff₀ hs] at h2
  set f := (⌊(z i : ℝ) / s⌋ : ℝ)
  have h4 : |f| * s ≤ H * r := by rw [hsr, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 hr.le
  have h5 : s ≤ r := by rw [hsr]; nlinarith
  have h6 : |f * s| = |f| * s := by rw [abs_mul, abs_of_pos hs]
  have h7 := abs_le.1 (h6.le.trans h4)
  rw [abs_le]; constructor <;> nlinarith

lemma sq_le_of_abs {z : Site d} {a : ℝ} (h : ∀ i, |(z i : ℝ)| ≤ a) : sq z ≤ d * a ^ 2 := by
  refine (Finset.sum_le_sum (g := fun _ => a ^ 2) fun i _ => ?_).trans (by simp)
  exact sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2

lemma card_le_of_abs {S : Finset (Site d)} {a : ℝ} (ha : 1 ≤ a) (h : ∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ a) :
    (S.card : ℝ) ≤ (4 * a) ^ d := by
  classical
  let n := ⌊a⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le (by linarith)
  have hS : S ⊆ Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n := fun z hz => by
    rw [Fintype.mem_piFinset]; intro i
    rw [Finset.mem_Icc, ← abs_le]
    have h1 := h z hz i
    have h2 : ((z i).natAbs : ℝ) ≤ a := by rw [Nat.cast_natAbs, Int.cast_abs]; exact h1
    have h3 : (z i).natAbs ≤ n := Nat.le_floor h2
    rw [Int.abs_eq_natAbs]; exact_mod_cast h3
  have h1 := Finset.card_le_card hS
  rw [Fintype.card_piFinset] at h1
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h2] at h1
  calc (S.card : ℝ) ≤ ((2 * n + 1) ^ d : ℕ) := by exact_mod_cast h1
    _ = (2 * (n : ℝ) + 1) ^ d := by push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) d

lemma sum_cnt {s : ℝ} (hs : 0 < s) (B : Finset (Site d)) : ∑ β ∈ B, cnt s β = ((reg s B).card : ℝ) := by
  have := sum_cells hs B fun _ _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact this

set_option maxHeartbeats 400000 in
/-- **The law of the cells.** -/
theorem IsPat.box_law [NeZero d] (h : IsPat w K) (hd : 3 ≤ d) {H lam Q : ℝ} (hH : 0 < H) (hlam : 0 < lam)
    (hQ : 0 < Q) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ B : Finset (Site d),
      (∀ β ∈ B, ∀ i, |(β i : ℝ)| * δ ≤ H) → ∀ᶠ r : ℝ in atTop, ∀ x : Site d,
        Pr {ω | ∃ N : ℕ, lam * r ^ d < disc w K (δ * r) B x ω N} ≤ Real.exp (-(Q * r ^ (d - 2))) := by
  have hc0 := h.capW_nonneg
  have hd0 := d_pos (d := d)
  set c := capW w K with hc
  set k := (K.card : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set Q' := Q + 1 with hQ'
  have hQ0 : 0 < Q' := by positivity
  set R := 2 * d * (H + 1) with hR
  have hR0 : 0 ≤ R := by positivity
  set h0 := hitC d R with hh0
  have hh : 0 < h0 := hitC_pos R
  set c₁ := (1 + (2 * (R + 1)) ^ 2) ^ (-(5 / 4) : ℝ) with hc₁
  have hc1 : 0 < c₁ := by positivity
  -- the level at which the exponent is stopped
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ (4 * (H + 1)) ^ d * Real.exp (-(T - 1)) ≤ lam / 8 := by
    have h1 : Tendsto (fun T : ℝ => (4 * (H + 1)) ^ d * Real.exp (-(T - 1))) atTop (𝓝 ((4 * (H + 1)) ^ d * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).const_mul _
    rw [mul_zero] at h1
    obtain ⟨T, h2, h3⟩ := ((h1.eventually_le_const (by positivity : 0 < lam / 8)).and (eventually_ge_atTop 0)).exists
    exact ⟨T, h3, h2⟩
  set η := lam / (8 * (Real.exp T * (2 * (1920 * Q')))) with hη
  have hη0 : 0 < η := by positivity
  set A := 16 * Q' * (1 + c) / lam with hA
  have hA0 : 0 < A := by positivity
  set E := Real.exp T * (k + 1) with hE
  have hE0 : 0 < E := by positivity
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * A * E * ε ≤ 1 ∧
      A * E ^ 2 * ε * h0 * (1920 * Q') * (1 + c) ≤ lam / 16 ∧ (k + c) * (1024 * d ^ 3 * ε ^ 2) ≤ η := by
    have t0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have t1 : Tendsto (fun ε : ℝ => 2 * A * E * ε) (𝓝[>] 0) (𝓝 0) := by simpa using t0.const_mul (2 * A * E)
    have t2 : Tendsto (fun ε : ℝ => A * E ^ 2 * ε * h0 * (1920 * Q') * (1 + c)) (𝓝[>] 0) (𝓝 0) := by
      have := t0.const_mul (A * E ^ 2 * h0 * (1920 * Q') * (1 + c))
      rw [mul_zero] at this; exact this.congr fun ε => by ring
    have t3 : Tendsto (fun ε : ℝ => (k + c) * (1024 * d ^ 3 * ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have := (t0.pow 2).const_mul ((k + c) * (1024 * (d : ℝ) ^ 3))
      rw [zero_pow two_ne_zero, mul_zero] at this; exact this.congr fun ε => by ring
    obtain ⟨ε, h1, h2, h3, h4, h5⟩ := (((eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0)).and
      ((t0.eventually_le_const one_pos).and ((t1.eventually_le_const one_pos).and
      ((t2.eventually_le_const (by positivity : 0 < lam / 16)).and (t3.eventually_le_const hη0))))).exists
    exact ⟨ε, h1, h2, h3, h4, h5⟩
  set κ := η * c₁ / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨ℓ₀, hℓ₀1, hℓ₀⟩ := h.errB_near hκ0
  set S₀ : ℝ := c * (8 ^ d * (12 * d ^ 2)) with hS₀
  have hS0 : 0 ≤ S₀ := by positivity
  refine ⟨min 1 (κ * √(ε / 2) / (S₀ + 1)), by positivity, fun δ hδ hδ0 B hB => ?_⟩
  have hδ1 : δ ≤ 1 := hδ0.trans (min_le_left _ _)
  have hδ2 : S₀ * δ ≤ κ * √(ε / 2) := by
    have h1 := hδ0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith
  -- conditions on the scale
  have hdp : ∃ e : ℕ, d = e + 3 := ⟨d - 3, by omega⟩
  have tr : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have g1 : ∀ᶠ r : ℝ in atTop, 2 ≤ δ * r := (tr.const_mul_atTop hδ).eventually_ge_atTop 2
  have g2 : ∀ᶠ r : ℝ in atTop, 2 * ((ℓ₀ : ℝ) + 2) ≤ ε * r ^ 2 :=
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hε).eventually_ge_atTop _
  have g3 : ∀ᶠ r : ℝ in atTop, ∑ u ∈ K, sq u ≤ r ^ 2 :=
    (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop _
  have g4 : ∀ᶠ r : ℝ in atTop, (c + c ^ 2 * h0 / η) * (2 / δ) ^ d ≤ r := tr.eventually_ge_atTop _
  have g5 : ∀ᶠ r : ℝ in atTop, (k + c) * 4 / lam ≤ r := tr.eventually_ge_atTop _
  have g6 : ∀ᶠ r : ℝ in atTop, (2 + 2 * 2 ^ B.card : ℝ) ≤ r := tr.eventually_ge_atTop _
  filter_upwards [g1, g2, g3, g4, g5, g6, eventually_ge_atTop 20000] with r g1 g2 g3 g4 g5 g6 hr x
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  set s := δ * r with hs
  have hs0 : 0 < s := by linarith
  set ℓ := ⌊ε * r ^ 2⌋₊ with hℓ
  have hℓle : (ℓ : ℝ) ≤ ε * r ^ 2 := Nat.floor_le (by positivity)
  have hℓge : ε * r ^ 2 / 2 ≤ ℓ := by
    have := Nat.lt_floor_add_one (ε * r ^ 2)
    have h3 : (0 : ℝ) ≤ ℓ₀ := Nat.cast_nonneg _
    linarith
  have hℓℓ : ℓ₀ ≤ ℓ := by
    have : (ℓ₀ : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hℓ1 : 1 ≤ ℓ := hℓ₀1.trans hℓℓ
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hℓr : (ℓ : ℝ) ≤ r ^ 2 := hℓle.trans (mul_le_of_le_one_left (sq_nonneg r) hε1)
  have hrd : r ^ d = r ^ 2 * r ^ (d - 2) := by rw [← pow_add]; congr 1; omega
  have hr3 : r ^ 2 * r ≤ r ^ d := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hr1 (by omega)
  have hbd : ∀ z, bx s z ∈ B → ∀ i, |(z i : ℝ)| ≤ (H + 1) * r := fun z hz =>
    mem_cell_bounds hs0 hs hr0 hδ1 (hB _ hz)
  have hcov : Cov r R s B K := fun z hz => by
    have h1 := sq_le_of_abs (hbd z hz)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have h2 : (4 : ℝ) * (d * ((H + 1) * r) ^ 2) ≤ (R * r) ^ 2 := by
      rw [hR, show (2 * (d : ℝ) * (H + 1) * r) ^ 2 = d * (4 * (d * ((H + 1) * r) ^ 2)) by ring]
      exact le_mul_of_one_le_left (by positivity) hd1
    have h3 : 0 ≤ (d : ℝ) * ((H + 1) * r) ^ 2 := by positivity
    refine ⟨by linarith, fun u hu => ?_⟩
    have h4 : sq u ≤ r ^ 2 := (Finset.single_le_sum (f := sq) (fun v _ => sq_nonneg' v) hu).trans g3
    have h5 : r ^ 2 ≤ d * ((H + 1) * r) ^ 2 := by
      have h6 : r ^ 2 ≤ ((H + 1) * r) ^ 2 :=
        pow_le_pow_left₀ hr0.le (le_mul_of_one_le_left hr0.le (le_add_of_nonneg_left hH.le)) 2
      exact h6.trans (le_mul_of_one_le_left (by positivity) hd1)
    have := sq_add_le z u
    linarith
  have hcnt : ∑ β ∈ B, cnt s β ≤ (4 * (H + 1)) ^ d * r ^ d := by
    have h1 : 1 ≤ (H + 1) * r := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hH.le) hr1
    rw [sum_cnt hs0, ← mul_pow, mul_assoc]
    exact card_le_of_abs h1 fun z hz => hbd z ((mem_reg hs0).1 hz)
  -- the cells are large compared with a piece
  have hcell : (c + c ^ 2 * h0 / η) * (ℓ / (s / 2) ^ d) ≤ 1 := by
    have h1 : (s / 2) ^ d = r ^ d / (2 / δ) ^ d := by rw [hs, ← div_pow]; congr 1; field_simp
    have h2 : 0 < (2 / δ) ^ d := by positivity
    rw [h1]
    have h3 : (ℓ : ℝ) / (r ^ d / (2 / δ) ^ d) ≤ (2 / δ) ^ d / r := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hr0]
      calc (ℓ : ℝ) * (2 / δ) ^ d * r ≤ r ^ 2 * (2 / δ) ^ d * r := by gcongr
        _ = (2 / δ) ^ d * (r ^ 2 * r) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (c + c ^ 2 * h0 / η) * ((2 / δ) ^ d / r) := by gcongr
      _ = (c + c ^ 2 * h0 / η) * (2 / δ) ^ d / r := by ring
      _ ≤ 1 := (div_le_one hr0).2 g4
  set u₀ := (ℓ : ℝ) / (s / 2) ^ d with hu₀
  have hu0 : 0 ≤ u₀ := by positivity
  have hu : c * u₀ ≤ 1 := by
    have : 0 ≤ c ^ 2 * h0 / η * u₀ := by positivity
    linarith [add_mul c (c ^ 2 * h0 / η) u₀]
  have hu2 : c ^ 2 * h0 * u₀ ≤ η := by
    have h1 : c ^ 2 * h0 / η * u₀ ≤ 1 := by
      have : 0 ≤ c * u₀ := by positivity
      linarith [add_mul c (c ^ 2 * h0 / η) u₀]
    rw [div_mul_eq_mul_div, div_le_one hη0] at h1; exact h1
  have herr : ∀ (A : Site d → ℝ), (∀ z, 0 ≤ A z) → (∀ z, A z ≤ 1) → ∀ y : Site d,
      ∑ β ∈ B, errB w K s ℓ A y β ≤ η * ℓ * U r y := fun A hA0 hA1 y => by
    rcases le_total (sq y) ((2 * (R + 1) * r) ^ 2) with hy | hy
    · have h1 := hℓ₀ ℓ hℓℓ s g1 B A hA0 hA1 y
      have h2 : c₁ ≤ U r y := U_near hr0 hy
      have h3 : c * (8 ^ d * (12 * d ^ 2) * s * √ℓ) ≤ κ * ℓ := by
        have h4 : √(ε / 2) * r ≤ √ℓ := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
        calc _ = (S₀ * δ) * r * √ℓ := by rw [hS₀, hs]; ring
          _ ≤ (κ * √(ε / 2)) * r * √ℓ := by gcongr
          _ = κ * (√(ε / 2) * r) * √ℓ := by ring
          _ ≤ κ * √ℓ * √ℓ := by gcongr
          _ = κ * ℓ := by rw [mul_assoc, Real.mul_self_sqrt hℓ0.le]
      calc _ ≤ κ * ℓ + κ * ℓ := h1.trans (add_le_add_right h3 _)
        _ = η * ℓ * c₁ := by rw [hκ]; ring
        _ ≤ _ := by gcongr
    · have h1 := h.errB_far g1 hcov ℓ hA0 hA1 y
      have h2 := hit_far hr0 hR0 hε hℓ1 hℓle hy
      calc _ ≤ (k + c) * ℓ * (1024 * d ^ 3 * ε ^ 2 * U r y) := h1.trans (by gcongr)
        _ = ((k + c) * (1024 * d ^ 3 * ε ^ 2)) * ℓ * U r y := by ring
        _ ≤ _ := by have := (U_pos r y).le; gcongr
  have hsq : ∀ y : Site d, c * (ℓ * Pr (Hit r R ℓ y)) * (c * u₀) ≤ η * ℓ * U r y := fun y => by
    have h1 := hit_le hr0 hR0 hε hε1 hℓ1 hℓle y
    have hU := (U_pos r y).le
    calc _ ≤ c * (ℓ * (h0 * U r y)) * (c * u₀) := by gcongr
      _ = (c ^ 2 * h0 * u₀) * ℓ * U r y := by ring
      _ ≤ _ := by gcongr
  set t := Q' * r ^ (d - 2) with ht
  set X := 1920 * r ^ 2 * t with hX
  have hXr : X = 1920 * Q' * r ^ d := by rw [hX, ht, hrd]; ring
  set τ := A / r ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτb : 2 * τ * (Real.exp T * (K.card + 1) * ℓ) ≤ 1 := by
    calc 2 * τ * (Real.exp T * (K.card + 1) * ℓ) = 2 * τ * (E * ℓ) := by rw [hE]
      _ ≤ 2 * (A / r ^ 2) * (E * (ε * r ^ 2)) := by gcongr
      _ = 2 * A * E * ε := by field_simp
      _ ≤ 1 := hε2
  set n₁ := t / τ + τ * E ^ 2 * ℓ * h0 * X with hn₁
  have hn1 : n₁ * (1 + c) ≤ lam * r ^ d / 8 := by
    have h1 : t / τ * (1 + c) = lam * r ^ d / 16 := by
      rw [ht, hτ, hA, hrd]; field_simp
    have h2 : τ * E ^ 2 * ℓ * h0 * X * (1 + c) ≤ lam * r ^ d / 16 := by
      calc _ ≤ A / r ^ 2 * E ^ 2 * (ε * r ^ 2) * h0 * X * (1 + c) := by gcongr
        _ = (A * E ^ 2 * ε * h0 * (1920 * Q') * (1 + c)) * r ^ d := by rw [hXr]; field_simp
        _ ≤ lam / 16 * r ^ d := by gcongr
        _ = _ := by ring
    rw [hn₁, add_mul]; linarith
  have hn0 : 0 ≤ n₁ := by positivity
  have hprob := h.path_prob hd (T := T) (ε := ε) (τ := τ) (t := t) (s := s) (B := B) hr g1 hT0 hR0 hε hε1 hℓ1
    hℓle hcov hτ0 hτb x
  refine (Pr_mono ?_).trans (hprob.trans ?_)
  · rintro ω ⟨N, hN⟩
    by_contra hcon
    refine absurd hN (not_lt.2 ?_)
    simp only [mem_ofPred_eq, not_exists, not_not] at hcon
    obtain ⟨c1, c2, c3⟩ := hcon (N / ℓ)
    have h1 := h.path_bound g1 hT0 hcov hu x ω (N / ℓ) herr hsq c1 hη0.le c2 c3
    have h2 := h.disc_add g1 B x ω (N / ℓ * ℓ) (N % ℓ)
    rw [Nat.div_add_mod' N ℓ] at h2
    have h3 : ((N % ℓ : ℕ) : ℝ) ≤ r ^ 2 := by
      have : ((N % ℓ : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast (Nat.mod_lt N hℓ1).le
      linarith
    have h4 : (k + c) * ((N % ℓ : ℕ) : ℝ) ≤ lam * r ^ d / 4 := by
      rw [div_le_iff₀ hlam] at g5
      calc _ ≤ (k + c) * r ^ 2 := by gcongr
        _ ≤ (r * lam / 4) * r ^ 2 := by gcongr; linarith
        _ = lam * (r ^ 2 * r) / 4 := by ring
        _ ≤ _ := by gcongr
    have h5 : (∑ β ∈ B, cnt s β) * Real.exp (-(T - 1)) ≤ lam * r ^ d / 8 := by
      calc _ ≤ (4 * (H + 1)) ^ d * r ^ d * Real.exp (-(T - 1)) := by gcongr
        _ = ((4 * (H + 1)) ^ d * Real.exp (-(T - 1))) * r ^ d := by ring
        _ ≤ lam / 8 * r ^ d := by gcongr
        _ = _ := by ring
    have h6 : Real.exp T * (2 * η * X) = lam * r ^ d / 8 := by rw [hXr, hη]; field_simp
    have h7 : disc w K s B x ω (N / ℓ * ℓ) ≤ _ := h1
    have h8 : n₁ + c * n₁ ≤ lam * r ^ d / 8 := by linarith
    have h9 : 0 < lam * r ^ d := by positivity
    linarith
  · have h1 : t = Q * r ^ (d - 2) + r ^ (d - 2) := by rw [ht, hQ']; ring
    have h2 : r ≤ Real.exp (r ^ (d - 2)) := by
      have h3 : r ≤ r ^ (d - 2) := le_self_pow₀ hr1 (by omega)
      linarith [Real.add_one_le_exp (r ^ (d - 2))]
    calc _ ≤ Real.exp (r ^ (d - 2)) * Real.exp (-t) := by gcongr; linarith
      _ = _ := by rw [← Real.exp_add, h1]; ring_nf

end PartialCubeProfiles
