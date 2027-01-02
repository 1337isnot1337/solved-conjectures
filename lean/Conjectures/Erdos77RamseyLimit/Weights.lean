import Conjectures.Erdos77RamseyLimit.Balance

/-!
# Weighted statistics

For a graph of order `n` put `x = n / χ` and `y = ω`.  The file studies
`b_p = log n / (x ^ ((1 + p) / 2) * y ^ ((1 - p) / 2))`, the version `w_p` with `α` in place of
`x`, the limits `M_p`, and the extraction of an induced subgraph on which `w_p` is close to `b_p`.
It proves the growth bound `L ≥ m (m / M_p) ^ (1 / p)`.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

section Defs

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The average colour class size `n / χ` of a minimum proper colouring. -/
noncomputable def xG : ℝ := Fintype.card V / chi G

/-- The clique number as a real number. -/
noncomputable def yG : ℝ := G.cliqueNum

/-- The weighted statistic `b_p`. -/
noncomputable def bp (p : ℝ) : ℝ :=
  lg (Fintype.card V) / (xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2))

/-- The weighted statistic with the independence number in place of the average class size. -/
noncomputable def wp (p : ℝ) : ℝ :=
  lg (Fintype.card V) / ((G.indepNum : ℝ) ^ ((1 + p) / 2) * (G.cliqueNum : ℝ) ^ ((1 - p) / 2))

end Defs

/-- The largest value of `b_p` at order `n`. -/
noncomputable def bmax (p : ℝ) (n : ℕ) : ℝ := ⨆ G : SimpleGraph (Fin n), bp G p
/-- The largest value of `w_p` at order `n`. -/
noncomputable def wmax (p : ℝ) (n : ℕ) : ℝ := ⨆ G : SimpleGraph (Fin n), wp G p
/-- `M_p`, the upper limit of the largest values of `b_p`. -/
noncomputable def Mp (p : ℝ) : ℝ := limsup (bmax p) atTop

theorem bp_le_bmax {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) : bp G p ≤ bmax p n :=
  le_ciSup (f := fun G : SimpleGraph (Fin n) => bp G p) (Set.finite_range _).bddAbove G
theorem wp_le_wmax' {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) : wp G p ≤ wmax p n :=
  le_ciSup (f := fun G : SimpleGraph (Fin n) => wp G p) (Set.finite_range _).bddAbove G
theorem exists_bmax (p : ℝ) (n : ℕ) : ∃ G : SimpleGraph (Fin n), bp G p = bmax p n :=
  exists_eq_ciSup_of_finite
theorem exists_wmax (p : ℝ) (n : ℕ) : ∃ G : SimpleGraph (Fin n), wp G p = wmax p n :=
  exists_eq_ciSup_of_finite

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem x_iso {W : Type*} [Fintype W] {G' : SimpleGraph W} (e : G ≃g G') : xG G = xG G' := by
  rw [xG, xG, chi_iso e, Fintype.card_congr e.toEquiv]

theorem y_iso {W : Type*} [Fintype W] {G' : SimpleGraph W} (e : G ≃g G') : yG G = yG G' := by
  rw [yG, yG, clique_iso e]

theorem bp_iso {W : Type*} [Fintype W] {G' : SimpleGraph W} (e : G ≃g G') (p : ℝ) :
    bp G p = bp G' p := by
  rw [bp, bp, x_iso G e, y_iso G e, Fintype.card_congr e.toEquiv]

theorem wp_le_wmax (p : ℝ) : wp G p ≤ wmax p (Fintype.card V) := by
  obtain ⟨G', ⟨e⟩⟩ := exists_fin G _ rfl
  have : wp G p = wp G' p := by
    rw [wp, wp, indep_iso e, clique_iso e, Fintype.card_fin]
  rw [this]; exact wp_le_wmax' G' p

theorem bp_le_bmax_card (p : ℝ) : bp G p ≤ bmax p (Fintype.card V) := by
  obtain ⟨G', ⟨e⟩⟩ := exists_fin G _ rfl
  rw [bp_iso G e]; exact bp_le_bmax G' p

variable [Nonempty V]

theorem one_le_x : 1 ≤ xG G := by
  have h : (0 : ℝ) < chi G := by exact_mod_cast one_le_chi G
  rw [xG, one_le_div h]; exact_mod_cast chi_le_card G

theorem x_le_indep : xG G ≤ G.indepNum := by
  have h : (0 : ℝ) < chi G := by exact_mod_cast one_le_chi G
  rw [xG, div_le_iff₀ h, mul_comm]; exact_mod_cast card_le_chi_mul G

theorem one_le_y : 1 ≤ yG G := by unfold yG; exact_mod_cast one_le_clique G

theorem one_le_card : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos

theorem wp_le_bp {p : ℝ} (hp : -1 < p) : wp G p ≤ bp G p := by
  have h1 := one_le_x G
  have h2 := one_le_y G
  refine div_le_div_of_nonneg_left (lg_nonneg one_le_card) ?_ ?_
  · have : 0 < xG G := by linarith
    have : 0 < yG G := by linarith
    positivity
  · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [h2, show yG G = G.cliqueNum from rfl]) _)
    exact Real.rpow_le_rpow (by linarith) (x_le_indep G) (by linarith)

theorem wp_nonneg (p : ℝ) : 0 ≤ wp G p :=
  div_nonneg (lg_nonneg one_le_card) (by positivity)

theorem bp_zero : bp G 0 = lg (Fintype.card V) * √(((chi G : ℝ) / G.cliqueNum) / Fintype.card V) := by
  have h1 : (0 : ℝ) < chi G := by exact_mod_cast one_le_chi G
  have h2 : (0 : ℝ) < G.cliqueNum := by exact_mod_cast one_le_clique G
  have h3 : (1 : ℝ) ≤ Fintype.card V := one_le_card
  have h4 : 0 < xG G := by linarith [one_le_x G]
  rw [bp, add_zero, sub_zero, ← Real.mul_rpow h4.le (by unfold yG; positivity), ← Real.sqrt_eq_rpow,
    div_eq_mul_inv, ← Real.sqrt_inv, xG, yG]
  congr 2; field_simp

theorem wp_zero : wp G 0 = lg (Fintype.card V) / √((G.indepNum : ℝ) * G.cliqueNum) := by
  rw [wp, add_zero, sub_zero, ← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]

theorem wp_compl (p : ℝ) : wp Gᶜ p = wp G (-p) := by
  rw [wp, wp, SimpleGraph.indepNum_compl, SimpleGraph.cliqueNum_compl, mul_comm]
  congr 3; ring

end Basic

theorem bmax_zero {n : ℕ} (hn : 1 ≤ n) : bmax 0 n = B n := by
  have := fin_nonempty hn
  have hl : 0 ≤ lg n := lg_nonneg (by exact_mod_cast hn)
  apply le_antisymm
  · obtain ⟨G, hG⟩ := exists_bmax 0 n
    have := ratio_le_f G
    rw [← hG, bp_zero, B]
    rw [Fintype.card_fin] at this ⊢
    gcongr
  · obtain ⟨G, hG⟩ := exists_f n
    refine le_trans (le_of_eq ?_) (bp_le_bmax G 0)
    rw [bp_zero, B, hG, Fintype.card_fin]

theorem wmax_zero {n : ℕ} (hn : 1 ≤ n) : wmax 0 n = rowB.W n := by
  have := fin_nonempty hn
  have hl : 0 ≤ lg n := lg_nonneg (by exact_mod_cast hn)
  have e : rowB.W n = lg n / √(p n) := rfl
  have hp : (0 : ℝ) < p n := by exact_mod_cast one_le_p hn
  rw [e]
  apply le_antisymm
  · obtain ⟨G, hG⟩ := exists_wmax 0 n
    have := p_le G
    rw [← hG, wp_zero]
    rw [Fintype.card_fin] at this ⊢
    have h1 : (p n : ℝ) ≤ (G.indepNum : ℝ) * G.cliqueNum := by exact_mod_cast this
    have h2 : 0 < √(p n : ℝ) := Real.sqrt_pos.2 hp
    gcongr
  · obtain ⟨G, hG⟩ := exists_p n
    refine le_trans (le_of_eq ?_) (wp_le_wmax' G 0)
    rw [wp_zero, Fintype.card_fin, ← hG]; push_cast; rfl

theorem wmax_neg (p : ℝ) {n : ℕ} (hn : 1 ≤ n) : wmax (-p) n = wmax p n := by
  have := fin_nonempty hn
  have key : ∀ p, wmax (-p) n ≤ wmax p n := by
    intro p
    obtain ⟨G, hG⟩ := exists_wmax (-p) n
    rw [← hG, ← wp_compl]; exact wp_le_wmax' _ _
  exact le_antisymm (key p) (by simpa using key (-p))

/-! ### Ramsey bounds for `w_p` -/

theorem wp_mul_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    {θ p : ℝ} (hθ : 0 < θ) (h1 : θ ≤ (1 + p) / 2) (h2 : θ ≤ (1 - p) / 2) {s t : ℕ}
    (hs : s = min G.indepNum G.cliqueNum) (ht : t = max G.indepNum G.cliqueNum) :
    wp G p * ((t : ℝ) / s) ^ (θ / 2) ≤ 3 + 3 / θ := by
  have ha := one_le_indep G
  have hw := one_le_clique G
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hst : (s : ℝ) ≤ t := by exact_mod_cast (by omega : s ≤ t)
  have hlg := lg_card_le G hs ht
  have hz : (1 : ℝ) ≤ t / s := by rwa [one_le_div (by linarith)]
  have hts : (t : ℝ) = s * (t / s) := by field_simp
  have hden : (s : ℝ) * ((t : ℝ) / s) ^ θ
      ≤ (G.indepNum : ℝ) ^ ((1 + p) / 2) * (G.cliqueNum : ℝ) ^ ((1 - p) / 2) := by
    have key : ∀ a b : ℝ, a + b = 1 → θ ≤ b → (s : ℝ) * ((t : ℝ) / s) ^ θ ≤ (s : ℝ) ^ a * (t : ℝ) ^ b := by
      intro a b hab hb
      have e : (s : ℝ) ^ a * (t : ℝ) ^ b = s * ((t : ℝ) / s) ^ b := by
        rw [show (t : ℝ) ^ b = (s * ((t : ℝ) / s)) ^ b by rw [← hts], Real.mul_rpow (by linarith) (by linarith), ← mul_assoc, ← Real.rpow_add (by linarith), hab,
          Real.rpow_one]
      rw [e]; gcongr
    rcases le_total G.indepNum G.cliqueNum with h | h
    · rw [min_eq_left h] at hs; rw [max_eq_right h] at ht
      rw [← hs, ← ht]; exact key _ _ (by ring) h2
    · rw [min_eq_right h] at hs; rw [max_eq_left h] at ht
      rw [← hs, ← ht, mul_comm ((t : ℝ) ^ _)]; exact key _ _ (by ring) h1
  set z : ℝ := t / s
  have hz0 : 0 < z := by linarith
  have h3 : lg (Real.exp 1 * (1 + z)) ≤ (3 + 3 / θ) * z ^ (θ / 2) := by
    have a : 1 ≤ Real.exp 1 * (1 + z) := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have b := (lg_le_log a).trans (mul_le_mul_of_nonneg_left (log_e_le hz) (by norm_num))
    have c := Real.log_le_rpow_div hz0.le (show 0 < θ / 2 by positivity)
    have d : 1 ≤ z ^ (θ / 2) := Real.one_le_rpow hz (by positivity)
    have e : z ^ (θ / 2) / (θ / 2) = 2 / θ * z ^ (θ / 2) := by field_simp
    have e2 : (3 + 3 / θ) * z ^ (θ / 2) = 3 * z ^ (θ / 2) + 3 / 2 * (2 / θ * z ^ (θ / 2)) := by ring
    rw [e2]; linarith
  have hd0 : 0 < (s : ℝ) * z ^ θ := by positivity
  calc wp G p * z ^ (θ / 2) ≤ s * ((3 + 3 / θ) * z ^ (θ / 2)) / (s * z ^ θ) * z ^ (θ / 2) := by
        gcongr
        exact (div_le_div_of_nonneg_left (lg_nonneg one_le_card) hd0 hden).trans
          (div_le_div_of_nonneg_right (hlg.trans (by gcongr)) hd0.le)
    _ = (3 + 3 / θ) * (z ^ (θ / 2) * z ^ (θ / 2)) / z ^ θ := by field_simp
    _ = _ := by rw [← Real.rpow_add hz0, add_halves]; field_simp

theorem wp_le_const {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    {θ p : ℝ} (hθ : 0 < θ) (h1 : θ ≤ (1 + p) / 2) (h2 : θ ≤ (1 - p) / 2) : wp G p ≤ 3 + 3 / θ := by
  have h := wp_mul_le G hθ h1 h2 rfl rfl
  have ha := one_le_indep G
  have hw := one_le_clique G
  have hz : (1 : ℝ) ≤ ((max G.indepNum G.cliqueNum : ℕ) : ℝ) / (min G.indepNum G.cliqueNum : ℕ) := by
    rw [one_le_div (by exact_mod_cast (by omega : 0 < min G.indepNum G.cliqueNum))]
    exact_mod_cast (by omega : min G.indepNum G.cliqueNum ≤ max G.indepNum G.cliqueNum)
  have := Real.one_le_rpow hz (show 0 ≤ θ / 2 by positivity)
  nlinarith [wp_nonneg G p]

/-- If `w_p` is bounded below then both homogeneous numbers are at least of order `log n`. -/
theorem numbers_ge {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (p : ℝ),
      θ ≤ (1 + p) / 2 → θ ≤ (1 - p) / 2 → c ≤ wp G p →
      κ * lg (Fintype.card V) ≤ G.indepNum ∧ κ * lg (Fintype.card V) ≤ G.cliqueNum := by
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = ((3 + 3 / θ) / c) ^ (2 / θ) := ⟨_, rfl⟩
  have hz0p : 0 ≤ z0 := by rw [hz0]; positivity
  have hL : 1 ≤ lg (Real.exp 1 * (1 + z0)) := by
    have := lg_mono (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 * (1 + z0) by
      nlinarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [lg_two] at this
  refine ⟨(lg (Real.exp 1 * (1 + z0)))⁻¹, by positivity, inv_le_one_of_one_le₀ hL, ?_⟩
  intro V _ _ _ G p h1 h2 hcw
  have ha := one_le_indep G
  have hw := one_le_clique G
  have h := wp_mul_le G hθ h1 h2 rfl rfl
  have hlg := lg_card_le G rfl rfl
  set s := min G.indepNum G.cliqueNum with hs
  set t := max G.indepNum G.cliqueNum with ht
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hz : (t : ℝ) / s ≤ z0 := by
    have h3 : ((t : ℝ) / s) ^ (θ / 2) ≤ (3 + 3 / θ) / c := by
      rw [le_div_iff₀ hc]
      have : 0 ≤ ((t : ℝ) / s) ^ (θ / 2) := by positivity
      nlinarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 (show 0 ≤ 2 / θ by positivity)
    rw [← Real.rpow_mul (by positivity), show θ / 2 * (2 / θ) = 1 by field_simp, Real.rpow_one] at h4
    rwa [hz0]
  have h5 : lg (Fintype.card V) ≤ s * lg (Real.exp 1 * (1 + z0)) := by
    refine hlg.trans ?_
    gcongr
    exact lg_mono (by positivity) (by gcongr)
  have h6 : (lg (Real.exp 1 * (1 + z0)))⁻¹ * lg (Fintype.card V) ≤ s := by
    rw [inv_mul_le_iff₀ (by linarith)]; linarith
  exact ⟨h6.trans (by exact_mod_cast min_le_left _ _), h6.trans (by exact_mod_cast min_le_right _ _)⟩

/-! ### Extraction -/

/-- Remove members of `P` of order more than `τ` until none remains. -/
theorem extract {V : Type*} [Fintype V] [DecidableEq V] {P : Finset V → Prop} (hP : Hered P)
    {τ : ℝ} (hτ : 0 < τ) : ∃ H : Finset V, (∀ S ⊆ H, P S → (S.card : ℝ) ≤ τ) ∧
      ∃ j : ℕ, (j : ℝ) ≤ (Fintype.card V - H.card) / τ ∧ ∀ k, Cov P H k → Cov P univ (k + j) := by
  obtain ⟨H, -, h1, j, hj, h2⟩ := peel hP ⌊τ⌋₊ univ
  refine ⟨H, fun S hS hp => (Nat.cast_le.2 (h1 S hS hp)).trans (Nat.floor_le hτ.le), j, ?_, h2⟩
  have h3 : (j : ℝ) * (⌊τ⌋₊ + 1) + H.card = Fintype.card V := by exact_mod_cast hj
  rw [le_div_iff₀ hτ]
  have h4 := (Nat.lt_floor_add_one τ).le
  have : (j : ℝ) * τ ≤ j * (⌊τ⌋₊ + 1) := by gcongr
  linarith

/-- Chromatic extraction at tolerance `ε`. -/
theorem chi_extract {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    {ε : ℝ} (hε : 0 < ε) : ∃ H : Finset V,
      ((G.induce (H : Set V)).indepNum : ℝ) ≤ (1 + ε) * xG G ∧
      (chi G : ℝ) ≤ chi (G.induce (H : Set V)) + (Fintype.card V - H.card) / ((1 + ε) * xG G) := by
  have hx := one_le_x G
  obtain ⟨H, h1, j, hj, h2⟩ := extract (hered_ind G) (show 0 < (1 + ε) * xG G by positivity)
  refine ⟨H, ?_, ?_⟩
  · obtain ⟨S, hS, hi, hc⟩ := exists_ind G H
    rw [← hc]; exact h1 S hS hi
  · have h3 := (chi_le_iff_cov G _).2 (h2 _ ((chi_induce_le_iff G H _).1 le_rfl))
    have : (chi G : ℝ) ≤ chi (G.induce (H : Set V)) + j := by exact_mod_cast h3
    linarith

theorem chi_extract_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    {ε : ℝ} (hε : 0 < ε) {H : Finset V}
    (h : (chi G : ℝ) ≤ chi (G.induce (H : Set V)) + (Fintype.card V - H.card) / ((1 + ε) * xG G)) :
    ε / (1 + ε) * (Fintype.card V / xG G) ≤ H.card := by
  have hx := one_le_x G
  have hχ : (0 : ℝ) < chi G := by exact_mod_cast one_le_chi G
  have h1 : (chi (G.induce (H : Set V)) : ℝ) ≤ H.card := by
    have := chi_le_card (G.induce (H : Set V)); rw [show Fintype.card (H : Set V) = H.card by simp] at this
    exact_mod_cast this
  have h2 : Fintype.card V / xG G = chi G := by
    have : (1 : ℝ) ≤ Fintype.card V := one_le_card
    rw [xG]; field_simp
  have h3 : ((Fintype.card V : ℝ) - H.card) / ((1 + ε) * xG G) ≤ chi G / (1 + ε) := by
    rw [← h2, div_div, mul_comm (xG G)]
    gcongr; linarith [(H.card).cast_nonneg (α := ℝ)]
  have h4 : (chi G : ℝ) / (1 + ε) + ε / (1 + ε) * chi G = chi G := by field_simp
  rw [h2]; linarith

theorem lglg_small (a b : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, a * lg (lg n) + b < σ * lg n := by
  have h2 : Tendsto (fun x : ℝ => (a * lg x + b) / x) atTop (𝓝 0) := by
    have h3 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (a * (1 / Real.log 2))
    have h4 := (tendsto_const_nhds (x := b)).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    have := h3.add h4
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    simp only [id, lg_eq]; ring
  filter_upwards [(h2.comp tendsto_lg_nat).eventually (gt_mem_nhds hσ),
    tendsto_lg_nat.eventually_gt_atTop 0] with n h3 h4
  exact (div_lt_iff₀ h4).1 h3

/-- The preliminary extraction: a subgraph of almost the same logarithmic order in which the
independence number is at most `(1 + ε) x`, together with the colouring inequality of the
removal. -/
theorem extraction {θ c ε σ : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hε : 0 < ε) (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (p : ℝ), θ ≤ (1 + p) / 2 → θ ≤ (1 - p) / 2 →
      c ≤ bp G p → ∃ H : Finset (Fin n), H.Nonempty ∧ (1 - σ) * lg n ≤ lg H.card ∧
        ((G.induce (H : Set (Fin n))).indepNum : ℝ) ≤ (1 + ε) * xG G ∧
        (chi G : ℝ) ≤ chi (G.induce (H : Set (Fin n))) + (n - H.card) / ((1 + ε) * xG G) := by
  filter_upwards [lglg_small (1 / θ) (-(1 / θ * lg c) + lg ((1 + ε) / ε)) hσ, tendsto_lg_nat.eventually_gt_atTop c,
    eventually_ge_atTop 2] with n h2 h3 hn G p hp1 hp2 hcb
  have := fin_nonempty (show 1 ≤ n by omega)
  have hl : 0 < lg n := lg_pos (by exact_mod_cast hn)
  have hx := one_le_x G
  have hy := one_le_y G
  have hx0 : 0 < xG G := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨H, hH1, hH2⟩ := chi_extract G hε
  have hcard := chi_extract_card G hε hH2
  rw [Fintype.card_fin] at hcard
  have hpos : 0 < ε / (1 + ε) * (n / xG G) := by positivity
  have hH0 : (0 : ℝ) < H.card := hpos.trans_le hcard
  refine ⟨H, card_pos.1 (by exact_mod_cast hH0), ?_, hH1, by rwa [Fintype.card_fin] at hH2⟩
  -- the average class size is at most polylogarithmic
  have hxθ : xG G ^ θ ≤ lg n / c := by
    have h4 : xG G ^ θ ≤ xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2) := by
      calc xG G ^ θ ≤ xG G ^ ((1 + p) / 2) := Real.rpow_le_rpow_of_exponent_le hx hp1
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hy (by linarith))
    have hd : 0 < xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2) := lt_of_lt_of_le (by positivity) h4
    rw [bp, Fintype.card_fin, le_div_iff₀ hd] at hcb
    rw [le_div_iff₀ hc]
    nlinarith
  have hlx : lg (xG G) ≤ 1 / θ * (lg (lg n) - lg c) := by
    have h4 := lg_mono (by positivity) hxθ
    rw [lg_rpow hx0, lg_div hl hc] at h4
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hθ]; linarith
  have h5 := lg_mono hpos hcard
  have e : ε / (1 + ε) * (n / xG G) = n / (xG G * ((1 + ε) / ε)) := by field_simp
  rw [e, lg_div hn0 (by positivity), lg_mul hx0 (by positivity)] at h5
  linarith

/-- On an extracted subgraph `w_p` is almost `b_p`. -/
theorem wp_extract {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) {p ε : ℝ} (hε : 0 < ε) (hp : -1 < p)
    (hp' : p < 1) {H : Finset (Fin n)} (hH : H.Nonempty) (h1 : (1 - ε) * lg n ≤ lg H.card)
    (h2 : ((G.induce (H : Set (Fin n))).indepNum : ℝ) ≤ (1 + ε) * xG G) :
    (1 - ε) / (1 + ε) * bp G p ≤ wp (G.induce (H : Set (Fin n))) p := by
  have := fin_nonempty (show 1 ≤ n by omega)
  have : Nonempty (H : Set (Fin n)) := hH.to_subtype
  have hl : 0 < lg n := lg_pos (by exact_mod_cast hn)
  have hx := one_le_x G
  have hy := one_le_y G
  have ha : (1 : ℝ) ≤ (G.induce (H : Set (Fin n))).indepNum := by exact_mod_cast one_le_indep _
  have hw : (1 : ℝ) ≤ (G.induce (H : Set (Fin n))).cliqueNum := by exact_mod_cast one_le_clique _
  have hwy : ((G.induce (H : Set (Fin n))).cliqueNum : ℝ) ≤ yG G := by
    unfold yG; exact_mod_cast clique_induce_le G H
  have hx0 : 0 < xG G := by linarith
  have hy0 : 0 < yG G := by linarith
  rw [wp, bp, Fintype.card_fin, show Fintype.card (H : Set (Fin n)) = H.card by simp]
  set α : ℝ := ((G.induce (H : Set (Fin n))).indepNum : ℝ)
  set ω : ℝ := ((G.induce (H : Set (Fin n))).cliqueNum : ℝ)
  have h3 : α ^ ((1 + p) / 2) * ω ^ ((1 - p) / 2)
      ≤ (1 + ε) * (xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2)) := by
    calc _ ≤ ((1 + ε) * xG G) ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2) := by
          gcongr; linarith
      _ = (1 + ε) ^ ((1 + p) / 2) * (xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2)) := by
          rw [Real.mul_rpow (by linarith) hx0.le]; ring
      _ ≤ (1 + ε) ^ (1 : ℝ) * (xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2)) := by
          gcongr <;> linarith
      _ = _ := by rw [Real.rpow_one]
  have hlH : 0 ≤ lg H.card := lg_nonneg (by exact_mod_cast card_pos.2 hH)
  calc (1 - ε) / (1 + ε) * (lg n / (xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2)))
      = ((1 - ε) * lg n) / ((1 + ε) * (xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2))) := by field_simp
    _ ≤ lg H.card / ((1 + ε) * (xG G ^ ((1 + p) / 2) * yG G ^ ((1 - p) / 2))) := by gcongr
    _ ≤ _ := by gcongr

/-! ### The limits `M_p` -/

/-- The exponents used for a parameter in `(-1, 1)`. -/
theorem exists_theta {p : ℝ} (hp : -1 < p) (hp' : p < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ (1 + p) / 2 ∧ θ ≤ (1 - p) / 2 :=
  ⟨min ((1 + p) / 2) ((1 - p) / 2), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩

/-- Uniform boundedness of `b_p`. -/
theorem bp_bounded {θ : ℝ} (hθ : 0 < θ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) (p : ℝ), θ ≤ (1 + p) / 2 → θ ≤ (1 - p) / 2 → bp G p ≤ K := by
  refine ⟨max 1 (3 * (3 + 3 / θ)), le_max_left _ _, ?_⟩
  filter_upwards [extraction hθ one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num), eventually_ge_atTop 2]
    with n h hn G p h1 h2
  rcases le_total (bp G p) 1 with h3 | h3
  · exact h3.trans (le_max_left _ _)
  obtain ⟨H, hH, h4, h5, -⟩ := h G p h1 h2 h3
  have h6 := wp_extract hn G (p := p) (by norm_num) (by linarith) (by linarith) hH h4 h5
  have : Nonempty (H : Set (Fin n)) := hH.to_subtype
  have h7 := wp_le_const (G.induce (H : Set (Fin n))) hθ h1 h2
  norm_num at h6
  exact (by linarith : bp G p ≤ 3 * (3 + 3 / θ)).trans (le_max_right _ _)

theorem wmax_ge {p : ℝ} (hp : -1 < p) (hp' : p < 1) {n : ℕ} (hn : 2 ≤ n) :
    rowA.W n ≤ wmax p n := by
  have := fin_nonempty (show 1 ≤ n by omega)
  obtain ⟨G, hG⟩ := exists_h n
  have e : rowA.W n = lg n / h n := rfl
  have hl : 0 ≤ lg n := lg_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine le_trans ?_ (wp_le_wmax' G p)
  have ha : (1 : ℝ) ≤ G.indepNum := by exact_mod_cast one_le_indep G
  have hw : (1 : ℝ) ≤ G.cliqueNum := by exact_mod_cast one_le_clique G
  have h1 : (G.indepNum : ℝ) ≤ hom G := by exact_mod_cast le_max_left _ _
  have h2 : (G.cliqueNum : ℝ) ≤ hom G := by exact_mod_cast le_max_right _ _
  have h3 : (0 : ℝ) < hom G := by linarith
  rw [e, wp, Fintype.card_fin, ← hG]
  gcongr
  calc _ ≤ (hom G : ℝ) ^ ((1 + p) / 2) * (hom G : ℝ) ^ ((1 - p) / 2) := by gcongr; linarith
    _ = hom G := by rw [← Real.rpow_add h3]; ring_nf; rw [Real.rpow_one]

theorem wmax_le_bmax {p : ℝ} (hp : -1 < p) {n : ℕ} (hn : 1 ≤ n) : wmax p n ≤ bmax p n := by
  have := fin_nonempty hn
  obtain ⟨G, hG⟩ := exists_wmax p n
  rw [← hG]; exact (wp_le_bp G hp).trans (bp_le_bmax G p)

theorem bmax_ge {p : ℝ} (hp : -1 < p) (hp' : p < 1) {n : ℕ} (hn : 2 ≤ n) : 1 / 9 ≤ bmax p n :=
  (rowA.W_ge hn).trans ((wmax_ge hp hp' hn).trans (wmax_le_bmax hp (by omega)))

theorem bd_bmax {p : ℝ} (hp : -1 < p) (hp' : p < 1) : Bd atTop (bmax p) := by
  obtain ⟨θ, hθ, h1, h2⟩ := exists_theta hp hp'
  obtain ⟨K, -, hK⟩ := bp_bounded hθ
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 2] with n h hn
  obtain ⟨G, hG⟩ := exists_bmax p n
  rw [abs_of_nonneg (by linarith [bmax_ge hp hp' hn]), ← hG]
  exact h G p h1 h2

theorem bd_wmax {p : ℝ} (hp : -1 < p) (hp' : p < 1) : Bd atTop (wmax p) := by
  obtain ⟨K, hK⟩ := bd_bmax hp hp'
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 2] with n h hn
  have := wmax_ge hp hp' hn
  have := rowA.W_ge hn
  have := wmax_le_bmax hp (show 1 ≤ n by omega)
  rw [abs_of_nonneg (by linarith)]; linarith [(abs_le.1 h).2]

/-- `M_p` may be computed with independence numbers in place of average class sizes. -/
theorem Mp_eq {p : ℝ} (hp : -1 < p) (hp' : p < 1) : Mp p = limsup (wmax p) atTop := by
  have hb := bd_bmax hp hp'
  have hw := bd_wmax hp hp'
  apply le_antisymm
  · obtain ⟨θ, hθ, h1, h2⟩ := exists_theta hp hp'
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_contra hcon
    have hcon := not_le.1 hcon
    set μ := limsup (wmax p) atTop
    have hμ : 1 / 9 ≤ μ := hw.le_limsup (Eventually.frequently
      ((eventually_ge_atTop 2).mono fun n hn => (rowA.W_ge hn).trans (wmax_ge hp hp' hn)))
    -- a tolerance for which the loss is smaller than the excess
    obtain ⟨τ, hτ0, hτ1, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ μ + ε / 2 < (1 - τ) / (1 + τ) * (μ + ε) := by
      have hlim : Tendsto (fun τ : ℝ => (1 - τ) / (1 + τ) * (μ + ε)) (𝓝[>] 0) (𝓝 ((1 - 0) / (1 + 0) * (μ + ε))) := by
        apply Tendsto.mono_left _ nhdsWithin_le_nhds
        exact (((continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
          (by norm_num)).mul continuousAt_const).tendsto
      have h3 := hlim.eventually (lt_mem_nhds (show μ + ε / 2 < (1 - 0) / (1 + 0) * (μ + ε) by norm_num; linarith))
      obtain ⟨τ, h4, h5, h6⟩ := (h3.and ((Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))).exists
      exact ⟨τ, h5, h6, h4⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.lt_of_limsup (show μ < μ + ε / 2 by linarith))
    have hfreq : ∃ᶠ n in atTop, μ + ε < bmax p n := frequently_lt_of_lt_limsup hb.ge.isCoboundedUnder_le hcon
    have hlog : ∀ᶠ n : ℕ in atTop, lg (N + 1) < (1 - τ) * lg n :=
      (tendsto_lg_nat.const_mul_atTop (by linarith)).eventually_gt_atTop _
    obtain ⟨n, h3, h4, h5, h6⟩ := (hfreq.and_eventually ((extraction hθ (show 0 < μ + ε by linarith) hτ0 hτ0).and
      (hlog.and (eventually_ge_atTop 2)))).exists
    obtain ⟨G, hG⟩ := exists_bmax p n
    rw [← hG] at h3
    obtain ⟨H, hH, h7, h8, -⟩ := h4 G p h1 h2 h3.le
    have h9 := wp_extract h6 G hτ0 hp hp' hH h7 h8
    have h10 := wp_le_wmax (G.induce (H : Set (Fin n))) p
    rw [show Fintype.card (H : Set (Fin n)) = H.card by simp] at h10
    have h11 : N ≤ H.card := by
      by_contra hc
      have : lg H.card ≤ lg (N + 1) := lg_mono (by exact_mod_cast card_pos.2 hH)
        (by exact_mod_cast (by omega : H.card ≤ N + 1))
      linarith
    have h12 := hN _ h11
    have h13 : (1 - τ) / (1 + τ) * (μ + ε) ≤ (1 - τ) / (1 + τ) * bp G p := by
      have : 0 ≤ (1 - τ) / (1 + τ) := div_nonneg (by linarith) (by linarith)
      gcongr
    linarith
  · refine limsup_le_limsup_of hw hb fun c hc ε hε => ?_
    filter_upwards [hc, eventually_ge_atTop 1] with n h hn
    linarith [wmax_le_bmax hp hn]

theorem Mp_ge {p : ℝ} (hp : -1 < p) (hp' : p < 1) : 1 / 9 ≤ Mp p :=
  (bd_bmax hp hp').le_limsup (Eventually.frequently
    ((eventually_ge_atTop 2).mono fun _ hn => bmax_ge hp hp' hn))

/-- `M_p` is even. -/
theorem Mp_even {p : ℝ} (hp : -1 < p) (hp' : p < 1) : Mp (-p) = Mp p := by
  rw [Mp_eq (by linarith) (by linarith), Mp_eq hp hp']
  exact limsup_congr ((eventually_ge_atTop 1).mono fun n hn => wmax_neg p hn)

/-- `M_0 = M`. -/
theorem Mp_zero : Mp 0 = expM :=
  limsup_congr ((eventually_ge_atTop 1).mono fun _ hn => bmax_zero hn)

/-- The maxima of `w_0` have lower limit `m`, as do those of `b_0`. -/
theorem liminf_wmax_zero : liminf (wmax 0) atTop = expm := by
  rw [expm, ← rowB_D, rowB.liminf_D, ← rowB.liminf_W]
  exact liminf_congr ((eventually_ge_atTop 1).mono fun _ hn => wmax_zero hn)

theorem limsup_wmax_zero : limsup (wmax 0) atTop = expM := by
  rw [← Mp_eq (by norm_num) (by norm_num), Mp_zero]

theorem geom_mean {l x y a b p1 p2 : ℝ} (hl : 0 < l) (hx : 0 < x) (hy : 0 < y) (hab : a + b = 1) :
    (l / (x ^ ((1 + p1) / 2) * y ^ ((1 - p1) / 2))) ^ a
      * (l / (x ^ ((1 + p2) / 2) * y ^ ((1 - p2) / 2))) ^ b
      = l / (x ^ ((1 + (a * p1 + b * p2)) / 2) * y ^ ((1 - (a * p1 + b * p2)) / 2)) := by
  obtain ⟨l, rfl⟩ : ∃ t, l = Real.exp t := ⟨_, (Real.exp_log hl).symm⟩
  obtain ⟨x, rfl⟩ : ∃ t, x = Real.exp t := ⟨_, (Real.exp_log hx).symm⟩
  obtain ⟨y, rfl⟩ : ∃ t, y = Real.exp t := ⟨_, (Real.exp_log hy).symm⟩
  simp only [← Real.exp_mul, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  obtain rfl : b = 1 - a := by linarith
  ring

/-- `log M_p` is convex on `(-1, 1)`. -/
theorem log_Mp_convex : ConvexOn ℝ (Set.Ioo (-1) 1) (fun p => Real.log (Mp p)) := by
  refine ⟨convex_Ioo _ _, fun p1 hp1 p2 hp2 a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hp := (convex_Ioo (-1 : ℝ) 1) hp1 hp2 ha hb hab
  simp only [smul_eq_mul] at hp
  have q1 := Mp_ge hp1.1 hp1.2
  have q2 := Mp_ge hp2.1 hp2.2
  have q := Mp_ge hp.1 hp.2
  have key : ∀ ε > 0, Mp (a * p1 + b * p2) ≤ (Mp p1 + ε) ^ a * (Mp p2 + ε) ^ b := by
    intro ε hε
    refine (bd_bmax hp.1 hp.2).limsup_le ?_
    filter_upwards [(bd_bmax hp1.1 hp1.2).lt_of_limsup (show limsup (bmax p1) atTop < Mp p1 + ε by
        change Mp p1 < _; linarith),
      (bd_bmax hp2.1 hp2.2).lt_of_limsup (show limsup (bmax p2) atTop < Mp p2 + ε by
        change Mp p2 < _; linarith), eventually_ge_atTop 2] with n h1 h2 hn
    have := fin_nonempty (show 1 ≤ n by omega)
    obtain ⟨G, hG⟩ := exists_bmax (a * p1 + b * p2) n
    have hl : 0 < lg n := lg_pos (by exact_mod_cast hn)
    have hx : 0 < xG G := by linarith [one_le_x G]
    have hy : 0 < yG G := by linarith [one_le_y G]
    have e : bp G (a * p1 + b * p2) = bp G p1 ^ a * bp G p2 ^ b := by
      simp only [bp, Fintype.card_fin]
      exact (geom_mean hl hx hy hab).symm
    rw [← hG, e]
    have g1 := bp_le_bmax G p1
    have g2 := bp_le_bmax G p2
    have g3 : 0 ≤ bp G p1 := by unfold bp; rw [Fintype.card_fin]; positivity
    have g4 : 0 ≤ bp G p2 := by unfold bp; rw [Fintype.card_fin]; positivity
    gcongr <;> linarith
  have hlim : Tendsto (fun ε : ℝ => (Mp p1 + ε) ^ a * (Mp p2 + ε) ^ b) (𝓝[>] 0)
      (𝓝 ((Mp p1 + 0) ^ a * (Mp p2 + 0) ^ b)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((((continuousAt_const.add continuousAt_id).rpow_const (.inr ha))).mul
      (((continuousAt_const.add continuousAt_id).rpow_const (.inr hb)))).tendsto
  have h1 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)
  rw [add_zero, add_zero] at h1
  have h2 := Real.log_le_log (by linarith) h1
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith),
    Real.log_rpow (by linarith)] at h2

/-- **The growth bound** `L ≥ m (m / M_p) ^ (1 / p)` for `0 < p < 1`. -/
theorem growth_bound {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    expm * (expm / Mp p) ^ (1 / p) ≤ expL := by
  have hm : 0 < expm := expL_pos.trans_le expL_le_m
  have hM := Mp_ge (by linarith) hp'
  have point : ∀ n : ℕ, 2 ≤ n → wmax 0 n * (wmax 0 n / wmax p n) ^ (1 / p) ≤ rowA.W n := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have := fin_nonempty hn1
    have hl : 0 < lg n := lg_pos (by exact_mod_cast hn)
    obtain ⟨G, hG, hor⟩ : ∃ G : SimpleGraph (Fin n), G.indepNum * G.cliqueNum = Erdos77RamseyLimit.p n ∧
        G.indepNum ≤ G.cliqueNum := by
      obtain ⟨G, hG⟩ := exists_p n
      rcases le_total G.indepNum G.cliqueNum with h | h
      · exact ⟨G, hG, h⟩
      · exact ⟨Gᶜ, by rw [SimpleGraph.indepNum_compl, SimpleGraph.cliqueNum_compl, mul_comm]; exact hG,
          by rwa [SimpleGraph.indepNum_compl, SimpleGraph.cliqueNum_compl]⟩
    have ha : (0 : ℝ) < G.indepNum := by exact_mod_cast one_le_indep G
    have hw : (0 : ℝ) < G.cliqueNum := by exact_mod_cast one_le_clique G
    have e0 : wmax 0 n = lg n / √((G.indepNum : ℝ) * G.cliqueNum) := by
      rw [wmax_zero hn1]
      have : rowB.W n = lg n / √(Erdos77RamseyLimit.p n) := rfl
      rw [this, ← hG]; push_cast; rfl
    have hwp : 0 < wp G p := by rw [wp, Fintype.card_fin]; positivity
    have h1 := wp_le_wmax' G p
    have h2 : rowA.W n ≥ lg n / G.cliqueNum := by
      have e : rowA.W n = lg n / h n := rfl
      have h3 : h n ≤ G.cliqueNum := by
        have := h_le_hom G; rw [Fintype.card_fin, hom, max_eq_right hor] at this; exact this
      have h4 : (0 : ℝ) < h n := by exact_mod_cast one_le_h hn1
      rw [e]; gcongr
    have h3 : (wmax 0 n / wp G p) ^ (1 / p) = √((G.indepNum : ℝ) / G.cliqueNum) := by
      have e1 : wmax 0 n / wp G p = ((G.indepNum : ℝ) / G.cliqueNum) ^ (p / 2) := by
        rw [e0, wp, Fintype.card_fin, Real.sqrt_eq_rpow, Real.mul_rpow ha.le hw.le,
          Real.div_rpow ha.le hw.le, show (1 + p) / 2 = 1 / 2 + p / 2 by ring,
          show (1 - p) / 2 = 1 / 2 - p / 2 by ring, Real.rpow_add ha, Real.rpow_sub hw]
        field_simp
      rw [e1, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
      congr 1; field_simp
    have hw0 : 0 < wmax 0 n := by rw [e0]; positivity
    have hwp' : 0 < wmax p n := hwp.trans_le h1
    calc _ ≤ wmax 0 n * (wmax 0 n / wp G p) ^ (1 / p) := by gcongr
      _ = lg n / G.cliqueNum := by
          rw [h3, e0, Real.sqrt_mul ha.le, Real.sqrt_div ha.le]
          have : √(G.cliqueNum : ℝ) * √(G.cliqueNum : ℝ) = G.cliqueNum := Real.mul_self_sqrt hw.le
          have h5 : 0 < √(G.indepNum : ℝ) := Real.sqrt_pos.2 ha
          have h6 : 0 < √(G.cliqueNum : ℝ) := Real.sqrt_pos.2 hw
          nth_rewrite 3 [← this]; field_simp
      _ ≤ _ := h2
  have hlim : Tendsto (fun ε : ℝ => (expm - ε) * ((expm - ε) / (Mp p + ε)) ^ (1 / p)) (𝓝[>] 0)
      (𝓝 ((expm - 0) * ((expm - 0) / (Mp p + 0)) ^ (1 / p))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have c1 : ContinuousAt (fun ε : ℝ => expm - ε) 0 := continuousAt_const.sub continuousAt_id
    have c2 : ContinuousAt (fun ε : ℝ => Mp p + ε) 0 := continuousAt_const.add continuousAt_id
    exact (c1.mul ((c1.div c2 (ne_of_gt (show (0 : ℝ) < Mp p + 0 by linarith))).rpow_const (.inr (by positivity)))).tendsto
  rw [sub_zero, add_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
  have eL : expL = liminf rowA.W atTop := by rw [expL_eq, rowA.liminf_W]
  rw [eL]
  refine rowA.bd_W.le_liminf ?_
  have b0 := bd_wmax (p := 0) (by norm_num) (by norm_num)
  have bpp := bd_wmax (p := p) (by linarith) hp'
  filter_upwards [b0.gt_of_liminf (show expm - ε < liminf (wmax 0) atTop by
      rw [liminf_wmax_zero]; linarith [hε.1]),
    bpp.lt_of_limsup (show limsup (wmax p) atTop < Mp p + ε by
      rw [← Mp_eq (by linarith) hp']; linarith [hε.1]), eventually_ge_atTop 2] with n h1 h2 hn
  refine le_trans ?_ (point n hn)
  have h3 : 0 < expm - ε := by linarith [hε.2]
  have h4 : 0 < wmax p n := by linarith [wmax_ge (show -1 < p by linarith) hp' hn, rowA.W_ge hn]
  have h5 : 0 < wmax 0 n := by linarith
  have h6 : 0 < Mp p + ε := by linarith
  gcongr

end Erdos77RamseyLimit
