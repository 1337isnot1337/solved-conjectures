import Conjectures.Erdos77RamseyLimit.Weights

/-!
# Stability after deleting a vanishing fraction of vertices

The deletion theorem for graphs attaining the upper exponent `M`, the characterization of
sequences attaining the upper diagonal exponent `D`, and the consequences for simultaneous
extremizers.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

section Sequences

variable {n : ℕ → ℕ}

/-- The sets `J i ⊆ Fin (n i)` have logarithmic order asymptotic to that of `n i`. -/
def LogFull (J : ∀ i, Finset (Fin (n i))) : Prop :=
  Tendsto (fun i => lg (J i).card / lg (n i)) atTop (𝓝 1)

/-- The sets `H i ⊆ Fin (n i)` omit a vanishing fraction of the vertices. -/
def AlmostAll (H : ∀ i, Finset (Fin (n i))) : Prop :=
  Tendsto (fun i => ((H i).card : ℝ) / n i) atTop (𝓝 1)

theorem lg_n (hn : Tendsto n atTop atTop) : Tendsto (fun i => lg (n i)) atTop atTop :=
  tendsto_lg_nat.comp hn

theorem LogFull.card (hn : Tendsto n atTop atTop) {J : ∀ i, Finset (Fin (n i))} (h : LogFull J) :
    Tendsto (fun i => (J i).card) atTop atTop := by
  have h1 : Tendsto (fun i => lg (J i).card) atTop atTop := by
    refine (h.pos_mul_atTop one_pos (lg_n hn)).congr' ?_
    filter_upwards [(lg_n hn).eventually_gt_atTop 0] with i hi
    field_simp
  rw [tendsto_atTop]
  intro b
  filter_upwards [h1.eventually_gt_atTop (max 0 (lg b))] with i hi
  by_contra hc
  have h2 := max_lt_iff.1 hi
  rcases Nat.eq_zero_or_pos (J i).card with h0 | h0
  · rw [h0] at h2; simp [lg] at h2
  · exact absurd (lg_mono (by exact_mod_cast h0)
      (show ((J i).card : ℝ) ≤ b by exact_mod_cast (not_le.1 hc).le)) (not_le.2 h2.2)

theorem AlmostAll.logFull (hn : Tendsto n atTop atTop) {H : ∀ i, Finset (Fin (n i))}
    (h : AlmostAll H) : LogFull H := by
  have h1 : Tendsto (fun i => 1 + lg (((H i).card : ℝ) / n i) / lg (n i)) atTop (𝓝 (1 + 0)) := by
    refine tendsto_const_nhds.add (Tendsto.div_atTop (a := lg 1) ?_ (lg_n hn))
    exact ((Real.continuousAt_log one_ne_zero).div_const _).tendsto.comp h
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [(lg_n hn).eventually_gt_atTop 0, h.eventually (lt_mem_nhds one_pos),
    hn.eventually_ge_atTop 1] with i h2 h3 h4
  have h5 : (0 : ℝ) < n i := by exact_mod_cast h4
  have h6 : (0 : ℝ) < (H i).card := (div_pos_iff_of_pos_right h5).1 h3
  rw [lg_div h6 h5]; field_simp; ring

/-- Capping a bounded function from below by its upper limit. -/
theorem cap_tendsto {φ : ℕ → ℝ} (hφ : Bd atTop φ) {c : ℕ → ℕ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun i => max (φ (c i)) (limsup φ atTop)) atTop (𝓝 (limsup φ atTop)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hc.eventually (hφ.lt_of_limsup (lt_add_of_pos_right _ hε))] with i hi
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_max_right _ _))]
  rcases max_cases (φ (c i)) (limsup φ atTop) with h | h <;> linarith

/-- A sequence of orders along which a bounded function tends to its upper limit. -/
theorem exists_seq_limsup {φ : ℕ → ℝ} (hφ : Bd atTop φ) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun i => φ (n i)) atTop (𝓝 (limsup φ atTop)) := by
  have h : ∀ i : ℕ, ∃ m, i ≤ m ∧ |φ m - limsup φ atTop| ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    have hp : 0 < 1 / ((i : ℝ) + 1) := by positivity
    have h1 : ∃ᶠ m in atTop, limsup φ atTop - 1 / ((i : ℝ) + 1) < φ m :=
      frequently_lt_of_lt_limsup hφ.ge.isCoboundedUnder_le (by linarith)
    obtain ⟨m, h2, h3, h4⟩ := (h1.and_eventually ((hφ.lt_of_limsup
      (lt_add_of_pos_right _ hp)).and (eventually_ge_atTop i))).exists
    exact ⟨m, h4, abs_le.2 ⟨by linarith, by linarith⟩⟩
  choose n h1 h2 using h
  refine ⟨n, tendsto_atTop_mono h1 tendsto_id, ?_⟩
  have := squeeze_zero_norm (f := fun i => φ (n i) - limsup φ atTop) h2
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using this.add_const (limsup φ atTop)

end Sequences

section Single

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (K : SimpleGraph V)

theorem bp_zero_sq : bp K 0 ^ 2 = lg (Fintype.card V) ^ 2 / (xG K * yG K) := by
  have h1 : (0 : ℝ) < chi K := by exact_mod_cast one_le_chi K
  have h2 : (0 : ℝ) < K.cliqueNum := by exact_mod_cast one_le_clique K
  have h3 : (1 : ℝ) ≤ Fintype.card V := one_le_card
  rw [bp_zero, mul_pow, Real.sq_sqrt (by positivity), xG, yG]; field_simp

theorem wp_zero_sq : wp K 0 ^ 2 = lg (Fintype.card V) ^ 2 / ((K.indepNum : ℝ) * K.cliqueNum) := by
  rw [wp_zero, div_pow, Real.sq_sqrt (by positivity)]

theorem bp_nonneg (p : ℝ) : 0 ≤ bp K p := by
  have := one_le_x K; have := one_le_y K
  exact div_nonneg (lg_nonneg one_le_card) (mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _))

theorem bp_zero_le_B : bp K 0 ≤ B (Fintype.card V) := by
  rw [← bmax_zero Fintype.card_pos]; exact bp_le_bmax_card K 0

/-- Chromatic number against a bound for the statistic at the same order. -/
theorem chi_mul_le {β : ℝ} (hβ : B (Fintype.card V) ≤ β) :
    (chi K : ℝ) * lg (Fintype.card V) ^ 2 ≤ β ^ 2 * (Fintype.card V * K.cliqueNum) := by
  have h1 : (0 : ℝ) < chi K := by exact_mod_cast one_le_chi K
  have h2 : (0 : ℝ) < K.cliqueNum := by exact_mod_cast one_le_clique K
  have h3 : (1 : ℝ) ≤ Fintype.card V := one_le_card
  have h4 := pow_le_pow_left₀ (bp_nonneg K 0) ((bp_zero_le_B K).trans hβ) 2
  rw [bp_zero_sq, xG, yG, div_le_iff₀ (by positivity)] at h4
  calc (chi K : ℝ) * lg (Fintype.card V) ^ 2
      ≤ chi K * (β ^ 2 * (Fintype.card V / chi K * K.cliqueNum)) := by gcongr
    _ = _ := by field_simp

theorem product_ge {β : ℝ} (hβ : B (Fintype.card V) ≤ β) :
    lg (Fintype.card V) ^ 2 ≤ β ^ 2 * ((K.indepNum : ℝ) * K.cliqueNum) := by
  have h1 : (0 : ℝ) < K.indepNum := by exact_mod_cast one_le_indep K
  have h2 : (0 : ℝ) < K.cliqueNum := by exact_mod_cast one_le_clique K
  have h4 := pow_le_pow_left₀ (wp_nonneg K 0) ((wp_le_bp K (by norm_num)).trans
    ((bp_zero_le_B K).trans hβ)) 2
  rwa [wp_zero_sq, div_le_iff₀ (by positivity)] at h4

theorem hom_ge {γ : ℝ} (hγ : A (Fintype.card V) ≤ γ) : lg (Fintype.card V) ≤ γ * hom K := by
  have h1 : rowA.W (Fintype.card V) ≤ γ := by
    refine (rowA.W_le_D Fintype.card_pos).trans ?_; rwa [rowA_D]
  have h2 : (h (Fintype.card V) : ℝ) ≤ hom K := by exact_mod_cast h_le_hom K
  have h3 : (0 : ℝ) < h (Fintype.card V) := by exact_mod_cast one_le_h Fintype.card_pos
  have e : rowA.W (Fintype.card V) = lg (Fintype.card V) / h (Fintype.card V) := rfl
  rw [e, div_le_iff₀ h3] at h1
  have h4 : 0 ≤ γ := (A_nonneg _).trans hγ
  exact h1.trans (by gcongr)

theorem zeta_mul_le {γ : ℝ} (hγ : A (Fintype.card V) ≤ γ) :
    (zeta K : ℝ) * lg (Fintype.card V) ≤ γ * Fintype.card V := by
  have h3 : (1 : ℝ) ≤ Fintype.card V := one_le_card
  have h1 : (zeta K : ℝ) ≤ Z (Fintype.card V) := by exact_mod_cast zeta_le_Z K
  rw [A, div_le_iff₀ (by linarith)] at hγ
  exact (mul_le_mul_of_nonneg_right h1 (lg_nonneg h3)).trans hγ

end Single

theorem removal_arith {ε n h : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hh : 0 ≤ h)
    (H : n ≤ (1 + ε ^ 2 / 2) * h + (n - h) / (1 + ε)) : (1 - ε) * n ≤ h := by
  have h1 : n * (1 + ε) ≤ (1 + ε ^ 2 / 2) * h * (1 + ε) + (n - h) := by
    calc n * (1 + ε) ≤ ((1 + ε ^ 2 / 2) * h + (n - h) / (1 + ε)) * (1 + ε) := by gcongr
      _ = _ := by field_simp
  have h2 : n * ε ≤ ε * (1 + ε) * h := by nlinarith [mul_nonneg hh (sq_nonneg ε)]
  have h3 : n ≤ (1 + ε) * h := by
    refine le_of_mul_le_mul_left ?_ hε; linarith
  have h4 : (1 - ε) * n ≤ (1 - ε) * ((1 + ε) * h) := by gcongr
  nlinarith [mul_nonneg hh (sq_nonneg ε)]

theorem exists_tolerance {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ τ < M ∧
    ((M + τ) / ((M - τ) * (1 - τ))) ^ 2 ≤ 1 + ρ ∧ (M + τ) / ((M - τ) * (1 - τ)) ≤ 1 + ρ := by
  have c : ContinuousAt (fun τ : ℝ => (M + τ) / ((M - τ) * (1 - τ))) 0 :=
    (continuousAt_const.add continuousAt_id).div ((continuousAt_const.sub continuousAt_id).mul
      (continuousAt_const.sub continuousAt_id)) (by simpa using hM.ne')
  have v : (M + 0) / ((M - 0) * (1 - 0)) = 1 := by field_simp; ring
  have h1 := (c.pow 2).tendsto.eventually (gt_mem_nhds (show ((M + 0) / ((M - 0) * (1 - 0))) ^ 2 < 1 + ρ by
    rw [v]; linarith))
  have h2 := c.tendsto.eventually (gt_mem_nhds (show (M + 0) / ((M - 0) * (1 - 0)) < 1 + ρ by
    rw [v]; linarith))
  obtain ⟨τ, ⟨h3, h4⟩, h5, h6⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (lt_min one_pos hM))).exists
  exact ⟨τ, h5, h6.trans_le (min_le_left _ _), h6.trans_le (min_le_right _ _), h3.le, h4.le⟩

theorem expM_pos : 0 < expM := expL_pos.trans_le (expL_le_D.trans expD_le_M)
theorem expD_pos : 0 < expD := expL_pos.trans_le expL_le_D

section Deletion

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}

/-- One choice of almost all vertices on which the independence number is asymptotically at most
the original average class size. -/
theorem exists_remainder (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun i => bp (G i) 0) atTop (𝓝 expM)) :
    ∃ H : ∀ i, Finset (Fin (n i)), AlmostAll H ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ i, (((G i).induce (H i : Set (Fin (n i)))).indepNum : ℝ) / xG (G i) ≤ 1 + e i := by
  obtain ⟨H, hH⟩ := diag (β := fun i => Finset (Fin (n i)))
    (fun i H => |1 - (H.card : ℝ) / n i| +
      max 0 ((((G i).induce (H : Set (Fin (n i)))).indepNum : ℝ) / xG (G i) - 1))
    (fun _ _ => by positivity) (by
      intro ε0 hε0
      obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (ε0 / 2) := ⟨_, rfl⟩
      have hεp : 0 < ε := by rw [hε]; exact lt_min one_pos (by linarith)
      have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
      have hε2 : ε ≤ ε0 / 2 := by rw [hε]; exact min_le_right _ _
      have hM := expM_pos
      obtain ⟨τ, hτ0, hτ1, hτM, hτ, -⟩ := exists_tolerance hM (show 0 < ε ^ 2 / 2 by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (bd_B.lt_of_limsup (show limsup B atTop < expM + τ by
        change expM < _; linarith))
      have hlog : ∀ᶠ m : ℕ in atTop, lg (N + 2) < (1 - τ) * lg m :=
        (tendsto_lg_nat.const_mul_atTop (by linarith)).eventually_gt_atTop _
      filter_upwards [hn.eventually (extraction (θ := 1 / 2) (by norm_num)
          (show 0 < expM - τ by linarith) hεp hτ0), hn.eventually hlog, hn.eventually_ge_atTop 2,
        hb.eventually (lt_mem_nhds (show expM - τ < expM by linarith))] with i h1 h2 h3 h4
      have := fin_nonempty (show 1 ≤ n i by omega)
      obtain ⟨H, hHne, h5, h6, h7⟩ := h1 (G i) 0 (by norm_num) (by norm_num) h4.le
      refine ⟨H, ?_⟩
      have : Nonempty (H : Set (Fin (n i))) := hHne.to_subtype
      have hx := one_le_x (G i)
      have hy := one_le_y (G i)
      have hn0 : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
      have hHc : N + 2 ≤ H.card := by
        by_contra hc
        have : lg H.card ≤ lg (N + 2) := lg_mono (by exact_mod_cast card_pos.2 hHne)
          (by exact_mod_cast (by omega : H.card ≤ N + 2))
        linarith
      have hl : 0 < lg (n i) := lg_pos (by exact_mod_cast h3)
      have hlH : 0 < lg H.card := lg_pos (by exact_mod_cast (by omega : 1 < H.card))
      -- bound the chromatic number of the remainder
      have h8 := chi_mul_le ((G i).induce (H : Set (Fin (n i)))) (β := expM + τ) (by
        rw [show Fintype.card (H : Set (Fin (n i))) = H.card by simp]; exact (hN _ (by omega)).le)
      rw [show Fintype.card (H : Set (Fin (n i))) = H.card by simp] at h8
      have h9 : (((G i).induce (H : Set (Fin (n i)))).cliqueNum : ℝ) ≤ yG (G i) := by
        unfold yG; exact_mod_cast clique_induce_le (G i) H
      have h10 : (expM - τ) ^ 2 * (xG (G i) * yG (G i)) ≤ lg (n i) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) h4.le 2
        rwa [bp_zero_sq, Fintype.card_fin, le_div_iff₀ (by positivity)] at this
      have hx0 : 0 < xG (G i) := by linarith
      have hMτ : 0 < expM - τ := by linarith
      have h1τ : 0 < 1 - τ := by linarith
      have h11 : (chi ((G i).induce (H : Set (Fin (n i)))) : ℝ) * xG (G i)
          ≤ (1 + ε ^ 2 / 2) * H.card := by
        set c : ℝ := (chi ((G i).induce (H : Set (Fin (n i)))) : ℝ)
        have a1 : c * ((1 - τ) * lg (n i)) ^ 2 ≤ (expM + τ) ^ 2 * (H.card * yG (G i)) := by
          calc c * ((1 - τ) * lg (n i)) ^ 2 ≤ c * lg H.card ^ 2 := by gcongr
            _ ≤ _ := h8
            _ ≤ _ := by gcongr
        have a2 : c * xG (G i) * ((1 - τ) ^ 2 * (expM - τ) ^ 2) * lg (n i) ^ 2
            ≤ (expM + τ) ^ 2 * H.card * lg (n i) ^ 2 := by
          calc _ = c * ((1 - τ) * lg (n i)) ^ 2 * (xG (G i) * (expM - τ) ^ 2) := by ring
            _ ≤ (expM + τ) ^ 2 * (H.card * yG (G i)) * (xG (G i) * (expM - τ) ^ 2) := by gcongr
            _ = (expM + τ) ^ 2 * H.card * ((expM - τ) ^ 2 * (xG (G i) * yG (G i))) := by ring
            _ ≤ _ := by gcongr
        have a3 := le_of_mul_le_mul_right a2 (by positivity)
        have a4 : c * xG (G i) ≤ ((expM + τ) / ((expM - τ) * (1 - τ))) ^ 2 * H.card := by
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          calc _ = c * xG (G i) * ((1 - τ) ^ 2 * (expM - τ) ^ 2) := by ring
            _ ≤ _ := a3
        exact a4.trans (by gcongr)
      have h12 : (1 - ε) * n i ≤ H.card := by
        refine removal_arith hεp hε1 (by positivity) ?_
        have e1 : (chi (G i) : ℝ) * xG (G i) = n i := by
          have : (0 : ℝ) < chi (G i) := by exact_mod_cast one_le_chi (G i)
          rw [xG, Fintype.card_fin]; field_simp
        have := mul_le_mul_of_nonneg_right h7 hx0.le
        rw [e1, add_mul] at this
        have e2 : ((n i : ℝ) - H.card) / ((1 + ε) * xG (G i)) * xG (G i) = (n i - H.card) / (1 + ε) := by
          field_simp
        rw [e2] at this; linarith
      have h13 : (H.card : ℝ) ≤ n i := by exact_mod_cast (card_le_univ H).trans (by simp)
      have h14 : |1 - (H.card : ℝ) / n i| ≤ ε := by
        have : (H.card : ℝ) / n i ≤ 1 := by rwa [div_le_one hn0]
        have : 1 - ε ≤ (H.card : ℝ) / n i := by rwa [le_div_iff₀ hn0]
        rw [abs_of_nonneg (by linarith)]; linarith
      have h15 : max 0 ((((G i).induce (H : Set (Fin (n i)))).indepNum : ℝ) / xG (G i) - 1) ≤ ε := by
        refine max_le hεp.le ?_
        have : (((G i).induce (H : Set (Fin (n i)))).indepNum : ℝ) / xG (G i) ≤ 1 + ε := by
          rwa [div_le_iff₀ hx0]
        linarith
      linarith)
  refine ⟨H, ?_, _, hH, fun i => ?_⟩
  · have : Tendsto (fun i => 1 - ((H i).card : ℝ) / n i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) hH
      rw [Real.norm_eq_abs]; exact le_add_of_nonneg_right (le_max_left _ _)
    simpa [AlmostAll] using this.const_sub 1
  · have h1 := le_max_right (0 : ℝ) ((((G i).induce (H i : Set (Fin (n i)))).indepNum : ℝ) / xG (G i) - 1)
    have h2 := abs_nonneg (1 - ((H i).card : ℝ) / n i)
    linarith

/-- Two nonnegative sequences bounded above by sequences tending to one, with product bounded
below by a sequence tending to one, both tend to one. -/
theorem squeeze_pair {a w ua uw l : ℕ → ℝ} (ha : ∀ᶠ i in atTop, 0 < a i ∧ a i ≤ ua i)
    (hw : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ uw i) (hl : ∀ᶠ i in atTop, l i ≤ a i * w i)
    (hua : Tendsto ua atTop (𝓝 1)) (huw : Tendsto uw atTop (𝓝 1)) (hlt : Tendsto l atTop (𝓝 1)) :
    Tendsto a atTop (𝓝 1) ∧ Tendsto w atTop (𝓝 1) := by
  have h1 := hlt.div huw one_ne_zero
  have h2 := hlt.div hua one_ne_zero
  rw [div_one] at h1 h2
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 hua ?_ (ha.mono fun i h => h.2)
    filter_upwards [ha, hw, hl] with i h3 h4 h5
    exact (div_le_iff₀ (h4.1.trans_le h4.2)).2 (h5.trans (by gcongr; exacts [h3.1.le, h4.2]))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 huw ?_ (hw.mono fun i h => h.2)
    filter_upwards [ha, hw, hl] with i h3 h4 h5
    refine (div_le_iff₀ (h3.1.trans_le h3.2)).2 (h5.trans ?_)
    rw [mul_comm]; gcongr; exacts [h4.1.le, h3.2]

/-- **The deletion theorem.**  Let `b_0(G_i) → M` along orders tending to infinity.  One can
delete `o(n)` vertices so that for every choice of induced subgraphs `J_i` of the remainders with
`log |J_i| ∼ log n_i`, the independence number of `J_i` is asymptotic to the original average
class size `x = n / χ`, its clique number to the original clique number `y`, and the chromatic
numbers of `J_i` and of its complement to `|J_i| / x` and `|J_i| / y`.  Moreover `J_i` and its
complement again attain the upper exponent `M`. -/
theorem deletion_stability (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun i => bp (G i) 0) atTop (𝓝 expM)) :
    ∃ H : ∀ i, Finset (Fin (n i)), AlmostAll H ∧
      ∀ J : ∀ i, Finset (Fin (n i)), (∀ i, J i ⊆ H i) → LogFull J →
        Tendsto (fun i => (((G i).induce (J i : Set (Fin (n i)))).indepNum : ℝ) / xG (G i))
          atTop (𝓝 1) ∧
        Tendsto (fun i => (((G i).induce (J i : Set (Fin (n i)))).cliqueNum : ℝ) / yG (G i))
          atTop (𝓝 1) ∧
        Tendsto (fun i => (chi ((G i).induce (J i : Set (Fin (n i)))) : ℝ)
          / ((J i).card / xG (G i))) atTop (𝓝 1) ∧
        Tendsto (fun i => (chi ((G i).induce (J i : Set (Fin (n i))))ᶜ : ℝ)
          / ((J i).card / yG (G i))) atTop (𝓝 1) ∧
        Tendsto (fun i => bp ((G i).induce (J i : Set (Fin (n i)))) 0) atTop (𝓝 expM) ∧
        Tendsto (fun i => bp ((G i).induce (J i : Set (Fin (n i))))ᶜ 0) atTop (𝓝 expM) := by
  obtain ⟨H, hH, e, he, hα⟩ := exists_remainder hn hb
  refine ⟨H, hH, fun J hJ hlog => ?_⟩
  have hM := expM_pos
  have hc := hlog.card hn
  have hβ := cap_tendsto bd_B hc
  change Tendsto (fun i => max (B (J i).card) expM) atTop (𝓝 expM) at hβ
  set β : ℕ → ℝ := fun i => max (B (J i).card) expM with hβd
  have hβ0 : ∀ i, 0 < β i := fun i => hM.trans_le (le_max_right _ _)
  -- the lower bound for the product of the two normalized numbers
  let l : ℕ → ℝ := fun i => (lg (J i).card / lg (n i)) ^ 2 * (bp (G i) 0 / β i) ^ 2
  have hl : Tendsto l atTop (𝓝 1) := by
    have := (hlog.pow 2).mul ((hb.div hβ hM.ne').pow 2)
    rw [div_self hM.ne'] at this; simpa using this
  have hbase : ∀ᶠ i in atTop, 2 ≤ n i ∧ 2 ≤ (J i).card ∧ 0 < bp (G i) 0 :=
    (hn.eventually_ge_atTop 2).and ((hc.eventually_ge_atTop 2).and (hb.eventually (lt_mem_nhds hM)))
  have key : ∀ᶠ i in atTop, 0 < xG (G i) ∧ 0 < yG (G i) ∧ (0 : ℝ) < (J i).card ∧ 0 < lg (J i).card ∧
      0 < lg (n i) ∧ bp (G i) 0 ^ 2 * (xG (G i) * yG (G i)) = lg (n i) ^ 2 ∧ 0 < bp (G i) 0 ∧
      Nonempty (J i : Set (Fin (n i))) := by
    filter_upwards [hbase] with i ⟨h1, h2, h3⟩
    have := fin_nonempty (show 1 ≤ n i by omega)
    have hx := one_le_x (G i)
    have hy := one_le_y (G i)
    refine ⟨by linarith, by linarith, by exact_mod_cast (by omega : 0 < (J i).card),
      lg_pos (by exact_mod_cast h2), lg_pos (by exact_mod_cast h1), ?_, h3,
      (card_pos.1 (by omega : 0 < (J i).card)).to_subtype⟩
    rw [bp_zero_sq, Fintype.card_fin]
    have : 0 < xG (G i) * yG (G i) := by positivity
    field_simp
  have cJ : ∀ i, Fintype.card (J i : Set (Fin (n i))) = (J i).card := fun i => by simp
  have hpair := squeeze_pair
    (a := fun i => (((G i).induce (J i : Set (Fin (n i)))).indepNum : ℝ) / xG (G i))
    (w := fun i => (((G i).induce (J i : Set (Fin (n i)))).cliqueNum : ℝ) / yG (G i))
    (ua := fun i => 1 + e i) (uw := fun _ => 1) (l := l) (by
      filter_upwards [key] with i ⟨hx, hy, _, _, _, _, _, hne⟩
      have : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).indepNum := by
        exact_mod_cast one_le_indep _
      refine ⟨by positivity, le_trans ?_ (hα i)⟩
      have h1 : ((G i).induce (J i : Set (Fin (n i)))).indepNum
          ≤ ((G i).induce (H i : Set (Fin (n i)))).indepNum :=
        (indep_induce_le_iff _ _ _).2 fun S hS hi =>
          (indep_induce_le_iff _ _ _).1 le_rfl S (hS.trans (hJ i)) hi
      gcongr) (by
      filter_upwards [key] with i ⟨hx, hy, _, _, _, _, _, hne⟩
      have : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := by
        exact_mod_cast one_le_clique _
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hy]; unfold yG; exact_mod_cast clique_induce_le (G i) (J i)) (by
      filter_upwards [key] with i ⟨hx, hy, _, hlJ, hln, hxy, hbp, hne⟩
      have h1 := product_ge ((G i).induce (J i : Set (Fin (n i)))) (β := β i)
        (by rw [cJ]; exact le_max_left _ _)
      rw [cJ] at h1
      simp only [l]
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      have := hβ0 i
      calc _ = lg (J i).card ^ 2 * (bp (G i) 0 ^ 2 * (xG (G i) * yG (G i))) / (lg (n i) ^ 2 * β i ^ 2) := by
            field_simp
        _ = lg (J i).card ^ 2 / β i ^ 2 := by rw [hxy]; field_simp
        _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith)
    (by simpa using he.const_add 1) tendsto_const_nhds hl
  obtain ⟨ha, hw⟩ := hpair
  have hχ : Tendsto (fun i => (chi ((G i).induce (J i : Set (Fin (n i)))) : ℝ)
      / ((J i).card / xG (G i))) atTop (𝓝 1) := by
    have h1 := ha.inv₀ one_ne_zero
    have h2 := hw.div hl one_ne_zero
    rw [inv_one] at h1; rw [div_one] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [key] with i ⟨hx, hy, hJ0, hlJ, hln, hxy, hbp, hne⟩
      have h3 := card_le_chi_mul ((G i).induce (J i : Set (Fin (n i))))
      rw [cJ] at h3
      have h3' : ((J i).card : ℝ) ≤ chi ((G i).induce (J i : Set (Fin (n i))))
        * ((G i).induce (J i : Set (Fin (n i)))).indepNum := by exact_mod_cast h3
      have : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).indepNum := by
        exact_mod_cast one_le_indep _
      rw [inv_div, div_le_div_iff₀ this (by positivity), ← mul_div_assoc, div_le_iff₀ hx]
      nlinarith
    · filter_upwards [key] with i ⟨hx, hy, hJ0, hlJ, hln, hxy, hbp, hne⟩
      have h3 := chi_mul_le ((G i).induce (J i : Set (Fin (n i)))) (β := β i)
        (by rw [cJ]; exact le_max_left _ _)
      rw [cJ] at h3
      have := hβ0 i
      have e1 : l i = lg (J i).card ^ 2 / (β i ^ 2 * (xG (G i) * yG (G i))) := by
        simp only [l]; rw [div_pow, div_pow, ← hxy]; field_simp
      simp only [Pi.div_apply]
      rw [e1, div_le_iff₀ (by positivity)]
      calc (chi ((G i).induce (J i : Set (Fin (n i)))) : ℝ)
          = chi ((G i).induce (J i : Set (Fin (n i)))) * lg (J i).card ^ 2 / lg (J i).card ^ 2 := by
            field_simp
        _ ≤ β i ^ 2 * ((J i).card * ((G i).induce (J i : Set (Fin (n i)))).cliqueNum)
            / lg (J i).card ^ 2 := by gcongr
        _ = _ := by field_simp
  have hχc : Tendsto (fun i => (chi ((G i).induce (J i : Set (Fin (n i))))ᶜ : ℝ)
      / ((J i).card / yG (G i))) atTop (𝓝 1) := by
    have h1 := hw.inv₀ one_ne_zero
    have h2 := ha.div hl one_ne_zero
    rw [inv_one] at h1; rw [div_one] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [key] with i ⟨hx, hy, hJ0, hlJ, hln, hxy, hbp, hne⟩
      have h3 := card_le_chi_mul ((G i).induce (J i : Set (Fin (n i))))ᶜ
      rw [cJ, SimpleGraph.indepNum_compl] at h3
      have h3' : ((J i).card : ℝ) ≤ chi ((G i).induce (J i : Set (Fin (n i))))ᶜ
        * ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := by exact_mod_cast h3
      have : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := by
        exact_mod_cast one_le_clique _
      rw [inv_div, div_le_div_iff₀ this (by positivity), ← mul_div_assoc, div_le_iff₀ hy]
      nlinarith
    · filter_upwards [key] with i ⟨hx, hy, hJ0, hlJ, hln, hxy, hbp, hne⟩
      have h3 := chi_mul_le ((G i).induce (J i : Set (Fin (n i))))ᶜ (β := β i)
        (by rw [cJ]; exact le_max_left _ _)
      rw [cJ, SimpleGraph.cliqueNum_compl] at h3
      have := hβ0 i
      have e1 : l i = lg (J i).card ^ 2 / (β i ^ 2 * (xG (G i) * yG (G i))) := by
        simp only [l]; rw [div_pow, div_pow, ← hxy]; field_simp
      simp only [Pi.div_apply]
      rw [e1, div_le_iff₀ (by positivity)]
      calc (chi ((G i).induce (J i : Set (Fin (n i))))ᶜ : ℝ)
          = chi ((G i).induce (J i : Set (Fin (n i))))ᶜ * lg (J i).card ^ 2 / lg (J i).card ^ 2 := by
            field_simp
        _ ≤ β i ^ 2 * ((J i).card * ((G i).induce (J i : Set (Fin (n i)))).indepNum)
            / lg (J i).card ^ 2 := by gcongr
        _ = _ := by field_simp
  have finish : ∀ g : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ g i) → Tendsto (fun i => g i ^ 2) atTop (𝓝 (expM ^ 2)) →
      Tendsto g atTop (𝓝 expM) := by
    intro g hg h
    have := (Real.continuous_sqrt.tendsto _).comp h
    rw [Real.sqrt_sq hM.le] at this
    exact this.congr' (hg.mono fun i hi => Real.sqrt_sq hi)
  refine ⟨ha, hw, hχ, hχc, finish _ ?_ ?_, finish _ ?_ ?_⟩
  · filter_upwards [key] with i ⟨_, _, _, _, _, _, _, hne⟩ using bp_nonneg _ 0
  · have h1 := (((hlog.pow 2).mul (hb.pow 2)).mul hχ).div hw one_ne_zero
    simp only [one_pow, one_mul, mul_one, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [key] with i ⟨hx, hy, hJ0, hlJ, hln, hxy, hbp, hne⟩
    have q1 : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := by
      exact_mod_cast one_le_clique _
    have q2 : (0 : ℝ) < chi ((G i).induce (J i : Set (Fin (n i)))) := by exact_mod_cast one_le_chi _
    simp only [Pi.div_apply]
    have e1 : xG ((G i).induce (J i : Set (Fin (n i))))
        = (J i).card / chi ((G i).induce (J i : Set (Fin (n i)))) := by rw [xG, cJ]
    have e2 : yG ((G i).induce (J i : Set (Fin (n i))))
        = ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := rfl
    rw [bp_zero_sq ((G i).induce (J i : Set (Fin (n i)))), cJ, div_pow, ← hxy, e1, e2]
    field_simp
  · filter_upwards [key] with i ⟨_, _, _, _, _, _, _, hne⟩ using bp_nonneg _ 0
  · have h1 := (((hlog.pow 2).mul (hb.pow 2)).mul hχc).div ha one_ne_zero
    simp only [one_pow, one_mul, mul_one, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [key] with i ⟨hx, hy, hJ0, hlJ, hln, hxy, hbp, hne⟩
    have q1 : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).indepNum := by
      exact_mod_cast one_le_indep _
    have q2 : (0 : ℝ) < chi ((G i).induce (J i : Set (Fin (n i))))ᶜ := by exact_mod_cast one_le_chi _
    simp only [Pi.div_apply]
    have e1 : xG ((G i).induce (J i : Set (Fin (n i))))ᶜ
        = (J i).card / chi ((G i).induce (J i : Set (Fin (n i))))ᶜ := by rw [xG, cJ]
    have e2 : yG ((G i).induce (J i : Set (Fin (n i))))ᶜ
        = ((G i).induce (J i : Set (Fin (n i)))).indepNum := by rw [yG, SimpleGraph.cliqueNum_compl]
    rw [bp_zero_sq ((G i).induce (J i : Set (Fin (n i))))ᶜ, cJ, div_pow, ← hxy, e1, e2]
    field_simp

end Deletion

end Erdos77RamseyLimit
