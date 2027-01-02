import Conjectures.Erdos77RamseyLimit.Stability
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Graphs attaining the upper diagonal exponent

Three equivalent descriptions of the sequences whose normalized cochromatic number tends to `D`,
simultaneous extremizers for `D` and `M`, and an example in which the deletion is necessary.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

section Diagonal

theorem zeta_induce_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    zeta (G.induce (U : Set V)) ≤ zeta G :=
  (zeta_induce_le_iff G U _).2
    (((zeta_le_iff_cov G _).1 le_rfl).mono_set (hered_homog G) (subset_univ U))

theorem hom_induce_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {J H : Finset V}
    (h : J ⊆ H) : hom (G.induce (J : Set V)) ≤ hom (G.induce (H : Set V)) :=
  (hom_induce_le_iff G J _).2 fun S hS hh =>
    (hom_induce_le_iff G H _).1 le_rfl S (hS.trans h) hh

theorem limsup_A : limsup A atTop = expD := cochromatic_endpoints.2.2.1

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}

/-- Condition 1: the normalized cochromatic numbers tend to `D`. -/
def CochromaticExtremal (G : ∀ i, SimpleGraph (Fin (n i))) : Prop :=
  Tendsto (fun i => (zeta (G i) : ℝ) * lg (n i) / n i) atTop (𝓝 expD)

/-- The bound `h(H) ≤ (1 + o(1)) (log n) / D` of condition 2. -/
def SmallHomogeneous (G : ∀ i, SimpleGraph (Fin (n i))) (H : ∀ i, Finset (Fin (n i))) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop,
    (hom ((G i).induce (H i : Set (Fin (n i)))) : ℝ) ≤ (1 + ε) * (lg (n i) / expD)

/-- The conclusion of condition 3: `h(J) ∼ (log n) / D` and `ζ(J) ∼ D |J| / log n` for all induced
subgraphs `J` of `H` with `log |J| ∼ log n`. -/
def HereditarilyExtremal (G : ∀ i, SimpleGraph (Fin (n i))) (H : ∀ i, Finset (Fin (n i))) : Prop :=
  ∀ J : ∀ i, Finset (Fin (n i)), (∀ i, J i ⊆ H i) → LogFull J →
    Tendsto (fun i => (hom ((G i).induce (J i : Set (Fin (n i)))) : ℝ) / (lg (n i) / expD))
      atTop (𝓝 1) ∧
    Tendsto (fun i => (zeta ((G i).induce (J i : Set (Fin (n i)))) : ℝ)
      / (expD * (J i).card / lg (n i))) atTop (𝓝 1)

theorem exists_small (hn : Tendsto n atTop atTop) (hz : CochromaticExtremal G) :
    ∃ H : ∀ i, Finset (Fin (n i)), AlmostAll H ∧ SmallHomogeneous G H := by
  have hD := expD_pos
  obtain ⟨H, hH⟩ := diag (β := fun i => Finset (Fin (n i)))
    (fun i H => |1 - (H.card : ℝ) / n i| +
      max 0 ((hom ((G i).induce (H : Set (Fin (n i)))) : ℝ) * (zeta (G i) / n i) - 1))
    (fun _ _ => by positivity) (by
      intro ε0 hε0
      obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (ε0 / 2) := ⟨_, rfl⟩
      have hεp : 0 < ε := by rw [hε]; exact lt_min one_pos (by linarith)
      have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
      have hε2 : ε ≤ ε0 / 2 := by rw [hε]; exact min_le_right _ _
      obtain ⟨τ, hτ0, hτ1, hτM, -, hτ⟩ := exists_tolerance hD (show 0 < ε ^ 2 / 2 by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (bd_A.lt_of_limsup (show limsup A atTop < expD + τ by
        rw [limsup_A]; linarith))
      have hlog : ∀ᶠ m : ℕ in atTop, lg (N + 2) < (1 - τ) * lg m :=
        (tendsto_lg_nat.const_mul_atTop (by linarith)).eventually_gt_atTop _
      have hκ : 0 < ε / (1 + ε) * (expD - τ) := mul_pos (by positivity) (by linarith)
      filter_upwards [hn.eventually (lglg_small 1 (-lg (ε / (1 + ε) * (expD - τ))) hτ0),
        hn.eventually hlog, hn.eventually_ge_atTop 2,
        hz.eventually (lt_mem_nhds (show expD - τ < expD by linarith))] with i h1 h2 h3 h4
      have := fin_nonempty (show 1 ≤ n i by omega)
      have hn0 : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
      have hl : 0 < lg (n i) := lg_pos (by exact_mod_cast h3)
      have hζ : (0 : ℝ) < zeta (G i) := by exact_mod_cast one_le_zeta (G i)
      have h4' := h4.le
      rw [le_div_iff₀ hn0] at h4'
      obtain ⟨H, h5, j, hj, h6⟩ := extract (hered_homog (G i))
        (show 0 < (1 + ε) * (n i / zeta (G i)) by positivity)
      refine ⟨H, ?_⟩
      have h7 : (zeta (G i) : ℝ) ≤ zeta ((G i).induce (H : Set (Fin (n i)))) +
          (n i - H.card) / ((1 + ε) * (n i / zeta (G i))) := by
        have h8 := (zeta_le_iff_cov (G i) _).2 (h6 _ ((zeta_induce_le_iff (G i) H _).1 le_rfl))
        have : (zeta (G i) : ℝ) ≤ zeta ((G i).induce (H : Set (Fin (n i)))) + j := by
          exact_mod_cast h8
        rw [Fintype.card_fin] at hj; linarith
      have h8 : (hom ((G i).induce (H : Set (Fin (n i)))) : ℝ) ≤ (1 + ε) * (n i / zeta (G i)) := by
        obtain ⟨S, hS, hi, hc⟩ := exists_homog (G i) H
        rw [← hc]; exact h5 S hS hi
      -- the remainder is not small
      have h9 : ε / (1 + ε) * zeta (G i) ≤ H.card := by
        have a1 : (zeta ((G i).induce (H : Set (Fin (n i)))) : ℝ) ≤ H.card := by
          have : Cov (Homog (G i)) H H.card := cov_card (hered_homog (G i)) H
          exact_mod_cast (zeta_induce_le_iff (G i) H _).2 this
        have a2 : ((n i : ℝ) - H.card) / ((1 + ε) * (n i / zeta (G i))) ≤ zeta (G i) / (1 + ε) := by
          rw [show (zeta (G i) : ℝ) / (1 + ε) = n i / ((1 + ε) * (n i / zeta (G i))) by field_simp]
          gcongr; linarith [(H.card).cast_nonneg (α := ℝ)]
        have a3 : (zeta (G i) : ℝ) / (1 + ε) + ε / (1 + ε) * zeta (G i) = zeta (G i) := by field_simp
        linarith
      have h10 : ε / (1 + ε) * (expD - τ) * (n i / lg (n i)) ≤ H.card := by
        refine le_trans ?_ h9
        rw [mul_assoc]
        gcongr
        rw [← mul_div_assoc, div_le_iff₀ hl]; exact h4'
      have h11 : (1 - τ) * lg (n i) ≤ lg H.card := by
        have := lg_mono (by positivity) h10
        rw [lg_mul hκ (by positivity), lg_div hn0 hl] at this
        linarith
      have hH0 : (0 : ℝ) < H.card := lt_of_lt_of_le (by positivity) h10
      have hHc : N + 2 ≤ H.card := by
        by_contra hc
        have : lg H.card ≤ lg (N + 2) := lg_mono hH0
          (by exact_mod_cast (by omega : H.card ≤ N + 2))
        linarith
      have : Nonempty (H : Set (Fin (n i))) := (card_pos.1 (by omega : 0 < H.card)).to_subtype
      have hlH : 0 < lg H.card := lg_pos (by exact_mod_cast (by omega : 1 < H.card))
      have h12 := zeta_mul_le ((G i).induce (H : Set (Fin (n i)))) (γ := expD + τ) (by
        rw [show Fintype.card (H : Set (Fin (n i))) = H.card by simp]; exact (hN _ (by omega)).le)
      rw [show Fintype.card (H : Set (Fin (n i))) = H.card by simp] at h12
      have hDτ : 0 < expD - τ := by linarith
      have h1τ : 0 < 1 - τ := by linarith
      have h13 : (zeta ((G i).induce (H : Set (Fin (n i)))) : ℝ) * (n i / zeta (G i))
          ≤ (1 + ε ^ 2 / 2) * H.card := by
        set c : ℝ := (zeta ((G i).induce (H : Set (Fin (n i)))) : ℝ)
        have a1 : c ≤ (expD + τ) * H.card / ((1 - τ) * lg (n i)) := by
          rw [le_div_iff₀ (by positivity)]
          exact (by gcongr : c * ((1 - τ) * lg (n i)) ≤ c * lg H.card).trans h12
        have a2 : (n i : ℝ) / zeta (G i) ≤ lg (n i) / (expD - τ) := by
          rw [div_le_div_iff₀ hζ hDτ]; linarith
        calc c * (n i / zeta (G i))
            ≤ (expD + τ) * H.card / ((1 - τ) * lg (n i)) * (lg (n i) / (expD - τ)) := by gcongr
          _ = (expD + τ) / ((expD - τ) * (1 - τ)) * H.card := by field_simp
          _ ≤ _ := by gcongr
      have h14 : (1 - ε) * n i ≤ H.card := by
        refine removal_arith hεp hε1 (by positivity) ?_
        have := mul_le_mul_of_nonneg_right h7 (show 0 ≤ (n i : ℝ) / zeta (G i) by positivity)
        rw [add_mul, show (zeta (G i) : ℝ) * (n i / zeta (G i)) = n i by field_simp,
          show ((n i : ℝ) - H.card) / ((1 + ε) * (n i / zeta (G i))) * (n i / zeta (G i))
            = (n i - H.card) / (1 + ε) by field_simp] at this
        linarith
      have h15 : |1 - (H.card : ℝ) / n i| ≤ ε := by
        have h16 : (H.card : ℝ) ≤ n i := by exact_mod_cast (card_le_univ H).trans (by simp)
        have : (H.card : ℝ) / n i ≤ 1 := by rwa [div_le_one hn0]
        have : 1 - ε ≤ (H.card : ℝ) / n i := by rwa [le_div_iff₀ hn0]
        rw [abs_of_nonneg (by linarith)]; linarith
      have h17 : max 0 ((hom ((G i).induce (H : Set (Fin (n i)))) : ℝ) * (zeta (G i) / n i) - 1) ≤ ε := by
        refine max_le hεp.le ?_
        have := mul_le_mul_of_nonneg_right h8 (show 0 ≤ (zeta (G i) : ℝ) / n i by positivity)
        rw [show (1 + ε) * ((n i : ℝ) / zeta (G i)) * (zeta (G i) / n i) = 1 + ε by field_simp] at this
        linarith
      linarith)
  refine ⟨H, ?_, fun ε hε => ?_⟩
  · have : Tendsto (fun i => 1 - ((H i).card : ℝ) / n i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) hH
      rw [Real.norm_eq_abs]; exact le_add_of_nonneg_right (le_max_left _ _)
    simpa [AlmostAll] using this.const_sub 1
  · have h1 := (hH.const_add 1).mul (hz.inv₀ hD.ne')
    have h2 := h1.eventually (gt_mem_nhds (show (1 + 0) * expD⁻¹ < (1 + ε) * expD⁻¹ by
      have := inv_pos.2 hD; nlinarith))
    filter_upwards [h2, hn.eventually_ge_atTop 2] with i h3 h4
    have := fin_nonempty (show 1 ≤ n i by omega)
    have hn0 : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
    have hl : 0 < lg (n i) := lg_pos (by exact_mod_cast h4)
    have hζ : (0 : ℝ) < zeta (G i) := by exact_mod_cast one_le_zeta (G i)
    set E := |1 - ((H i).card : ℝ) / n i| +
      max 0 ((hom ((G i).induce (H i : Set (Fin (n i)))) : ℝ) * (zeta (G i) / n i) - 1)
    have h5 : (hom ((G i).induce (H i : Set (Fin (n i)))) : ℝ) * (zeta (G i) / n i) ≤ 1 + E := by
      have h6 := le_max_right (0 : ℝ)
        ((hom ((G i).induce (H i : Set (Fin (n i)))) : ℝ) * (zeta (G i) / n i) - 1)
      have h7 := abs_nonneg (1 - ((H i).card : ℝ) / n i)
      simp only [E]; linarith
    calc (hom ((G i).induce (H i : Set (Fin (n i)))) : ℝ)
        = hom ((G i).induce (H i : Set (Fin (n i)))) * (zeta (G i) / n i)
            * ((zeta (G i) : ℝ) * lg (n i) / n i)⁻¹ * lg (n i) := by field_simp
      _ ≤ (1 + E) * ((zeta (G i) : ℝ) * lg (n i) / n i)⁻¹ * lg (n i) := by gcongr
      _ ≤ (1 + ε) * expD⁻¹ * lg (n i) := by gcongr
      _ = _ := by ring

theorem small_hereditary (hn : Tendsto n atTop atTop) {H : ∀ i, Finset (Fin (n i))}
    (hs : SmallHomogeneous G H) : HereditarilyExtremal G H := by
  intro J hJ hlog
  have hD := expD_pos
  have hc := hlog.card hn
  have hγ := cap_tendsto bd_A hc
  rw [limsup_A] at hγ
  set γ : ℕ → ℝ := fun i => max (A (J i).card) expD with hγd
  have hγ0 : ∀ i, 0 < γ i := fun i => hD.trans_le (le_max_right _ _)
  have cJ : ∀ i, Fintype.card (J i : Set (Fin (n i))) = (J i).card := fun i => by simp
  have key : ∀ᶠ i in atTop, (0 : ℝ) < (J i).card ∧ 0 < lg (J i).card ∧ 0 < lg (n i) ∧
      Nonempty (J i : Set (Fin (n i))) := by
    filter_upwards [hn.eventually_ge_atTop 2, hc.eventually_ge_atTop 2] with i h1 h2
    exact ⟨by exact_mod_cast (by omega : 0 < (J i).card), lg_pos (by exact_mod_cast h2),
      lg_pos (by exact_mod_cast h1), (card_pos.1 (by omega : 0 < (J i).card)).to_subtype⟩
  have hl : Tendsto (fun i => lg (J i).card / lg (n i) * (expD / γ i)) atTop (𝓝 1) := by
    have := hlog.mul ((tendsto_const_nhds (x := expD)).div hγ hD.ne')
    rw [div_self hD.ne'] at this; simpa using this
  have hh : Tendsto (fun i => (hom ((G i).induce (J i : Set (Fin (n i)))) : ℝ) / (lg (n i) / expD))
      atTop (𝓝 1) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hl.eventually (lt_mem_nhds ha), key] with i h1 ⟨_, h2, h3, h4⟩
      refine h1.trans_le ?_
      have h5 := hom_ge ((G i).induce (J i : Set (Fin (n i)))) (γ := γ i)
        (by rw [cJ]; exact le_max_left _ _)
      rw [cJ] at h5
      have := hγ0 i
      rw [div_mul_div_comm, div_div_eq_mul_div]
      rw [div_le_div_iff₀ (by positivity) h3]
      nlinarith [mul_le_mul_of_nonneg_left h5 (mul_pos hD h3).le]
    · intro a ha
      filter_upwards [hs ((a - 1) / 2) (by linarith), key] with i h1 ⟨_, h2, h3, h4⟩
      rw [div_lt_iff₀ (by positivity)]
      have h5 : (hom ((G i).induce (J i : Set (Fin (n i)))) : ℝ)
          ≤ hom ((G i).induce (H i : Set (Fin (n i)))) := by
        exact_mod_cast hom_induce_mono (G i) (hJ i)
      refine (h5.trans h1).trans_lt ?_
      have : 0 < lg (n i) / expD := by positivity
      gcongr; linarith
  refine ⟨hh, ?_⟩
  have h1 := hh.inv₀ one_ne_zero
  have h2 := hl.inv₀ one_ne_zero
  rw [inv_one] at h1 h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [key] with i ⟨h3, h4, h5, h6⟩
    have h7 := card_le_zeta_mul ((G i).induce (J i : Set (Fin (n i))))
    rw [cJ] at h7
    have h7' : ((J i).card : ℝ) ≤ zeta ((G i).induce (J i : Set (Fin (n i))))
      * hom ((G i).induce (J i : Set (Fin (n i)))) := by exact_mod_cast h7
    have : (0 : ℝ) < hom ((G i).induce (J i : Set (Fin (n i)))) := by exact_mod_cast one_le_hom _
    rw [inv_div, div_div, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc lg (n i) * (expD * (J i).card) = lg (n i) * expD * (J i).card := by ring
      _ ≤ lg (n i) * expD * (zeta ((G i).induce (J i : Set (Fin (n i))))
            * hom ((G i).induce (J i : Set (Fin (n i))))) := by gcongr
      _ = _ := by ring
  · filter_upwards [key] with i ⟨h3, h4, h5, h6⟩
    have h7 := zeta_mul_le ((G i).induce (J i : Set (Fin (n i)))) (γ := γ i)
      (by rw [cJ]; exact le_max_left _ _)
    rw [cJ] at h7
    have := hγ0 i
    rw [div_mul_div_comm, inv_div, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = (zeta ((G i).induce (J i : Set (Fin (n i)))) * lg (J i).card) * (lg (n i) * expD) := by ring
      _ ≤ (γ i * (J i).card) * (lg (n i) * expD) := by gcongr
      _ = _ := by ring

theorem extremal_of_hereditary (hn : Tendsto n atTop atTop) {H : ∀ i, Finset (Fin (n i))}
    (hH : AlmostAll H) (hh : HereditarilyExtremal G H) : CochromaticExtremal G := by
  have hD := expD_pos
  have h1 := ((hh H (fun _ => Subset.rfl) (hH.logFull hn)).2.mul hH).mul_const expD
  rw [one_mul, one_mul] at h1
  have h2 := cap_tendsto bd_A hn
  rw [limsup_A] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop 2, hH.eventually (lt_mem_nhds one_pos)] with i h3 h4
    have hn0 : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
    have hl : 0 < lg (n i) := lg_pos (by exact_mod_cast h3)
    have h5 : (0 : ℝ) < (H i).card := (div_pos_iff_of_pos_right hn0).1 h4
    have h6 : (zeta ((G i).induce (H i : Set (Fin (n i)))) : ℝ) ≤ zeta (G i) := by
      exact_mod_cast zeta_induce_le (G i) (H i)
    calc _ = (zeta ((G i).induce (H i : Set (Fin (n i)))) : ℝ) * lg (n i) / n i := by field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [hn.eventually_ge_atTop 2] with i h3
    have hn0 : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
    have hl : 0 < lg (n i) := lg_pos (by exact_mod_cast h3)
    refine le_trans ?_ (le_max_left _ _)
    have h6 : (zeta (G i) : ℝ) ≤ Z (n i) := by
      have := zeta_le_Z (G i); rw [Fintype.card_fin] at this; exact_mod_cast this
    unfold A; gcongr

/-- **The characterization at the upper diagonal exponent.**  For every sequence of graphs of
growing order the following are equivalent: the normalized cochromatic numbers tend to `D`; after
deleting `o(n)` vertices the largest homogeneous set has order at most `(1 + o(1)) (log n) / D`;
after deleting `o(n)` vertices, every induced subgraph `J` with `log |J| ∼ log n` has
`h(J) ∼ (log n) / D` and `ζ(J) ∼ D |J| / log n`. -/
theorem diagonal_tfae (hn : Tendsto n atTop atTop) (G : ∀ i, SimpleGraph (Fin (n i))) :
    List.TFAE [CochromaticExtremal G,
      ∃ H : ∀ i, Finset (Fin (n i)), AlmostAll H ∧ SmallHomogeneous G H,
      ∃ H : ∀ i, Finset (Fin (n i)), AlmostAll H ∧ HereditarilyExtremal G H] := by
  tfae_have 1 → 2 := exists_small hn
  tfae_have 2 → 3 := fun ⟨H, h1, h2⟩ => ⟨H, h1, small_hereditary hn h2⟩
  tfae_have 3 → 1 := fun ⟨_, h1, h2⟩ => extremal_of_hereditary hn h1 h2
  tfae_finish

end Diagonal

/-- Sequences whose normalized cochromatic numbers tend to `D` exist. -/
theorem exists_extremal : ∃ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
    Tendsto n atTop atTop ∧ CochromaticExtremal G := by
  obtain ⟨n, h1, h2⟩ := exists_seq_limsup bd_A
  rw [limsup_A] at h2
  choose G hG using fun i => exists_Z (n i)
  refine ⟨n, G, h1, h2.congr fun i => ?_⟩
  rw [A, hG]

/-! ### Simultaneous extremizers -/

/-- The signed logarithmic imbalance `(1 / 2) ln (y / x)`. -/
noncomputable def imb {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  1 / 2 * Real.log (yG G / xG G)

theorem max_eq_imb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    max (xG G) (yG G) * bp G 0 = lg (Fintype.card V) * Real.exp |imb G| := by
  have hx : 0 < xG G := by linarith [one_le_x G]
  have hy : 0 < yG G := by linarith [one_le_y G]
  have e : bp G 0 = lg (Fintype.card V) / √(xG G * yG G) := by
    rw [bp, add_zero, sub_zero, ← Real.mul_rpow hx.le hy.le, ← Real.sqrt_eq_rpow]
  rw [e, imb, Real.log_div hy.ne' hx.ne']
  have key : max (xG G) (yG G) / √(xG G * yG G)
      = Real.exp |1 / 2 * (Real.log (yG G) - Real.log (xG G))| := by
    obtain ⟨a, ha⟩ : ∃ t, xG G = Real.exp t := ⟨_, (Real.exp_log hx).symm⟩
    obtain ⟨b, hb⟩ : ∃ t, yG G = Real.exp t := ⟨_, (Real.exp_log hy).symm⟩
    rw [ha, hb, Real.log_exp, Real.log_exp, ← Real.exp_add, ← Real.exp_half]
    rcases le_total a b with h | h
    · rw [max_eq_right (Real.exp_le_exp.2 h), ← Real.exp_sub, abs_of_nonneg (by linarith)]
      congr 1; ring
    · rw [max_eq_left (Real.exp_le_exp.2 h), ← Real.exp_sub, abs_of_nonpos (by linarith)]
      congr 1; ring
  rw [← key]; ring

section Simultaneous

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}

/-- The retained graph controls the imbalance of the original graph. -/
theorem retained (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun i => bp (G i) 0) atTop (𝓝 expM)) :
    ∃ H : ∀ i, Finset (Fin (n i)), AlmostAll H ∧ ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 1) ∧
      ∀ᶠ i in atTop, (hom ((G i).induce (H i : Set (Fin (n i)))) : ℝ) * bp (G i) 0
        ≤ s i * (lg (n i) * Real.exp |imb (G i)|) := by
  obtain ⟨H, hH, h⟩ := deletion_stability hn hb
  have hlog := hH.logFull hn
  obtain ⟨hα, hω, -⟩ := h H (fun _ => Subset.rfl) hlog
  have hs := hα.max hω
  rw [max_self] at hs
  refine ⟨H, hH, _, hs, ?_⟩
  filter_upwards [hn.eventually_ge_atTop 1] with i h2
  have := fin_nonempty h2
  have hx : 0 < xG (G i) := by linarith [one_le_x (G i)]
  have hy : 0 < yG (G i) := by linarith [one_le_y (G i)]
  set s : ℝ := max ((((G i).induce (H i : Set (Fin (n i)))).indepNum : ℝ) / xG (G i))
    ((((G i).induce (H i : Set (Fin (n i)))).cliqueNum : ℝ) / yG (G i))
  have hs0 : 0 ≤ s := le_trans (by positivity) (le_max_left _ _)
  have h5 : (hom ((G i).induce (H i : Set (Fin (n i)))) : ℝ) ≤ s * max (xG (G i)) (yG (G i)) := by
    rw [hom, Nat.cast_max]
    refine max_le ?_ ?_
    · calc _ = _ / xG (G i) * xG (G i) := by field_simp
        _ ≤ s * _ := mul_le_mul (le_max_left _ _) (le_max_left _ _) hx.le hs0
    · calc _ = _ / yG (G i) * yG (G i) := by field_simp
        _ ≤ s * _ := mul_le_mul (le_max_right _ _) (le_max_right _ _) hy.le hs0
  have h7 := max_eq_imb (G i)
  rw [Fintype.card_fin] at h7
  rw [← h7, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 (bp_nonneg _ 0)

/-- **Separation.**  Every sequence with `b_0 → M` has logarithmic imbalance at least
`ln (M / D) - o(1)`. -/
theorem imbalance_ge (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun i => bp (G i) 0) atTop (𝓝 expM)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, Real.log (expM / expD) - ε ≤ |imb (G i)| := by
  have hM := expM_pos
  have hD := expD_pos
  obtain ⟨H, hH, s, hs, h⟩ := retained hn hb
  have hlog := hH.logFull hn
  have hc := hlog.card hn
  have hγ := cap_tendsto bd_A hc
  rw [limsup_A] at hγ
  set γ : ℕ → ℝ := fun i => max (A (H i).card) expD with hγd
  have hγ0 : ∀ i, 0 < γ i := fun i => hD.trans_le (le_max_right _ _)
  have cJ : ∀ i, Fintype.card (H i : Set (Fin (n i))) = (H i).card := fun i => by simp
  have hq := (hlog.mul hb).div (hγ.mul hs) (by simpa using hD.ne')
  rw [one_mul, mul_one] at hq
  have hq' := ((Real.continuousAt_log (div_pos hM hD).ne').tendsto.comp hq).eventually
    (lt_mem_nhds (show Real.log (expM / expD) - ε < Real.log (expM / expD) by linarith))
  filter_upwards [hq', h, hn.eventually_ge_atTop 2, hc.eventually_ge_atTop 2,
    hb.eventually (lt_mem_nhds hM), hs.eventually (lt_mem_nhds one_pos)] with i h1 h5 h2 h3 h4 hs0
  have : Nonempty (H i : Set (Fin (n i))) := (card_pos.1 (by omega : 0 < (H i).card)).to_subtype
  have hl : 0 < lg (n i) := lg_pos (by exact_mod_cast h2)
  have hlH : 0 < lg (H i).card := lg_pos (by exact_mod_cast h3)
  refine h1.le.trans ?_
  simp only [Function.comp_apply, Pi.div_apply]
  have hγi := hγ0 i
  have h6 := hom_ge ((G i).induce (H i : Set (Fin (n i)))) (γ := γ i)
    (by rw [cJ]; exact le_max_left _ _)
  rw [cJ] at h6
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hl]
  calc lg (H i).card * bp (G i) 0
      ≤ γ i * hom ((G i).induce (H i : Set (Fin (n i)))) * bp (G i) 0 := by gcongr
    _ = γ i * (hom ((G i).induce (H i : Set (Fin (n i)))) * bp (G i) 0) := by ring
    _ ≤ γ i * (s i * (lg (n i) * Real.exp |imb (G i)|)) := by gcongr
    _ = _ := by ring

/-- If `D = M`, every sequence attaining `D` cochromatically attains `M` chromatically after
deletion: with `H` as in condition 3 and every `J ⊆ H` with `log |J| ∼ log n`, both homogeneous
numbers of `J` are asymptotic to `(log n) / D`, the statistics `w_0` and `b_0` of `J` and `b_0` of
its complement tend to `M`, and `|J| / χ(J) ∼ α(J)`. -/
theorem simultaneous (hDM : expD = expM) (hn : Tendsto n atTop atTop) {H : ∀ i, Finset (Fin (n i))}
    (hh : HereditarilyExtremal G H) (J : ∀ i, Finset (Fin (n i))) (hJ : ∀ i, J i ⊆ H i)
    (hlog : LogFull J) :
    Tendsto (fun i => (((G i).induce (J i : Set (Fin (n i)))).indepNum : ℝ) / (lg (n i) / expD))
      atTop (𝓝 1) ∧
    Tendsto (fun i => (((G i).induce (J i : Set (Fin (n i)))).cliqueNum : ℝ) / (lg (n i) / expD))
      atTop (𝓝 1) ∧
    Tendsto (fun i => wp ((G i).induce (J i : Set (Fin (n i)))) 0) atTop (𝓝 expM) ∧
    Tendsto (fun i => bp ((G i).induce (J i : Set (Fin (n i)))) 0) atTop (𝓝 expM) ∧
    Tendsto (fun i => bp ((G i).induce (J i : Set (Fin (n i))))ᶜ 0) atTop (𝓝 expM) ∧
    Tendsto (fun i => ((J i).card : ℝ) / chi ((G i).induce (J i : Set (Fin (n i))))
      / ((G i).induce (J i : Set (Fin (n i)))).indepNum) atTop (𝓝 1) := by
  have hD := expD_pos
  have hM := expM_pos
  have hc := hlog.card hn
  have hhom := (hh J hJ hlog).1
  have hβ := cap_tendsto bd_B hc
  change Tendsto (fun i => max (B (J i).card) expM) atTop (𝓝 expM) at hβ
  set β : ℕ → ℝ := fun i => max (B (J i).card) expM with hβd
  have hβ0 : ∀ i, 0 < β i := fun i => hM.trans_le (le_max_right _ _)
  have cJ : ∀ i, Fintype.card (J i : Set (Fin (n i))) = (J i).card := fun i => by simp
  have key : ∀ᶠ i in atTop, (0 : ℝ) < (J i).card ∧ 0 < lg (J i).card ∧ 0 < lg (n i) ∧
      Nonempty (J i : Set (Fin (n i))) := by
    filter_upwards [hn.eventually_ge_atTop 2, hc.eventually_ge_atTop 2] with i h1 h2
    exact ⟨by exact_mod_cast (by omega : 0 < (J i).card), lg_pos (by exact_mod_cast h2),
      lg_pos (by exact_mod_cast h1), (card_pos.1 (by omega : 0 < (J i).card)).to_subtype⟩
  have hl : Tendsto (fun i => (lg (J i).card / lg (n i)) ^ 2 * (expD / β i) ^ 2) atTop (𝓝 1) := by
    have := (hlog.pow 2).mul (((tendsto_const_nhds (x := expD)).div hβ hM.ne').pow 2)
    rw [hDM, div_self hM.ne'] at this; rw [hDM]; simpa using this
  obtain ⟨ha, hw⟩ := squeeze_pair (l := fun i => (lg (J i).card / lg (n i)) ^ 2 * (expD / β i) ^ 2)
    (a := fun i => (((G i).induce (J i : Set (Fin (n i)))).indepNum : ℝ) / (lg (n i) / expD))
    (w := fun i => (((G i).induce (J i : Set (Fin (n i)))).cliqueNum : ℝ) / (lg (n i) / expD))
    (by
      filter_upwards [key] with i ⟨h1, h2, h3, h4⟩
      have : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).indepNum := by
        exact_mod_cast one_le_indep _
      have h5 : (((G i).induce (J i : Set (Fin (n i)))).indepNum : ℝ)
        ≤ hom ((G i).induce (J i : Set (Fin (n i)))) := by exact_mod_cast le_max_left _ _
      exact ⟨by positivity, by gcongr⟩)
    (by
      filter_upwards [key] with i ⟨h1, h2, h3, h4⟩
      have : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := by
        exact_mod_cast one_le_clique _
      have h5 : (((G i).induce (J i : Set (Fin (n i)))).cliqueNum : ℝ)
        ≤ hom ((G i).induce (J i : Set (Fin (n i)))) := by exact_mod_cast le_max_right _ _
      exact ⟨by positivity, by gcongr⟩)
    (by
      filter_upwards [key] with i ⟨h1, h2, h3, h4⟩
      have h5 := product_ge ((G i).induce (J i : Set (Fin (n i)))) (β := β i)
        (by rw [cJ]; exact le_max_left _ _)
      rw [cJ] at h5
      have := hβ0 i
      calc _ = lg (J i).card ^ 2 * (expD ^ 2 / (lg (n i) ^ 2 * β i ^ 2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by field_simp)
    hhom hhom hl
  have finish : ∀ g : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ g i) → Tendsto (fun i => g i ^ 2) atTop (𝓝 (expM ^ 2)) →
      Tendsto g atTop (𝓝 expM) := by
    intro g hg h
    have := (Real.continuous_sqrt.tendsto _).comp h
    rw [Real.sqrt_sq hM.le] at this
    exact this.congr' (hg.mono fun i hi => Real.sqrt_sq hi)
  have hw0 : Tendsto (fun i => wp ((G i).induce (J i : Set (Fin (n i)))) 0) atTop (𝓝 expM) := by
    refine finish _ (key.mono fun i ⟨_, _, _, _⟩ => wp_nonneg _ 0) ?_
    have h1 := ((hlog.pow 2).mul_const (expD ^ 2)).div (ha.mul hw) (by norm_num)
    rw [one_pow, one_mul, mul_one, div_one, hDM] at h1
    refine h1.congr' ?_
    filter_upwards [key] with i ⟨h1, h2, h3, h4⟩
    have : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).indepNum := by
      exact_mod_cast one_le_indep _
    have : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := by
      exact_mod_cast one_le_clique _
    simp only [Pi.div_apply]
    rw [wp_zero_sq, cJ, ← hDM]; field_simp
  have hb0 : Tendsto (fun i => bp ((G i).induce (J i : Set (Fin (n i)))) 0) atTop (𝓝 expM) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hw0 hβ ?_ ?_
    · filter_upwards [key] with i ⟨_, _, _, _⟩ using wp_le_bp _ (by norm_num)
    · filter_upwards [key] with i ⟨_, _, _, _⟩
      refine (bp_zero_le_B _).trans ?_
      rw [cJ]; exact le_max_left _ _
  refine ⟨ha, hw, hw0, hb0, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hw0 hβ ?_ ?_
    · filter_upwards [key] with i ⟨_, _, _, _⟩
      have := wp_le_bp ((G i).induce (J i : Set (Fin (n i))))ᶜ (p := 0) (by norm_num)
      rwa [wp_compl, neg_zero] at this
    · filter_upwards [key] with i ⟨_, _, _, _⟩
      refine (bp_zero_le_B _).trans ?_
      rw [cJ]; exact le_max_left _ _
  · have h1 := (hw0.pow 2).div (hb0.pow 2) (by positivity)
    rw [div_self (by positivity)] at h1
    refine h1.congr' ?_
    filter_upwards [key] with i ⟨h1, h2, h3, h4⟩
    have q1 : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).indepNum := by
      exact_mod_cast one_le_indep _
    have q2 : (0 : ℝ) < ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := by
      exact_mod_cast one_le_clique _
    have q3 : (0 : ℝ) < chi ((G i).induce (J i : Set (Fin (n i)))) := by exact_mod_cast one_le_chi _
    have e1 : xG ((G i).induce (J i : Set (Fin (n i))))
        = (J i).card / chi ((G i).induce (J i : Set (Fin (n i)))) := by rw [xG, cJ]
    have e2 : yG ((G i).induce (J i : Set (Fin (n i))))
        = ((G i).induce (J i : Set (Fin (n i)))).cliqueNum := rfl
    simp only [Pi.div_apply]
    rw [wp_zero_sq, bp_zero_sq, cJ, e1, e2]; field_simp

end Simultaneous

/-- **Simultaneous extremizers.**  The exponents `D` and `M` agree if and only if some sequence of
graphs of growing order has `b_0 → M` and `y / x → 1`. -/
theorem exponents_agree_iff : expD = expM ↔
    ∃ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))), Tendsto n atTop atTop ∧
      Tendsto (fun i => bp (G i) 0) atTop (𝓝 expM) ∧
      Tendsto (fun i => yG (G i) / xG (G i)) atTop (𝓝 1) := by
  constructor
  · intro hDM
    obtain ⟨n, G, hn, hG⟩ := exists_extremal
    obtain ⟨H, hH, hh⟩ := ((diagonal_tfae hn G).out 1 3).1 hG
    have hlog := hH.logFull hn
    obtain ⟨h1, h2, -, h3, -, h4⟩ := simultaneous hDM hn hh H (fun _ => Subset.rfl) hlog
    choose G' hG' using fun i => exists_fin ((G i).induce (H i : Set (Fin (n i)))) (H i).card (by simp)
    refine ⟨fun i => (H i).card, G', hlog.card hn, ?_, ?_⟩
    · exact h3.congr fun i => bp_iso _ (hG' i).some 0
    · have h5 := (h2.div h1 one_ne_zero).div h4 one_ne_zero
      rw [div_one, div_one] at h5
      refine h5.congr' ?_
      filter_upwards [(hlog.card hn).eventually_ge_atTop 2, hn.eventually_ge_atTop 2] with i h6 h7
      have : Nonempty (H i : Set (Fin (n i))) := (card_pos.1 (by omega : 0 < (H i).card)).to_subtype
      have hl : 0 < lg (n i) := lg_pos (by exact_mod_cast h7)
      have hD := expD_pos
      have q1 : (0 : ℝ) < ((G i).induce (H i : Set (Fin (n i)))).indepNum := by
        exact_mod_cast one_le_indep _
      have q3 : (0 : ℝ) < chi ((G i).induce (H i : Set (Fin (n i)))) := by exact_mod_cast one_le_chi _
      have q4 : (0 : ℝ) < (H i).card := by exact_mod_cast (by omega : 0 < (H i).card)
      rw [← x_iso _ (hG' i).some, ← y_iso _ (hG' i).some, xG, yG,
        show Fintype.card (H i : Set (Fin (n i))) = (H i).card by simp]
      simp only [Pi.div_apply]
      field_simp
  · rintro ⟨n, G, hn, hb, hr⟩
    have hM := expM_pos
    have hD := expD_pos
    have h1 : Tendsto (fun i => |imb (G i)|) atTop (𝓝 0) := by
      have := (((Real.continuousAt_log one_ne_zero).tendsto.comp hr).const_mul (1 / 2)).abs
      rw [Real.log_one, mul_zero, abs_zero] at this
      exact this
    have h2 : Real.log (expM / expD) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := ge_of_tendsto h1 (imbalance_ge hn hb hε)
      linarith
    have h3 : expM / expD ≤ 1 := by
      have := (Real.log_le_iff_le_exp (div_pos hM hD)).1 h2
      rwa [Real.exp_zero] at this
    exact le_antisymm expD_le_M ((div_le_one hD).1 h3)

/-! ### The deletion is necessary -/

theorem zeta_embedding {V W : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {G' : SimpleGraph W} (φ : G' ↪g G) : zeta G' ≤ zeta G := by
  have hne : {k | ∃ c : V → Fin k, ∀ i, G.IsClique (c ⁻¹' {i}) ∨ G.IsIndepSet (c ⁻¹' {i})}.Nonempty := by
    refine ⟨Fintype.card V, Fintype.equivFin V, fun i => .inl ?_⟩
    intro v hv w hw hne
    exact absurd ((Fintype.equivFin V).injective (hv.trans hw.symm)) hne
  obtain ⟨c, hc⟩ := Nat.sInf_mem hne
  refine Nat.sInf_le ⟨fun w => c (φ w), fun i => (hc i).imp ?_ ?_⟩
  · intro h v hv w hw hvw
    exact φ.map_adj_iff.1 (h (x := φ v) hv (y := φ w) hw (fun e => hvw (φ.injective e)))
  · intro h v hv w hw hvw hadj
    exact h (x := φ v) hv (y := φ w) hw (fun e => hvw (φ.injective e)) (φ.map_adj_iff.2 hadj)

/-- **An example in which vertices must be deleted.**  Some sequence attains `D` cochromatically
while its clique numbers are of larger order than `log n`. -/
theorem deletion_needed : ∃ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
    Tendsto n atTop atTop ∧ CochromaticExtremal G ∧
      Tendsto (fun i => ((G i).cliqueNum : ℝ) / lg (n i)) atTop atTop := by
  have hD := expD_pos
  obtain ⟨k, hk, he⟩ := exists_seq_limsup rowA.bd_e
  rw [← expD_eq] at he
  have hr := rowA.T_tendsto.comp hk
  change Tendsto (fun i => r (k i)) atTop atTop at hr
  change Tendsto (fun i => lg (r (k i)) / k i) atTop (𝓝 expD) at he
  choose W hW using fun i => (le_r_iff (r (k i)) (k i)).1 le_rfl
  let s : ℕ → ℕ := fun i => Nat.sqrt (r (k i))
  let G0 : ∀ i, SimpleGraph (Fin (r (k i)) ⊕ Fin (s i)) := fun i => (W i).sum ⊤
  choose G hG using fun i => exists_fin (G0 i) (r (k i) + s i) (by simp)
  have hn : Tendsto (fun i => r (k i) + s i) atTop atTop := tendsto_atTop_mono (fun i => by omega) hr
  have hrR : Tendsto (fun i => (r (k i) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hsr : ∀ i, (s i : ℝ) ≤ √(r (k i)) := fun i => Real.nat_sqrt_le_real_sqrt
  have hrs : ∀ i, √(r (k i) : ℝ) ≤ s i + 1 := fun i => Real.real_sqrt_le_nat_sqrt_succ
  refine ⟨fun i => r (k i) + s i, G, hn, ?_, ?_⟩
  · have h1 : Tendsto (fun i => lg (r (k i)) / k i * (1 + (√(r (k i) : ℝ))⁻¹)⁻¹) atTop (𝓝 expD) := by
      have := he.mul ((((tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp hrR)).const_add 1)).inv₀ (by norm_num))
      simpa using this
    have h2 := cap_tendsto bd_A hn
    rw [limsup_A] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hr.eventually_ge_atTop 2, hk.eventually_ge_atTop 1] with i h3 h4
      have hk0 : (0 : ℝ) < k i := by exact_mod_cast h4
      have hr0 : (0 : ℝ) < r (k i) := by exact_mod_cast (by omega : 0 < r (k i))
      have h5 : (r (k i) : ℝ) ≤ zeta (G i) * k i := by
        have a1 := card_le_zeta_mul (W i)
        rw [Fintype.card_fin] at a1
        have a2 : zeta (W i) ≤ zeta (G i) := by
          rw [← zeta_iso (hG i).some]
          exact zeta_embedding (SimpleGraph.Embedding.sumInl)
        exact_mod_cast a1.trans (Nat.mul_le_mul a2 (hW i))
      have h6 : ((r (k i) + s i : ℕ) : ℝ) ≤ r (k i) * (1 + (√(r (k i) : ℝ))⁻¹) := by
        have e : (r (k i) : ℝ) * (1 + (√(r (k i) : ℝ))⁻¹) = r (k i) + √(r (k i)) := by
          rw [mul_add, mul_one, ← div_eq_mul_inv, Real.div_sqrt]
        rw [e]; push_cast; linarith [hsr i]
      have h7 : lg (r (k i)) ≤ lg ((r (k i) + s i : ℕ) : ℝ) :=
        lg_mono hr0 (by exact_mod_cast Nat.le_add_right _ _)
      have h8 : 0 < lg (r (k i)) := lg_pos (by exact_mod_cast h3)
      have h9 : (0 : ℝ) < ((r (k i) + s i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r (k i) + s i)
      calc lg (r (k i)) / k i * (1 + (√(r (k i) : ℝ))⁻¹)⁻¹
          = (r (k i) / k i) * lg (r (k i)) / (r (k i) * (1 + (√(r (k i) : ℝ))⁻¹)) := by field_simp
        _ ≤ zeta (G i) * lg ((r (k i) + s i : ℕ) : ℝ) / ((r (k i) + s i : ℕ) : ℝ) := by
            gcongr
            · exact mul_nonneg (Nat.cast_nonneg _) (h8.le.trans h7)
            · rwa [div_le_iff₀ hk0]
    · filter_upwards [hn.eventually_ge_atTop 2] with i h3
      refine le_trans ?_ (le_max_left _ _)
      have hl : 0 < lg ((r (k i) + s i : ℕ) : ℝ) := lg_pos (by exact_mod_cast h3)
      have h6 : (zeta (G i) : ℝ) ≤ Z (r (k i) + s i) := by
        have := zeta_le_Z (G i); rw [Fintype.card_fin] at this; exact_mod_cast this
      unfold A; gcongr
  · -- the added clique has order about the square root
    have hlim : Tendsto (fun x : ℝ => (√x - 1) / (1 + lg x)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
      refine tendsto_atTop_mono' _ ?_ (h1.const_mul_atTop (show (0 : ℝ) < 1 / 26 by norm_num))
      filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      set z := x ^ (1 / 4 : ℝ) with hz
      have hz1 : 1 ≤ z := Real.one_le_rpow (by linarith) (by norm_num)
      have hzz : √x = z * z := by
        rw [Real.sqrt_eq_rpow, hz, ← Real.rpow_add hx0]; norm_num
      have h2 : 4 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
      have h3 : lg x ≤ 6 * z := by
        have a1 := lg_le_log (show 1 ≤ x by linarith)
        have a2 := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 4 by norm_num)
        rw [← hz] at a2; linarith
      have h4 : 0 ≤ lg x := lg_nonneg (by linarith)
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    refine tendsto_atTop_mono' _ ?_ (hlim.comp hrR)
    filter_upwards [hr.eventually_ge_atTop 2] with i h3
    have hr0 : (0 : ℝ) < r (k i) := by exact_mod_cast (by omega : 0 < r (k i))
    have h4 : s i ≤ (G i).cliqueNum := by
      rw [← clique_iso (hG i).some]
      have h5 : (G0 i).IsClique ((univ.map (Function.Embedding.inr : Fin (s i) ↪ _) :
          Finset (Fin (r (k i)) ⊕ Fin (s i))) : Set (Fin (r (k i)) ⊕ Fin (s i))) := by
        intro v hv w hw hvw
        simp only [coe_map, Set.mem_image] at hv hw
        obtain ⟨v, -, rfl⟩ := hv
        obtain ⟨w, -, rfl⟩ := hw
        exact SimpleGraph.sum_adj_inr.2 (fun e => hvw (by rw [e]))
      have := h5.card_le_cliqueNum
      simpa using this
    have h5 : lg ((r (k i) + s i : ℕ) : ℝ) ≤ 1 + lg (r (k i)) := by
      have : ((r (k i) + s i : ℕ) : ℝ) ≤ 2 * r (k i) := by
        have := Nat.sqrt_le_self (r (k i))
        exact_mod_cast (by simp only [s]; omega : r (k i) + s i ≤ 2 * r (k i))
      have := lg_mono (by exact_mod_cast (by omega : 0 < r (k i) + s i)) this
      rwa [lg_mul (by norm_num) hr0, lg_two] at this
    have h6 : 0 < lg ((r (k i) + s i : ℕ) : ℝ) := lg_pos (by exact_mod_cast (by omega : 1 < r (k i) + s i))
    have h7 : √(r (k i) : ℝ) - 1 ≤ s i := by linarith [hrs i]
    have h8 : (s i : ℝ) ≤ (G i).cliqueNum := by exact_mod_cast h4
    simp only [Function.comp_apply]
    gcongr
    linarith

end Erdos77RamseyLimit
