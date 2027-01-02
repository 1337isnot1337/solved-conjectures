import Conjectures.AckelsbergRichterStability.Basic
import Conjectures.AckelsbergRichterStability.Cyclic
import Conjectures.AckelsbergRichterStability.Kneser
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# A common intermediate scale and local models

`scales` applies the finite comparison to a family of pairs of sets along the iterated limit.  It
gives lengths `H` that are negligible compared with the sample, much longer than a prescribed
error, and such that almost every start has a cyclic model.
`LocalModel` records the model at a chosen start, `LocalModel.lower` is the resulting lower bound
for the sumset in a window, and `LocalModel.cycIn` verifies the hypotheses of the cyclic input.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

/-- A common intermediate scale for two families of sets. -/
theorem scales (S T : ℕ → Set ℕ) (N : ℕ × ℕ → ℕ)
    (hN : ∀ i, Tendsto (fun s => N (i, s)) nu atTop) (E : ℕ × ℕ → ℝ) (hE0 : ∀ w, 0 ≤ E w)
    (hE : ∀ i, Tendsto (fun s => E (i, s) / N (i, s)) nu (𝓝 0)) (D wit : ℕ → ℕ)
    (hD : ∀ i, 0 < D i) :
    ∃ (H : ℕ × ℕ → ℕ) (bad : ℕ × ℕ → Finset ℕ), (∀ i, Tendsto (fun s => H (i, s)) nu atTop) ∧
      (∀ i, Tendsto (fun s => (H (i, s) : ℝ) / N (i, s)) nu (𝓝 0)) ∧
      (∀ i, Tendsto (fun s => E (i, s) / H (i, s)) nu (𝓝 0)) ∧
      Tendsto (fun w => (#(bad w) : ℝ) / N w) bilim (𝓝 0) ∧
      ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∀ n ∈ Icc 1 (N w), n ∉ bad w → ∃ Q, D w.1 ∣ Q ∧
        H w ≤ Q ∧ (Q : ℝ) ≤ (1 + 1 / ((w.1 : ℝ) + 1)) * H w ∧ ∀ P ⊆ Icc 1 (H w),
          CyclicModel (S w.1) P n (H w) Q (wit w.1) (1 / ((w.1 : ℝ) + 1)) ∧
          CyclicModel (T w.1) P n (H w) Q (wit w.1) (1 / ((w.1 : ℝ) + 1)) := by
  choose K τ₀ hK hcmp using fun i : ℕ =>
    comparison (ε := 1 / ((i : ℝ) + 1)) (by positivity) (D i) (wit i) (hD i)
  set ρ : ℕ × ℕ → ℝ := fun w => √(E w / N w + 1 / N w)
  set τ : ℕ × ℕ → ℕ := fun w => ⌈N w * ρ w⌉₊
  have hNR : ∀ i, Tendsto (fun s => (N (i, s) : ℝ)) nu atTop := fun i =>
    tendsto_natCast_atTop_atTop.comp (hN i)
  have hρ : ∀ i, Tendsto (fun s => ρ (i, s)) nu (𝓝 0) := by
    intro i
    have h1 := (hE i).add ((hNR i).const_div_atTop 1)
    rw [add_zero] at h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at h2
  have hρ0 : ∀ w, 0 ≤ ρ w := fun w => Real.sqrt_nonneg _
  have hρsq : ∀ w, ρ w ^ 2 = E w / N w + 1 / N w := fun w => Real.sq_sqrt (by
    have := hE0 w; positivity)
  have hτle : ∀ w, (τ w : ℝ) ≤ N w * ρ w + 1 := fun w =>
    (Nat.ceil_lt_add_one (by have := hρ0 w; positivity)).le
  have hτge : ∀ w, N w * ρ w ≤ τ w := fun w => Nat.le_ceil _
  have hτtop : ∀ i, Tendsto (fun s => (τ (i, s) : ℝ)) nu atTop := by
    intro i
    refine tendsto_atTop_mono (fun s => hτge (i, s)) ?_
    refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (hNR i))
    filter_upwards [(hN i).eventually_gt_atTop 0] with s hs
    have hs' : (0 : ℝ) < N (i, s) := Nat.cast_pos.2 hs
    rw [Function.comp_apply, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hs'.le (hρ0 _), ?_⟩
    rw [mul_pow, hρsq]
    have h1 : (N (i, s) : ℝ) ^ 2 * (E (i, s) / N (i, s) + 1 / N (i, s))
        = N (i, s) * E (i, s) + N (i, s) := by field_simp
    rw [h1]
    have := mul_nonneg hs'.le (hE0 (i, s))
    linarith
  have hKτ : ∀ i, Tendsto (fun s => (K i * τ (i, s) : ℝ) / N (i, s)) nu (𝓝 0) := by
    intro i
    have h1 := ((hρ i).add ((hNR i).const_div_atTop 1)).const_mul (K i : ℝ)
    rw [add_zero, mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun s => by positivity) ?_ h1
    filter_upwards [(hN i).eventually_gt_atTop 0] with s hs
    have hs' : (0 : ℝ) < N (i, s) := Nat.cast_pos.2 hs
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ hs', add_mul, div_mul_cancel₀ _ hs'.ne']
    linarith [hτle (i, s)]
  have hgood : ∀ i, ∀ᶠ s in (nu : Filter ℕ), τ₀ i ≤ τ (i, s) ∧ K i * τ (i, s) ≤ N (i, s) := by
    intro i
    filter_upwards [(hτtop i).eventually_ge_atTop (τ₀ i : ℝ),
      (hKτ i).eventually_lt_const one_pos, (hN i).eventually_gt_atTop 0] with s h1 h2 h3
    rw [div_lt_one (Nat.cast_pos.2 h3)] at h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.le⟩
  have hex : ∀ w : ℕ × ℕ, ∃ (H : ℕ) (bad : Finset ℕ), (τ₀ w.1 ≤ τ w ∧ K w.1 * τ w ≤ N w) →
      (0 < H ∧ τ w ≤ H ∧ H ≤ K w.1 * τ w ∧ (#bad : ℝ) ≤ 1 / ((w.1 : ℝ) + 1) * N w ∧
        ∀ n ∈ Icc 1 (N w), n ∉ bad → ∃ Q, D w.1 ∣ Q ∧ H ≤ Q ∧
          (Q : ℝ) ≤ (1 + 1 / ((w.1 : ℝ) + 1)) * H ∧ ∀ P ⊆ Icc 1 H,
            CyclicModel (S w.1) P n H Q (wit w.1) (1 / ((w.1 : ℝ) + 1)) ∧
            CyclicModel (T w.1) P n H Q (wit w.1) (1 / ((w.1 : ℝ) + 1))) := by
    intro w
    by_cases h : τ₀ w.1 ≤ τ w ∧ K w.1 * τ w ≤ N w
    · obtain ⟨H, h1, h2, h3, bad, h4, h5⟩ := hcmp w.1 (τ w) h.1 (N w) h.2 (S w.1) (T w.1)
      exact ⟨H, bad, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, ∅, fun h' => (h h').elim⟩
  choose H bad hH using hex
  refine ⟨H, bad, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono' _ ?_ (hτtop i))
    filter_upwards [hgood i] with s hs
    exact_mod_cast (hH (i, s) hs).2.1
  · refine squeeze_zero' (Eventually.of_forall fun s => by positivity) ?_ (hKτ i)
    filter_upwards [hgood i] with s hs
    gcongr
    exact_mod_cast (hH (i, s) hs).2.2.1
  · refine squeeze_zero' (Eventually.of_forall fun s => by
      have := hE0 (i, s); positivity) ?_ (hρ i)
    filter_upwards [hgood i, (hN i).eventually_gt_atTop 0] with s hs hs2
    have hs' : (0 : ℝ) < N (i, s) := Nat.cast_pos.2 hs2
    have h1 := hH (i, s) hs
    have h2 : (τ (i, s) : ℝ) ≤ H (i, s) := by exact_mod_cast h1.2.1
    rw [div_le_iff₀ (Nat.cast_pos.2 h1.1)]
    have h3 := (hτge (i, s)).trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 (hρ0 (i, s))
    have h5 : ρ (i, s) * (N (i, s) * ρ (i, s)) = E (i, s) + 1 := by
      have : ρ (i, s) * (N (i, s) * ρ (i, s)) = N (i, s) * ρ (i, s) ^ 2 := by ring
      rw [this, hρsq]; field_simp
    linarith
  · have h0 : Tendsto (fun w : ℕ × ℕ => 1 / ((w.1 : ℝ) + 1)) bilim (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst_bilim
    refine squeeze_zero' (Eventually.of_forall fun s => by positivity) ?_ h0
    refine eventually_bilim.2 (Eventually.of_forall fun i => ?_)
    filter_upwards [hgood i, (hN i).eventually_gt_atTop 0] with s hs hs2
    rw [div_le_iff₀ (Nat.cast_pos.2 hs2)]
    exact (hH (i, s) hs).2.2.2.1
  · refine eventually_bilim.2 (Eventually.of_forall fun i => ?_)
    filter_upwards [hgood i] with s hs
    exact (hH (i, s) hs).2.2.2.2

section Local

variable {ι : Type*}

/-- A family of cyclic models at starts `n`, with lengths `H` and orders `Q`: the sets `X` and `Y`
are obtained from the window of `S` and from `P` by few deletions, and their cyclic sum lies in
the window of `C` up to few errors. -/
structure LocalModel (W : Filter ι) (H n Q : ι → ℕ) (S C : ι → Set ℕ) (P X Y : ι → Finset ℕ)
    (wit : ι → ℕ) : Prop where
  top : Tendsto H W atTop
  le : ∀ᶠ w in W, H w ≤ Q w
  ratio : Tendsto (fun w => (Q w : ℝ) / H w) W (𝓝 1)
  subX : ∀ᶠ w in W, X w ⊆ window (S w) (n w) (Q w)
  missX : Tendsto (fun w => (#(window (S w) (n w) (Q w) \ X w) : ℝ) / H w) W (𝓝 0)
  subY : ∀ᶠ w in W, Y w ⊆ P w ∧ Y w ⊆ range (Q w)
  missY : Tendsto (fun w => (#(P w \ Y w) : ℝ) / H w) W (𝓝 0)
  keep : ∀ᶠ w in W, ∀ b ∈ P w, b ≤ wit w → b < Q w → b ∈ Y w
  spill : Tendsto (fun w => (#(cyc (Q w) (X w) (Y w) \ window (C w) (n w) (Q w)) : ℝ) / H w) W (𝓝 0)

theorem cyc_mono {Q : ℕ} {X X' Y Y' : Finset ℕ} (h : X ⊆ X') (h' : Y ⊆ Y') :
    cyc Q X Y ⊆ cyc Q X' Y' := image_subset_image (product_subset_product h h')

/-- Choosing a family of models. -/
theorem exists_localModel {W : Filter ι} {H n : ι → ℕ} {S C : ι → Set ℕ} {P : ι → Finset ℕ}
    {wit D : ι → ℕ} {ε : ι → ℝ} (hH : Tendsto H W atTop) (hε : Tendsto ε W (𝓝 0))
    (hP : ∀ᶠ w in W, P w ⊆ Icc 1 (H w)) (hC : ∀ᶠ w in W, S w + (P w : Set ℕ) ⊆ C w)
    (h : ∀ᶠ w in W, ∃ Q, D w ∣ Q ∧ H w ≤ Q ∧ (Q : ℝ) ≤ (1 + ε w) * H w ∧
      CyclicModel (S w) (P w) (n w) (H w) Q (wit w) (ε w)) :
    ∃ (Q : ι → ℕ) (X Y : ι → Finset ℕ), (∀ᶠ w in W, D w ∣ Q w) ∧
      LocalModel W H n Q S C P X Y wit := by
  classical
  choose! Q h1 using fun w (hw : ∃ Q, D w ∣ Q ∧ H w ≤ Q ∧ (Q : ℝ) ≤ (1 + ε w) * H w ∧
      CyclicModel (S w) (P w) (n w) (H w) Q (wit w) (ε w)) => hw
  choose! X h2 Y h3 h4 h5 h6 h7 using fun w (hw : ∃ Q, D w ∣ Q ∧ H w ≤ Q ∧
    (Q : ℝ) ≤ (1 + ε w) * H w ∧ CyclicModel (S w) (P w) (n w) (H w) Q (wit w) (ε w)) =>
      (h1 w hw).2.2.2
  have hH0 : ∀ᶠ w in W, 0 < H w := hH.eventually_gt_atTop 0
  have hHR : Tendsto (fun w => (H w : ℝ)) W atTop := tendsto_natCast_atTop_atTop.comp hH
  have sq : ∀ {f : ι → ℕ}, (∀ᶠ w in W, (f w : ℝ) ≤ ε w * H w) →
      Tendsto (fun w => (f w : ℝ) / H w) W (𝓝 0) := by
    intro f hf
    refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ hε
    filter_upwards [hf, hH0] with w h8 h9
    rwa [div_le_iff₀ (Nat.cast_pos.2 h9)]
  refine ⟨Q, X, fun w => (Y w).filter (· < Q w), h.mono fun w hw => (h1 w hw).1, hH,
    h.mono fun w hw => (h1 w hw).2.1, ?_, h.mono h2, sq (h.mono h5), ?_, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hε.const_add 1) ?_ ?_
    · filter_upwards [h, hH0] with w h8 h9
      rw [le_div_iff₀ (Nat.cast_pos.2 h9), one_mul]
      exact_mod_cast (h1 w h8).2.1
    · filter_upwards [h, hH0] with w h8 h9
      rw [div_le_iff₀ (Nat.cast_pos.2 h9)]
      exact (h1 w h8).2.2.1
  · filter_upwards [h] with w hw
    exact ⟨(filter_subset _ _).trans (h3 w hw), fun y hy => mem_range.2 (mem_filter.1 hy).2⟩
  · have h8 := hε.add (hHR.const_div_atTop 1)
    rw [add_zero] at h8
    refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ h8
    filter_upwards [h, hH0, hP] with w h9 h10 h11
    have h12 : P w \ (Y w).filter (· < Q w) ⊆ (P w \ Y w) ∪ {Q w} := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      by_cases h13 : y ∈ Y w
      · refine mem_union_right _ (mem_singleton.2 ?_)
        have h14 : ¬ y < Q w := fun h => hy2 (mem_filter.2 ⟨h13, h⟩)
        have := (mem_Icc.1 (h11 hy1)).2
        have := (h1 w h9).2.1
        omega
      · exact mem_union_left _ (mem_sdiff.2 ⟨hy1, h13⟩)
    have h13 := (card_le_card h12).trans (card_union_le _ _)
    rw [card_singleton] at h13
    have h14 : (#(P w \ (Y w).filter (· < Q w)) : ℝ) ≤ #(P w \ Y w) + 1 := by exact_mod_cast h13
    have h15 := h6 w h9
    have hHp : (0 : ℝ) < H w := Nat.cast_pos.2 h10
    rw [div_le_iff₀ hHp, add_mul, div_mul_cancel₀ _ hHp.ne']
    linarith
  · filter_upwards [h] with w hw b hb hbw hbQ
    exact mem_filter.2 ⟨h4 w hw b hb hbw, hbQ⟩
  · refine sq ?_
    filter_upwards [h, hC] with w hw hCw
    refine le_trans ?_ (h7 w hw)
    exact_mod_cast card_le_card (sdiff_subset_sdiff (cyc_mono le_rfl (filter_subset _ _))
      (window_mono hCw _ _))

variable {W : Filter ι} {H n Q : ι → ℕ} {S C : ι → Set ℕ} {P X Y : ι → Finset ℕ} {wit : ι → ℕ}

theorem LocalModel.pos (h : LocalModel W H n Q S C P X Y wit) : ∀ᶠ w in W, 0 < H w :=
  h.top.eventually_gt_atTop 0

theorem LocalModel.topQ (h : LocalModel W H n Q S C P X Y wit) : Tendsto Q W atTop :=
  tendsto_atTop_mono' _ h.le h.top

/-- Densities may be normalized by `H` or by `Q`. -/
theorem LocalModel.rescale (h : LocalModel W H n Q S C P X Y wit) {f : ι → ℝ} {l : ℝ} :
    Tendsto (fun w => f w / H w) W (𝓝 l) ↔ Tendsto (fun w => f w / Q w) W (𝓝 l) := by
  constructor
  · intro hf
    have h1 := hf.mul (h.ratio.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [h.pos, h.le] with w h2 h3
    have a : (H w : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
    have b : (Q w : ℝ) ≠ 0 := by exact_mod_cast (h2.trans_le h3).ne'
    field_simp
  · intro hf
    have h1 := hf.mul h.ratio
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [h.pos, h.le] with w h2 h3
    have a : (H w : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
    have b : (Q w : ℝ) ≠ 0 := by exact_mod_cast (h2.trans_le h3).ne'
    field_simp

theorem LocalModel.gap (h : LocalModel W H n Q S C P X Y wit) :
    Tendsto (fun w => ((Q w : ℝ) - H w) / H w) W (𝓝 0) := by
  have := h.ratio.sub_const 1
  rw [sub_self] at this
  refine this.congr' ?_
  filter_upwards [h.pos] with w h2
  have a : (H w : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  field_simp

theorem LocalModel.window_lim (h : LocalModel W H n Q S C P X Y wit) {U : ι → Set ℕ} {l : ℝ}
    (hU : Tendsto (fun w => (#(window (U w) (n w) (H w)) : ℝ) / H w) W (𝓝 l)) :
    Tendsto (fun w => (#(window (U w) (n w) (Q w)) : ℝ) / H w) W (𝓝 l) := by
  have h1 := hU.add h.gap
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hU h1 ?_ ?_
  · filter_upwards [h.le] with w h2
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast (card_window_mono_right h2).1
  · filter_upwards [h.le] with w h2
    rw [← add_div]
    gcongr
    have := (card_window_mono_right (S := U w) (n := n w) h2).2
    rw [← Nat.cast_sub h2]
    exact_mod_cast this

theorem LocalModel.limX (h : LocalModel W H n Q S C P X Y wit) {a : ℝ}
    (ha : Tendsto (fun w => (#(window (S w) (n w) (H w)) : ℝ) / H w) W (𝓝 a)) :
    Tendsto (fun w => (#(X w) : ℝ) / Q w) W (𝓝 a) := by
  refine h.rescale.1 ?_
  have h1 := (h.window_lim ha).sub h.missX
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [h.subX] with w h2
  rw [← sub_div, card_sdiff_of_subset h2, Nat.cast_sub (card_le_card h2)]
  ring

theorem LocalModel.limY (h : LocalModel W H n Q S C P X Y wit) {b : ℝ}
    (hb : Tendsto (fun w => (#(P w) : ℝ) / H w) W (𝓝 b)) :
    Tendsto (fun w => (#(Y w) : ℝ) / Q w) W (𝓝 b) := by
  refine h.rescale.1 ?_
  have h1 := hb.sub h.missY
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [h.subY] with w h2
  rw [← sub_div, card_sdiff_of_subset h2.1, Nat.cast_sub (card_le_card h2.1)]
  ring

/-- The cyclic sum is at most the window of the sumset, up to a small error. -/
theorem LocalModel.sum_le (h : LocalModel W H n Q S C P X Y wit) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in W, (#(cyc (Q w) (X w) (Y w)) : ℝ) ≤ #(window (C w) (n w) (H w)) + ε * H w := by
  filter_upwards [h.spill.eventually_lt_const (half_pos hε), h.gap.eventually_lt_const (half_pos hε),
    h.pos, h.le] with w h1 h2 h3 h4
  have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h3
  rw [div_lt_iff₀ hH] at h1 h2
  have h5 : #(cyc (Q w) (X w) (Y w)) ≤ #(window (C w) (n w) (Q w))
      + #(cyc (Q w) (X w) (Y w) \ window (C w) (n w) (Q w)) := by
    have h := card_le_card (subset_union_right (s₁ := window (C w) (n w) (Q w))
      (s₂ := cyc (Q w) (X w) (Y w)))
    rw [← union_sdiff_self_eq_union] at h
    exact h.trans (card_union_le _ _)
  have h6 := (card_window_mono_right (S := C w) (n := n w) h4).2
  have h7 : (#(cyc (Q w) (X w) (Y w)) : ℝ) ≤ #(window (C w) (n w) (H w)) + (Q w - H w)
      + #(cyc (Q w) (X w) (Y w) \ window (C w) (n w) (Q w)) := by
    rw [← Nat.cast_sub h4]; exact_mod_cast h5.trans (by omega)
  linarith

/-- **The local lower bound.** -/
theorem LocalModel.lower (h : LocalModel W H n Q S C P X Y wit) {a b : ℝ}
    (ha : Tendsto (fun w => (#(window (S w) (n w) (H w)) : ℝ) / H w) W (𝓝 a)) (ha0 : 0 < a)
    (hb : Tendsto (fun w => (#(P w) : ℝ) / H w) W (𝓝 b)) (hab : a + b ≤ 1)
    (hm : ∀ q > 0, ∀ᶠ w in W, q ∣ Q w → ∀ r < q, ∃ y ∈ Y w, y % q = r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in W, (a + b - ε) * Q w ≤ #(cyc (Q w) (X w) (Y w)) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (3 / ε)
  have hD0 : (0 : ℝ) < D := lt_trans (by positivity) hD
  have hm' := eventually_forall_lt (W := W) (p := fun w q => 0 < q → q ∣ Q w →
    ∀ r < q, ∃ y ∈ Y w, y % q = r) (D + 1) (fun q _ => by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · exact Eventually.of_forall fun w h => by omega
      · exact (hm q h0).mono fun w hw _ => hw)
  filter_upwards [(h.limX ha).eventually_const_lt (show max 0 (a - ε / 3) < a from
    max_lt ha0 (by linarith)), (h.limY hb).eventually_const_lt (show b - ε / 3 < b by linarith),
    h.pos, h.le, h.subX, h.subY, hm'] with w h1 h2 h3 h4 h5 h6 h7
  have hQ0 := h3.trans_le h4
  have hQ : (0 : ℝ) < Q w := Nat.cast_pos.2 hQ0
  have h8 := (le_max_left _ _).trans_lt h1
  have h9 := (le_max_right _ _).trans_lt h1
  rw [lt_div_iff₀ hQ] at h2 h8 h9
  rw [zero_mul] at h8
  have h10 : X w ⊆ range (Q w) := h5.trans (window_subset_range _ _ _)
  have h11 := kneser_lower hQ0 (Nat.cast_pos.1 hD0) h10 h6.2 (card_pos.1 (by exact_mod_cast h8))
    fun q hq hqD hqQ => h7 q (by omega) hq hqQ
  refine le_trans (le_min ?_ ?_) h11
  · nlinarith
  · have h12 : (Q w : ℝ) / D ≤ ε / 3 * Q w := by
      rw [div_le_iff₀ hD0]
      rw [div_lt_iff₀ hε] at hD
      nlinarith
    linarith

/-- The hypotheses of the cyclic input at a start where the sumset is not too large. -/
theorem LocalModel.cycIn [W.NeBot] (h : LocalModel W H n Q S C P X Y wit) {a b : ℝ}
    (ha : Tendsto (fun w => (#(window (S w) (n w) (H w)) : ℝ) / H w) W (𝓝 a))
    (hb : Tendsto (fun w => (#(P w) : ℝ) / H w) W (𝓝 b))
    (hm : ∀ q > 0, ∀ᶠ w in W, q ∣ Q w → ∀ r < q, ∃ y ∈ Y w, y % q = r)
    (hc : ∀ ε > 0, ∀ᶠ w in W, (#(window (C w) (n w) (H w)) : ℝ) ≤ (a + b + ε) * H w) :
    CycIn W Q X Y a b := by
  refine ⟨h.topQ, h.subX.mono fun w hw => hw.trans (window_subset_range _ _ _),
    h.subY.mono fun w hw => hw.2, h.limX ha, h.limY hb, fun ε hε => ?_, hm⟩
  have hab : 0 ≤ a + b := add_nonneg
    (ge_of_tendsto ha (Eventually.of_forall fun w => by positivity))
    (ge_of_tendsto hb (Eventually.of_forall fun w => by positivity))
  filter_upwards [hc _ (half_pos hε), h.sum_le (half_pos hε), h.le] with w h1 h2 h3
  have h4 : (H w : ℝ) ≤ Q w := by exact_mod_cast h3
  nlinarith

end Local

end AckelsbergRichterStability
