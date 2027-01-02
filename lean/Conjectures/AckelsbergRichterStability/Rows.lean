import Conjectures.AckelsbergRichterStability.Scales
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Families with vanishing excess

`Rows` is a family of pairs `A i`, `B i` of fixed densities with sample lengths `N (i, s)` such
that the density excess of the sumsets tends to zero in the iterated limit.  `Rows.exists_scale`
chooses the intermediate scale, and `Scale.exists_typical` chooses starts at which the sumset has
the expected local density.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

/-- A family of pairs whose excess tends to zero in the iterated limit. -/
structure Rows (α β : ℝ) (A B : ℕ → Set ℕ) (N : ℕ × ℕ → ℕ) : Prop where
  hα : 0 < α
  hβ : 0 < β
  hσ : α + β < 1
  posA : ∀ i, 0 ∉ A i
  posB : ∀ i, 0 ∉ B i
  densA : ∀ i, HasDensity (A i) α
  densB : ∀ i, HasDensity (B i) β
  meets : ∀ i, MeetsAll (B i)
  top : ∀ i, Tendsto (fun s => N (i, s)) nu atTop
  sum : Tendsto (fun w => dens (A w.1 + B w.1) (N w)) bilim (𝓝 (α + β))

open Classical in
/-- The elements of `S` in `[1, L]`. -/
noncomputable def pre (S : Set ℕ) (L : ℕ) : Finset ℕ := (Icc 1 L).filter fun n => n ∈ S

theorem mem_pre {S : Set ℕ} {L n : ℕ} : n ∈ pre S L ↔ (1 ≤ n ∧ n ≤ L) ∧ n ∈ S := by
  simp [pre]

theorem card_pre (S : Set ℕ) (L : ℕ) : #(pre S L) = cnt S L := rfl

/-- The data of a common intermediate scale for a family. -/
structure Scale (α β : ℝ) (A B : ℕ → Set ℕ) (N H : ℕ × ℕ → ℕ) (wit : ℕ → ℕ)
    (bad : ℕ × ℕ → Finset ℕ) : Prop where
  row : ∀ i, Tendsto (fun s => H (i, s)) nu atTop
  rowSmall : ∀ i, Tendsto (fun s => (H (i, s) : ℝ) / N (i, s)) nu (𝓝 0)
  rowA : ∀ i, Tendsto (fun s => disc (A i) α (N (i, s)) / H (i, s)) nu (𝓝 0)
  discB : Tendsto (fun w => disc (B w.1) β (N w) / H w) bilim (𝓝 0)
  badLim : Tendsto (fun w => (#(bad w) : ℝ) / N w) bilim (𝓝 0)
  model : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∀ n ∈ Icc 1 (N w), n ∉ bad w → ∃ Q,
    w.1.factorial ∣ Q ∧ H w ≤ Q ∧ (Q : ℝ) ≤ (1 + 1 / ((w.1 : ℝ) + 1)) * H w ∧
      ∀ P ⊆ Icc 1 (H w), CyclicModel (A w.1) P n (H w) Q (wit w.1) (1 / ((w.1 : ℝ) + 1)) ∧
        CyclicModel (B w.1) P n (H w) Q (wit w.1) (1 / ((w.1 : ℝ) + 1))
  witness : ∀ i q, 0 < q → q ≤ i → ∀ r < q, ∃ b ∈ B i, 1 ≤ b ∧ b ≤ wit i ∧ b % q = r

/-- Representatives of all classes of bounded modulus are bounded. -/
theorem exists_witness {S : Set ℕ} (hS : MeetsAll S) (h0 : 0 ∉ S) (i : ℕ) :
    ∃ w : ℕ, ∀ q, 0 < q → q ≤ i → ∀ r < q, ∃ b ∈ S, 1 ≤ b ∧ b ≤ w ∧ b % q = r := by
  have h : ∀ q r : ℕ, ∃ b, 0 < q → r < q → b ∈ S ∧ b % q = r := by
    intro q r
    by_cases hq : 0 < q
    · obtain ⟨b, hb, hb'⟩ := hS q hq r
      exact ⟨b, fun _ hr => ⟨hb, by rw [hb', Nat.mod_eq_of_lt hr]⟩⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose b hb using h
  refine ⟨(range (i + 1) ×ˢ range (i + 1)).sup fun p => b p.1 p.2, fun q hq hqi r hr => ?_⟩
  refine ⟨b q r, (hb q r hq hr).1, ?_, ?_, (hb q r hq hr).2⟩
  · rw [Nat.one_le_iff_ne_zero]
    intro h
    exact h0 (h ▸ (hb q r hq hr).1)
  · exact le_sup (f := fun p : ℕ × ℕ => b p.1 p.2) (b := (q, r))
      (mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩)

variable {α β : ℝ} {A B : ℕ → Set ℕ} {N : ℕ × ℕ → ℕ}

theorem Rows.exists_scale (R : Rows α β A B N) : ∃ H wit bad, Scale α β A B N H wit bad := by
  choose wit hwit using fun i => exists_witness (R.meets i) (R.posB i) i
  obtain ⟨H, bad, h1, h2, h3, h4, h5⟩ := scales A B N R.top
    (fun w => disc (A w.1) α (N w) + disc (B w.1) β (N w))
    (fun w => add_nonneg (disc_nonneg _ _ _) (disc_nonneg _ _ _)) (fun i => by
      have := ((tendsto_disc (R.densA i)).comp (R.top i)).add
        ((tendsto_disc (R.densB i)).comp (R.top i))
      rw [add_zero] at this
      exact this.congr fun s => (add_div _ _ _).symm) (fun i => i.factorial) wit
    fun i => i.factorial_pos
  refine ⟨H, wit, bad, h1, h2, ?_, ?_, h4, h5, hwit⟩
  · refine fun i => squeeze_zero (fun s => div_nonneg (disc_nonneg _ _ _) (Nat.cast_nonneg _))
      (fun s => ?_) (h3 i)
    gcongr
    linarith [disc_nonneg (B i) β (N (i, s))]
  · refine tendsto_bilim_of_rows fun i => squeeze_zero
      (fun s => div_nonneg (disc_nonneg _ _ _) (Nat.cast_nonneg _)) (fun s => ?_) (h3 i)
    gcongr
    linarith [disc_nonneg (A i) α (N (i, s))]

variable {H : ℕ × ℕ → ℕ} {wit : ℕ → ℕ} {bad : ℕ × ℕ → Finset ℕ}

theorem Rows.Ntop (R : Rows α β A B N) : Tendsto N bilim atTop := tendsto_bilim_of_rows R.top

theorem Scale.top (S : Scale α β A B N H wit bad) : Tendsto H bilim atTop :=
  tendsto_bilim_of_rows S.row

theorem Scale.pos (S : Scale α β A B N H wit bad) : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 0 < H w :=
  S.top.eventually_gt_atTop 0

theorem Scale.small (S : Scale α β A B N H wit bad) :
    Tendsto (fun w => (H w : ℝ) / N w) bilim (𝓝 0) := tendsto_bilim_of_rows S.rowSmall

theorem Scale.discA (S : Scale α β A B N H wit bad) :
    Tendsto (fun w => disc (A w.1) α (N w) / H w) bilim (𝓝 0) := tendsto_bilim_of_rows S.rowA

/-- The scale is smaller than any fixed proportion of the sample. -/
theorem Scale.lt (S : Scale α β A B N H wit bad) (R : Rows α β A B N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), (H w : ℝ) < ε * N w := by
  filter_upwards [S.small.eventually_lt_const hε, R.Ntop.eventually_gt_atTop 0] with w h1 h2
  rwa [div_lt_iff₀ (Nat.cast_pos.2 h2)] at h1

/-- Uniform distribution of a family of sets in windows. -/
theorem window_lim {S : ℕ → Set ℕ} {d : ℝ} {n L : ℕ × ℕ → ℕ}
    (h : Tendsto (fun w => disc (S w.1) d (N w) / H w) bilim (𝓝 0))
    (hn : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 1 ≤ n w ∧ n w + L w ≤ 2 * N w + 1) :
    Tendsto (fun w => ((#(window (S w.1) (n w) (L w)) : ℝ) - d * L w) / H w) bilim (𝓝 0) := by
  have h1 := h.const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hn] with w h2
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (card_window_disc h2.1 h2.2) (Nat.cast_nonneg _)

theorem prefix_lim {S : ℕ → Set ℕ} {d : ℝ} {L : ℕ × ℕ → ℕ}
    (h : Tendsto (fun w => disc (S w.1) d (N w) / H w) bilim (𝓝 0))
    (hn : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), L w ≤ 2 * N w) :
    Tendsto (fun w => ((#(pre (S w.1) (L w)) : ℝ) - d * L w) / H w) bilim (𝓝 0) := by
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hn] with w h2
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (le_disc h2) (Nat.cast_nonneg _)

theorem lim_of_sub {f : ℕ × ℕ → ℝ} {d : ℝ} (hpos : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 0 < H w)
    (h : Tendsto (fun w => (f w - d * H w) / H w) bilim (𝓝 0)) :
    Tendsto (fun w => f w / H w) bilim (𝓝 d) := by
  have h1 := h.add_const d
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hpos] with w h2
  have : (H w : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  field_simp; ring

/-- The cyclic model for the window of the first set and the prefix of the second. -/
theorem Scale.exists_model (S : Scale α β A B N H wit bad) (R : Rows α β A B N) {n : ℕ × ℕ → ℕ}
    (hn : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), n w ∈ Icc 1 (N w) ∧ n w ∉ bad w) :
    ∃ Q X Y, LocalModel bilim H n Q (fun w => A w.1) (fun w => A w.1 + B w.1)
        (fun w => pre (B w.1) (H w)) X Y (fun w => wit w.1) ∧
      (∀ q > 0, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), q ∣ Q w ∧ ∀ r < q, ∃ y ∈ Y w, y % q = r) ∧
      Tendsto (fun w => (#(window (A w.1) (n w) (H w)) : ℝ) / H w) bilim (𝓝 α) ∧
      Tendsto (fun w => (#(pre (B w.1) (H w)) : ℝ) / H w) bilim (𝓝 β) := by
  have hHN := S.lt R one_pos
  have hP : ∀ w, pre (B w.1) (H w) ⊆ Icc 1 (H w) := fun w b hb =>
    mem_Icc.2 (mem_pre.1 hb).1
  have hε : Tendsto (fun w : ℕ × ℕ => 1 / ((w.1 : ℝ) + 1)) bilim (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst_bilim
  obtain ⟨Q, X, Y, h1, h2⟩ := exists_localModel (W := (bilim : Filter (ℕ × ℕ))) (n := n)
    (S := fun w => A w.1) (C := fun w => A w.1 + B w.1) (P := fun w => pre (B w.1) (H w))
    (wit := fun w => wit w.1) (D := fun w => w.1.factorial) S.top hε (Eventually.of_forall hP)
    (Eventually.of_forall fun w => Set.add_subset_add_left fun b hb => (mem_pre.1 hb).2) (by
      filter_upwards [S.model, hn] with w h3 h4
      obtain ⟨Q, a1, a2, a3, a4⟩ := h3 _ h4.1 h4.2
      exact ⟨Q, a1, a2, a3, (a4 _ (hP w)).1⟩)
  refine ⟨Q, X, Y, h2, fun q hq => ?_, ?_, ?_⟩
  · have hwH : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), wit w.1 < H w :=
      eventually_bilim.2 (Eventually.of_forall fun i => (S.row i).eventually_gt_atTop (wit i))
    filter_upwards [h1, h2.keep, tendsto_fst_bilim.eventually_ge_atTop q, hwH, h2.le]
      with w h3 h4 h5 h6 h7
    refine ⟨(Nat.dvd_factorial hq h5).trans h3, fun r hr => ?_⟩
    obtain ⟨b, hb, b1, b2, b3⟩ := S.witness w.1 q hq h5 r hr
    exact ⟨b, h4 b (mem_pre.2 ⟨⟨b1, b2.trans h6.le⟩, hb⟩) b2 (by omega), b3⟩
  · refine lim_of_sub S.pos (window_lim S.discA ?_)
    filter_upwards [hn, hHN] with w h3 h4
    have := mem_Icc.1 h3.1
    have : H w < N w := by rw [one_mul] at h4; exact_mod_cast h4
    omega
  · refine lim_of_sub S.pos (prefix_lim S.discB ?_)
    filter_upwards [hHN] with w h4
    have : H w < N w := by rw [one_mul] at h4; exact_mod_cast h4
    omega

/-- At every good start the sumset has at least the expected local density. -/
theorem Scale.lower (S : Scale α β A B N H wit bad) (R : Rows α β A B N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∀ n ∈ {n | n ∈ Icc 1 (N w) ∧ n ∉ bad w},
      (α + β - ε) * H w ≤ #(window (A w.1 + B w.1) n (H w)) := by
  refine eventually_forall_of_choice bilim (p := fun w n =>
    (α + β - ε) * H w ≤ #(window (A w.1 + B w.1) n (H w))) fun n hn => ?_
  obtain ⟨Q, X, Y, M, hm, ha, hb⟩ := S.exists_model R hn
  filter_upwards [M.lower ha R.hα hb R.hσ.le (fun q hq => (hm q hq).mono fun w h _ => h.2)
    (half_pos hε), M.sum_le (half_pos hε), M.le] with w h1 h2 h3
  rcases le_or_gt (α + β - ε) 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · have h4 : (H w : ℝ) ≤ Q w := by exact_mod_cast h3
    have h5 : (α + β - ε / 2) * H w ≤ (α + β - ε / 2) * Q w :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    linarith

open Classical in
/-- Almost every start is good and has the expected local density. -/
theorem Scale.typical (S : Scale α β A B N H wit bad) (R : Rows α β A B N) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun w => (#((Icc 1 (N w)).filter fun n => n ∈ bad w ∨
      ε * H w < |(#(window (A w.1 + B w.1) n (H w)) : ℝ) - (α + β) * H w|) : ℝ) / N w)
      bilim (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro κ hκ
  set η := min (ε / 2) (κ * ε / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ κ * ε / 8 := min_le_right _ _
  filter_upwards [S.lower R hη, S.small.eventually_lt_const hη,
    R.sum.eventually_lt_const (show α + β < α + β + η by linarith),
    S.badLim.eventually_lt_const (show 0 < min η (κ / 4) from lt_min hη (by positivity)), S.pos,
    R.Ntop.eventually_gt_atTop 0] with w h1 h2 h3 h4 h5 h6
  have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h5
  have hN : (0 : ℝ) < N w := Nat.cast_pos.2 h6
  have h4a := h4.trans_le (min_le_left _ _)
  have h4b := h4.trans_le (min_le_right _ _)
  rw [div_lt_iff₀ hN] at h2 h4a h4b
  set C := A w.1 + B w.1
  set σ := α + β
  have hσ0 : 0 < σ := add_pos R.hα R.hβ
  have hσ1 : σ < 1 := R.hσ
  set big := (Icc 1 (N w)).filter fun n => n ∉ bad w ∧
    ε * H w < |(#(window C n (H w)) : ℝ) - σ * H w|
  have hsub : ((Icc 1 (N w)).filter fun n => n ∈ bad w ∨
      ε * H w < |(#(window C n (H w)) : ℝ) - σ * H w|) ⊆ bad w ∪ big := by
    intro n hn
    obtain ⟨a, b⟩ := mem_filter.1 hn
    by_cases hb : n ∈ bad w
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_filter.2 ⟨a, hb, b.resolve_left hb⟩)
  have hbig : ∀ n ∈ big, (σ + ε) * H w < #(window C n (H w)) := by
    intro n hn
    obtain ⟨a, b, c⟩ := mem_filter.1 hn
    have h7 := h1 n ⟨a, b⟩
    rcases lt_abs.1 c with h8 | h8
    · linarith
    · nlinarith
  have hmean : (∑ n ∈ Icc 1 (N w), (#(window C n (H w)) : ℝ)) ≤ H w * (cnt C (N w) + H w) := by
    exact_mod_cast (sum_windows C (N w) (H w)).1
  have hlow : ∀ n ∈ Icc 1 (N w), (σ - η) * H w + (if n ∈ big then ε * H w else 0)
      - (if n ∈ bad w then (H w : ℝ) else 0) ≤ #(window C n (H w)) := by
    intro n hn
    have h0 : (0 : ℝ) ≤ #(window C n (H w)) := Nat.cast_nonneg _
    by_cases hb : n ∈ bad w
    · have : n ∉ big := fun h => (mem_filter.1 h).2.1 hb
      rw [ite_eq_left hb, ite_eq_right this]
      nlinarith
    · rw [ite_eq_right hb]
      by_cases hg : n ∈ big
      · rw [ite_eq_left hg]
        have := hbig n hg
        nlinarith
      · rw [ite_eq_right hg]
        have := h1 n ⟨hn, hb⟩
        linarith
  have hsum := sum_le_sum hlow
  rw [sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have e1 : (Icc 1 (N w)).filter (fun n => n ∈ big) = big := by
    rw [filter_mem_eq_inter, inter_eq_right]; exact filter_subset _ _
  have e2 : (#((Icc 1 (N w)).filter fun n => n ∈ bad w) : ℝ) ≤ #(bad w) := by
    exact_mod_cast card_le_card fun n hn => (mem_filter.1 hn).2
  rw [e1] at hsum
  have h7 : (cnt C (N w) : ℝ) ≤ (σ + η) * N w := by
    rw [cnt_eq_dens]; gcongr
  have h8 : (#big : ℝ) * (ε * H w) ≤ 4 * η * N w * H w := by
    have a1 : (#((Icc 1 (N w)).filter fun n => n ∈ bad w) : ℝ) * H w ≤ η * N w * H w := by
      gcongr; linarith
    have a2 : H w * ((cnt C (N w) : ℝ) + H w) ≤ H w * ((σ + η) * N w + η * N w) := by
      gcongr
    nlinarith
  have h9 : (#big : ℝ) * ε ≤ 4 * η * N w := by
    have : (#big : ℝ) * ε * H w ≤ 4 * η * N w * H w := by linarith
    exact le_of_mul_le_mul_right this hH
  have h10 : (#big : ℝ) ≤ κ / 2 * N w := by
    have : (#big : ℝ) * ε ≤ κ / 2 * N w * ε := by
      refine h9.trans ?_
      have := mul_le_mul_of_nonneg_right hη2 hN.le
      linarith
    exact le_of_mul_le_mul_right this hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hN]
  have h11 : (#((Icc 1 (N w)).filter fun n => n ∈ bad w ∨
      ε * H w < |(#(window C n (H w)) : ℝ) - σ * H w|) : ℝ) ≤ #(bad w) + #big := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have := mul_pos hκ hN
  linarith

/-- Starts in the first quarter of the sample, outside a prescribed negligible set, at which the
sumset has the expected local density. -/
theorem Scale.exists_typical (S : Scale α β A B N H wit bad) (R : Rows α β A B N)
    {excl : ℕ → ℕ × ℕ → Finset ℕ} (hmono : ∀ k l w, k ≤ l → excl k w ⊆ excl l w)
    (hex : ∀ k, Tendsto (fun w => (#(excl k w) : ℝ) / N w) bilim (𝓝 0)) :
    ∃ n : ℕ × ℕ → ℕ, (∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 1 ≤ n w ∧ 4 * n w ≤ N w ∧ n w ∉ bad w) ∧
      (∀ k, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), n w ∉ excl k w) ∧
      Tendsto (fun w => (#(window (A w.1 + B w.1) (n w) (H w)) : ℝ) / H w) bilim (𝓝 (α + β)) := by
  classical
  have hR := diag_exists (W := (bilim : Filter (ℕ × ℕ))) (X := ℕ) (idx := N)
    (R := fun k w n => (1 ≤ n ∧ 4 * n ≤ N w ∧ n ∉ bad w) ∧ n ∉ excl k w ∧
      |(#(window (A w.1 + B w.1) n (H w)) : ℝ) - (α + β) * H w| ≤ 1 / ((k : ℝ) + 1) * H w)
    R.Ntop (fun k l w n hkl h => ⟨h.1, fun h' => h.2.1 (hmono k l w hkl h'), h.2.2.trans (by
      gcongr)⟩) (fun k => by
      have h1 := (S.typical R (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)).add (hex k)
      rw [add_zero] at h1
      filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num),
        R.Ntop.eventually_ge_atTop 100] with w h2 h3
      have hN : (0 : ℝ) < N w := Nat.cast_pos.2 (by omega)
      by_contra hcon
      push Not at hcon
      set T := (Icc 1 (N w)).filter fun n => n ∈ bad w ∨
        1 / ((k : ℝ) + 1) * H w < |(#(window (A w.1 + B w.1) n (H w)) : ℝ) - (α + β) * H w|
      have h4 : Icc 1 (N w / 4) ⊆ T ∪ excl k w := by
        intro n hn
        have hn := mem_Icc.1 hn
        by_contra h5
        rw [mem_union, not_or] at h5
        have h6 : n ∈ Icc 1 (N w) := mem_Icc.2 (by omega)
        have h7 : ¬ (n ∈ bad w ∨ 1 / ((k : ℝ) + 1) * H w
            < |(#(window (A w.1 + B w.1) n (H w)) : ℝ) - (α + β) * H w|) := fun h =>
          h5.1 (mem_filter.2 ⟨h6, h⟩)
        rw [not_or] at h7
        exact h7.2 (hcon n ⟨hn.1, by omega, h7.1⟩ h5.2)
      have h5 := (card_le_card h4).trans (card_union_le _ _)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h5
      have h6 : N w ≤ 8 * (N w / 4) := by omega
      have h7 : (N w : ℝ) ≤ 8 * (#T + #(excl k w)) := by
        exact_mod_cast h6.trans (Nat.mul_le_mul_left 8 h5)
      rw [← add_div, div_lt_iff₀ hN] at h2
      linarith)
  obtain ⟨n, hn⟩ := hR
  refine ⟨n, (hn 0).mono fun w h => h.1, fun k => (hn k).mono fun w h => h.2.1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hn k, S.pos] with w h1 h2
  have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h2
  rw [Real.dist_eq]
  have : (#(window (A w.1 + B w.1) (n w) (H w)) : ℝ) / H w - (α + β)
      = (#(window (A w.1 + B w.1) (n w) (H w)) - (α + β) * H w) / H w := by field_simp
  rw [this, abs_div, abs_of_pos hH]
  refine lt_of_le_of_lt ?_ hk
  rw [div_le_iff₀ hH]
  exact h1.2.2

end AckelsbergRichterStability
