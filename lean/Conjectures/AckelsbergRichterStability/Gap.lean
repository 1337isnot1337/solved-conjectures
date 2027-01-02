import Conjectures.AckelsbergRichterStability.Prefixes

/-!
# The gap and the prefixes, continued

`Arcs.sum_gap` bounds the total length of the gaps translated by all small elements of the first
set, and `Arcs.prefixes` deduces that the first prefix lies in one arc of one class, and that the
exceptional part of the second prefix lies in the arc of the window.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

variable {α β : ℝ} {A B : ℕ → Set ℕ} {N H n L : ℕ × ℕ → ℕ} {wit : ℕ → ℕ}
  {bad : ℕ × ℕ → Finset ℕ} {h x y : ℕ} {θ : ℕ × ℕ → 𝕋} {c e : 𝕋}

/-- The class complementary to `r` with respect to the sum `z`. -/
theorem compl_class {h z r : ℕ} (hz : z < h) (hr : r < h) :
    (z + h - r) % h < h ∧ (r + (z + h - r) % h) % h = z ∧
      (z + h - (z + h - r) % h) % h = r := by
  rcases le_or_gt r z with h1 | h1
  · have e : (z + h - r) % h = z - r := by
      rw [show z + h - r = z - r + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel' h1, Nat.mod_eq_of_lt hz]
    · rw [show z + h - (z - r) = r + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have e : (z + h - r) % h = z + h - r := Nat.mod_eq_of_lt (by omega)
    rw [e]
    refine ⟨by omega, ?_, ?_⟩
    · rw [show r + (z + h - r) = z + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
    · rw [show z + h - (z + h - r) = r by omega, Nat.mod_eq_of_lt hr]

/-- The center of the gap. -/
noncomputable def gapCenter (c e : 𝕋) : 𝕋 := c + e + ((1 / 2 : ℝ) : 𝕋)

/-- The translates of the gap by the limiting phases of the class `r`. -/
def gapSet (w₀ : ℝ) (g : 𝕋) (D : Set 𝕋) : Set 𝕋 :=
  Metric.thickening (w₀ / 2) ((fun φ => g - φ) '' D)

/-- A phase of the sumset in the gap is exceptional. -/
theorem in_gap {c e p : 𝕋} {w₀ ε : ℝ} (h : ‖p - gapCenter c e‖ < w₀ / 2 - ε) :
    (1 - w₀) / 2 + ε < ‖p - (c + e)‖ := by
  rw [gapCenter, ← sub_sub, dist_half] at h
  linarith

open Classical in
/-- Few elements `n + t` of the second set have a phase in a translated gap. -/
theorem Arcs.few_in_gap (D : Arcs α β A B H n h x y θ c e)
    (P : Prefix α A N H L h θ) {r r' : ℕ} (hrr : (r + r') % h = (x + y) % h)
    (φ : 𝕋) (hφ : φ ∈ clus bilim (part A L h r) θ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun w => (#((cls 0 (H w) h r').filter fun t => n w + t ∈ B w.1 ∧
      ‖t • θ w - (gapCenter c e - φ)‖ < (1 - (h * α + (h * β - h + 1))) / 2 - κ) : ℝ) / H w) bilim
      (𝓝 0) := by
  have h0 := (D.outC (κ / 2) (half_pos hκ)).add P.small
  rw [add_zero] at h0
  refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ h0
  filter_upwards [hφ (κ / 2) (half_pos hκ)] with w ⟨a, ha, haφ⟩
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have ha' := mem_part.1 ha
  have hcard : #((cls 0 (H w) h r').filter fun t => n w + t ∈ B w.1 ∧
      ‖t • θ w - (gapCenter c e - φ)‖ < (1 - (h * α + (h * β - h + 1))) / 2 - κ)
      ≤ #(((window (A w.1 + B w.1) (n w) (H w)).filter fun t => t % h = (x + y) % h ∧
        ¬ ‖t • θ w - (c + e)‖ ≤ (h * α + (h * β - h + 1)) / 2 + κ / 2)
          ∪ Ico (H w) (H w + L w)) := by
    refine card_le_card_of_injOn (fun t => t + a) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
    intro t ht
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨h4, h5⟩ := mem_cls.1 h1
    refine mem_coe.2 ?_
    change t + a ∈ _
    by_cases h6 : t + a < H w
    · refine mem_union_left _ (mem_filter.2 ⟨mem_window.2 ⟨h6, ?_⟩, ?_, ?_⟩)
      · exact Set.mem_add.2 ⟨a, ha'.1.2, n w + t, h2, by ring⟩
      · rw [← hrr, Nat.add_mod, h5, ha'.2, add_comm]
      · rw [not_le]
        have h7 : ‖(t + a) • θ w - gapCenter c e‖
            < (1 - (h * α + (h * β - h + 1))) / 2 - κ / 2 := by
          have : (t + a) • θ w - gapCenter c e
              = (t • θ w - (gapCenter c e - φ)) + (a • θ w - φ) := by
            rw [add_nsmul]; abel
          rw [this]
          exact (norm_add_le _ _).trans_lt (by linarith)
        have := in_gap h7
        linarith
    · exact mem_union_right _ (mem_Ico.2 (by omega))
  have := hcard.trans (card_union_le _ _)
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
  exact_mod_cast this

/-- **The translated gaps fit in the complement of the second set.** -/
theorem Arcs.sum_gap (D : Arcs α β A B H n h x y θ c e) (B0 : Base α β A B N H n h x y)
    (S : Scale α β A B N H wit bad) (R : Rows α β A B N) (P : Prefix α A N H L h θ) :
    ∑ r ∈ range h, len (gapSet (1 - (h * α + (h * β - h + 1))) (gapCenter c e)
      (clus bilim (part A L h r) θ)) ≤ h * (1 - β) := by
  classical
  have hh : 0 < h := by have := B0.hx; omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  set w₀ := 1 - (h * α + (h * β - h + 1))
  set g := gapCenter c e
  set l : ℕ → ℝ := fun r => len (gapSet w₀ g (clus bilim (part A L h r) θ))
  set z := (x + y) % h
  have hz : z < h := Nat.mod_lt _ hh
  have hlB : Tendsto (fun w => (#(window (B w.1) (n w) (H w)) : ℝ) / H w) bilim (𝓝 β) := by
    refine lim_of_sub S.pos (window_lim S.discB ?_)
    filter_upwards [B0.start, S.lt R one_pos] with w h1 h2
    have : H w < N w := by rw [one_mul] at h2; exact_mod_cast h2
    omega
  have hone : ∀ ε > 0, ∀ r < h, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), (l r - 2 * ε) * (1 / h) - ε
      ≤ (#((cls 0 (H w) h ((z + h - r) % h)).filter fun t => n w + t ∉ B w.1) : ℝ) / H w := by
    intro ε hε r hr
    obtain ⟨hr1, hr2, -⟩ := compl_class hz hr
    set r' := (z + h - r) % h
    obtain ⟨F, hF, κ, hκ, hl⟩ := exists_finite_balls
      ((fun φ => g - φ) '' clus bilim (part A L h r) θ) (w₀ / 2) hε
    have hO : IsOpen (⋃ φ ∈ F, Metric.ball φ (w₀ / 2 - κ)) :=
      isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have h1 := (D.equi B0 S R hr1).open_le hO hε
    have h2 : Tendsto (fun w => ∑ ψ ∈ F, (#((cls 0 (H w) h r').filter fun t => n w + t ∈ B w.1 ∧
        ‖t • θ w - ψ‖ < w₀ / 2 - κ) : ℝ) / H w) bilim (𝓝 0) := by
      have h3 := tendsto_finsetSum (f := fun ψ w => (#((cls 0 (H w) h r').filter fun t =>
        n w + t ∈ B w.1 ∧ ‖t • θ w - ψ‖ < w₀ / 2 - κ) : ℝ) / H w) (a := fun _ => 0) F
        fun ψ hψ => by
          obtain ⟨φ, hφ, rfl⟩ := hF hψ
          exact D.few_in_gap P hr2 φ hφ hκ
      rwa [sum_const_zero] at h3
    have hHR : Tendsto (fun w => (H w : ℝ)) bilim atTop := tendsto_natCast_atTop_atTop.comp S.top
    have h3 := hHR.const_div_atTop 1
    filter_upwards [h1, h2.eventually_lt_const (half_pos hε),
      h3.eventually_lt_const (half_pos hε), S.pos] with w a1 a2 a3 a4
    have hH : (0 : ℝ) < H w := Nat.cast_pos.2 a4
    rcases le_or_gt (l r - 2 * ε) 0 with h4 | h4
    · have : (l r - 2 * ε) * (1 / h) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h4 (by positivity)
      have : (0 : ℝ) ≤ (#((cls 0 (H w) h r').filter fun t => n w + t ∉ B w.1) : ℝ) / H w := by
        positivity
      linarith
    · have b1 : (cls 0 (H w) h r').filter (fun t => t • θ w ∈ ⋃ φ ∈ F, Metric.ball φ (w₀ / 2 - κ))
          ⊆ ((cls 0 (H w) h r').filter fun t => n w + t ∉ B w.1) ∪
            F.biUnion fun ψ => (cls 0 (H w) h r').filter fun t => n w + t ∈ B w.1 ∧
              ‖t • θ w - ψ‖ < w₀ / 2 - κ := by
        intro t ht
        obtain ⟨b2, b3⟩ := mem_filter.1 ht
        by_cases b4 : n w + t ∈ B w.1
        · simp only [Set.mem_iUnion] at b3
          obtain ⟨ψ, hψ, b5⟩ := b3
          rw [Metric.mem_ball, dist_eq_norm] at b5
          exact mem_union_right _ (mem_biUnion.2 ⟨ψ, hψ, mem_filter.2 ⟨b2, b4, b5⟩⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨b2, b4⟩)
      have b2 := (card_le_card b1).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
      have b3 : (#((cls 0 (H w) h r').filter fun t => t • θ w ∈ ⋃ φ ∈ F,
          Metric.ball φ (w₀ / 2 - κ)) : ℝ) ≤ #((cls 0 (H w) h r').filter fun t => n w + t ∉ B w.1)
            + ∑ ψ ∈ F, (#((cls 0 (H w) h r').filter fun t => n w + t ∈ B w.1 ∧
              ‖t • θ w - ψ‖ < w₀ / 2 - κ) : ℝ) := by exact_mod_cast b2
      rw [← sum_div, div_lt_iff₀ hH] at a2
      rw [div_lt_iff₀ hH] at a3
      have b4 := (card_cls (a := 0) (b := H w) hr1 (Nat.zero_le _)).1
      rw [Nat.cast_zero, sub_zero] at b4
      have hl' : l r - ε ≤ len (⋃ φ ∈ F, Metric.ball φ (w₀ / 2 - κ)) := hl
      have hl1 : l r ≤ 1 := by
        have := len_mono (Set.subset_univ (gapSet w₀ g (clus bilim (part A L h r) θ)))
        refine this.trans_eq ?_
        rw [len, MeasureTheory.measure_univ, ENNReal.toReal_one]
      have b5 : (l r - 2 * ε) * ((H w : ℝ) / h - 1) ≤ (len (⋃ φ ∈ F, Metric.ball φ (w₀ / 2 - κ)) - ε)
          * #(cls 0 (H w) h r') := by
        refine (mul_le_mul_of_nonneg_left b4 h4.le).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      rw [le_div_iff₀ hH]
      have b6 : ((l r - 2 * ε) * (1 / h) - ε) * H w
          = (l r - 2 * ε) * ((H w : ℝ) / h - 1) + (l r - 2 * ε) - ε * H w := by ring
      rw [b6]
      linarith
  have key : ∀ ε > 0, (∑ r ∈ range h, l r) * (1 / h) ≤ 1 - β + 3 * h * ε := by
    intro ε hε
    have h1 := eventually_forall_lt (W := (bilim : Filter (ℕ × ℕ))) h (hone ε hε)
    have h2 : Tendsto (fun w => 1 - (#(window (B w.1) (n w) (H w)) : ℝ) / H w) bilim (𝓝 (1 - β)) :=
      hlB.const_sub 1
    refine ge_of_tendsto (h2.add_const _) ?_
    filter_upwards [h1, S.pos] with w a1 a2
    have hH : (0 : ℝ) < H w := Nat.cast_pos.2 a2
    have b1 : ∑ r ∈ range h, (#((cls 0 (H w) h ((z + h - r) % h)).filter fun t =>
        n w + t ∉ B w.1) : ℝ) = H w - #(window (B w.1) (n w) (H w)) := by
      have c1 : ∑ r ∈ range h, #((cls 0 (H w) h ((z + h - r) % h)).filter fun t => n w + t ∉ B w.1)
          = ∑ r ∈ range h, #((cls 0 (H w) h r).filter fun t => n w + t ∉ B w.1) :=
        sum_nbij' (fun r => (z + h - r) % h) (fun r => (z + h - r) % h)
          (fun r hr => mem_range.2 (compl_class hz (mem_range.1 hr)).1)
          (fun r hr => mem_range.2 (compl_class hz (mem_range.1 hr)).1)
          (fun r hr => (compl_class hz (mem_range.1 hr)).2.2)
          (fun r hr => (compl_class hz (mem_range.1 hr)).2.2) fun r _ => rfl
      have c2 := card_eq_sum_card_fiberwise (f := fun t => t % h) (t := range h)
        (s := (range (H w)).filter fun t => n w + t ∉ B w.1)
        fun t _ => mem_coe.2 (mem_range.2 (Nat.mod_lt t hh))
      have c3 : ∀ r, ((range (H w)).filter fun t => n w + t ∉ B w.1).filter (fun t => t % h = r)
          = (cls 0 (H w) h r).filter fun t => n w + t ∉ B w.1 := by
        intro r; ext t
        simp only [mem_filter, mem_cls, mem_range, Nat.zero_le, true_and]
        tauto
      simp_rw [c3] at c2
      have c4 := card_filter_add_card_filter_not (s := range (H w)) (fun t => n w + t ∈ B w.1)
      have c5 : (range (H w)).filter (fun t => n w + t ∈ B w.1) = window (B w.1) (n w) (H w) := by
        ext t; rw [mem_filter, mem_window, mem_range]
      rw [c5, card_range, c2, ← c1] at c4
      have c6 : (#(window (B w.1) (n w) (H w)) : ℝ) + ∑ r ∈ range h,
          (#((cls 0 (H w) h ((z + h - r) % h)).filter fun t => n w + t ∉ B w.1) : ℝ) = H w := by
        exact_mod_cast c4
      linarith
    have b2 := sum_le_sum fun r hr => a1 r (mem_range.1 hr)
    rw [← sum_div, b1, sub_div, div_self hH.ne', sum_sub_distrib, ← sum_mul, sum_sub_distrib,
      sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at b2
    have b3 : (∑ r ∈ range h, l r - h * (2 * ε)) * (1 / h) = (∑ r ∈ range h, l r) * (1 / h)
        - 2 * ε := by field_simp
    rw [b3] at b2
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  have h1 : (∑ r ∈ range h, l r) * (1 / h) ≤ 1 - β := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / (3 * h)) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  rw [mul_one_div, div_le_iff₀ hhR] at h1
  linarith

/-- The limiting phases of the first prefix form one arc of one class. -/
theorem Arcs.exists_arc (D : Arcs α β A B H n h x y θ c e) (B0 : Base α β A B N H n h x y)
    (S : Scale α β A B N H wit bad) (R : Rows α β A B N) (P : Prefix α A N H L h θ)
    (hv : 0 < h * β - h + 1) :
    ∃ r₀ < h, ∃ d : 𝕋, clus bilim (part A L h r₀) θ ⊆ Metric.closedBall d (h * α / 2) ∧
      ∀ r < h, r ≠ r₀ → clus bilim (part A L h r) θ = ∅ := by
  classical
  have hh : 0 < h := by have := B0.hx; omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  set w₀ := 1 - (h * α + (h * β - h + 1)) with hw₀
  set g := gapCenter c e
  have hw : 0 < w₀ := by
    have : w₀ = h * (1 - (α + β)) := by rw [hw₀]; ring
    rw [this]; exact mul_pos hhR (sub_pos.2 R.hσ)
  set D' : ℕ → Set 𝕋 := fun r => clus bilim (part A L h r) θ
  have hcl : ∀ r, IsClosed (D' r) := fun r => isClosed_clus _ _ _
  have hE := D.sum_gap B0 S R P
  have hle : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), L w ≤ 2 * N w := by
    filter_upwards [P.small.eventually_lt_const one_pos, S.pos, S.lt R one_pos] with w a1 a2 a3
    rw [div_lt_one (Nat.cast_pos.2 a2)] at a1
    have : (L w : ℝ) < N w := by linarith
    have : L w < N w := by exact_mod_cast this
    omega
  have hD := P.sum_len hh hle
  change ∑ r ∈ range h, len (gapSet w₀ g (D' r)) ≤ _ at hE
  change _ ≤ ∑ r ∈ range h, len (D' r) at hD
  have hlt : ∀ r ∈ range h, len (gapSet w₀ g (D' r)) < 1 := by
    intro r hr
    have h1 := single_le_sum (f := fun r => len (gapSet w₀ g (D' r)))
      (fun r _ => len_nonneg _) hr
    have h2 : (h : ℝ) * (1 - β) < 1 := by linarith
    exact lt_of_le_of_lt (h1.trans hE) h2
  have hexp : ∀ r ∈ range h, (D' r).Nonempty → len (D' r) + w₀ ≤ len (gapSet w₀ g (D' r)) ∧
      (len (gapSet w₀ g (D' r)) ≤ len (D' r) + w₀ →
        ∃ c', (fun φ => g - φ) '' D' r ⊆ Metric.closedBall c' (len (D' r) / 2)) := by
    intro r hr hne
    have h1 := expand (isClosed_reflect g (hcl r)) (hne.image _) (half_pos hw) (hlt r hr)
    rw [len_reflect g (hcl r), mul_div_cancel₀ _ two_ne_zero] at h1
    exact h1
  have hge : ∀ r ∈ range h, len (D' r) ≤ len (gapSet w₀ g (D' r)) := by
    intro r hr
    rcases (D' r).eq_empty_or_nonempty with h1 | h1
    · rw [h1, len, MeasureTheory.measure_empty, ENNReal.toReal_zero]; exact len_nonneg _
    · linarith [(hexp r hr h1).1]
  have hu : 0 < h * α := mul_pos hhR R.hα
  obtain ⟨r₀, hr₀, hne₀⟩ : ∃ r ∈ range h, (D' r).Nonempty := by
    by_contra! hcon
    have : ∑ r ∈ range h, len (D' r) = 0 := sum_eq_zero fun r hr => by
      rw [hcon r hr, len, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    linarith
  have hemp : ∀ r ∈ range h, r ≠ r₀ → D' r = ∅ := by
    intro r hr hrr
    by_contra hcon
    have h1 := (hexp r hr (Set.nonempty_iff_ne_empty.2 hcon)).1
    have h2 := (hexp r₀ hr₀ hne₀).1
    have h3 := sum_le_sum_of_subset_of_nonneg (f := fun r => len (gapSet w₀ g (D' r)) - len (D' r))
      (s := {r, r₀}) (t := range h) (by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact hr
        · rwa [mem_singleton.1 hi]) fun i hi _ => sub_nonneg.2 (hge i hi)
    rw [sum_pair hrr, sum_sub_distrib] at h3
    linarith
  have h1 : ∑ r ∈ range h, len (D' r) = len (D' r₀) :=
    sum_eq_single_of_mem _ hr₀ fun r hr hrr => by
      rw [hemp r hr hrr, len, MeasureTheory.measure_empty, ENNReal.toReal_zero]
  have h2 := single_le_sum (f := fun r => len (gapSet w₀ g (D' r))) (fun r _ => len_nonneg _) hr₀
  have h3 := (hexp r₀ hr₀ hne₀).1
  have h4 : len (gapSet w₀ g (D' r₀)) ≤ h * (1 - β) := h2.trans hE
  obtain ⟨c', hc'⟩ := (hexp r₀ hr₀ hne₀).2 (by linarith)
  refine ⟨r₀, mem_range.1 hr₀, g - c', fun φ hφ => ?_, fun r hr hrr => hemp r (mem_range.2 hr) hrr⟩
  have h5 := hc' ⟨φ, hφ, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at h5 ⊢
  rw [show φ - (g - c') = -(g - φ - c') by abel, norm_neg]
  linarith

/-- The limiting phases of the exceptional part of the second prefix lie in the arc of the
window. -/
theorem Arcs.second_arc (D : Arcs α β A B H n h x y θ c e) (B0 : Base α β A B N H n h x y)
    (S : Scale α β A B N H wit bad) (R : Rows α β A B N) (P : Prefix α A N H L h θ) :
    clus bilim (part B L h y) θ ⊆ Metric.closedBall e ((h * β - h + 1) / 2) := by
  classical
  have hh : 0 < h := by have := B0.hx; omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have hu : 0 < h * α := mul_pos hhR R.hα
  have hw : h * α + (h * β - h + 1) < 1 := by
    have := mul_pos hhR (sub_pos.2 R.hσ)
    linarith
  intro f hf
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  set κ' := min κ (h * α / 4)
  have hκ' : 0 < κ' := lt_min hκ (by positivity)
  have hκ1 : κ' ≤ κ := min_le_left _ _
  have hκ2 : κ' ≤ h * α / 4 := min_le_right _ _
  have key : Metric.closedBall (c + f) (h * α / 2 - κ')
      ⊆ Metric.closedBall (c + e) ((h * α + (h * β - h + 1)) / 2) := by
    intro p hp
    by_contra hcon
    rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hcon
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    set η := ‖p - (c + e)‖ - (h * α + (h * β - h + 1)) / 2
    have hη : 0 < η := sub_pos.2 hcon
    set ζ := min (κ') (η / 4)
    have hζ : 0 < ζ := lt_min hκ' (by positivity)
    have hζ1 : ζ ≤ κ' := min_le_left _ _
    have hζ2 : ζ ≤ η / 4 := min_le_right _ _
    have hζ3 : ζ ≤ 1 / 2 := by linarith [B0.nonneg]
    have h0 := ((D.outC (η / 4) (by positivity)).add P.small).add D.fullA
    rw [add_zero, add_zero] at h0
    have h1 := (D.equi B0 S R B0.hx).open_le (Metric.isOpen_ball (x := p - f) (ε := ζ)) hζ
    rw [len_ball _ hζ.le hζ3] at h1
    have hHR : Tendsto (fun w => (H w : ℝ)) bilim atTop := tendsto_natCast_atTop_atTop.comp S.top
    have hpos : 0 < ζ / (4 * h) := by positivity
    obtain ⟨w, a1, a2, a3, a4, b, hb, hbf⟩ := (h1.and ((h0.eventually_lt_const hpos).and
      (((hHR.const_div_atTop 1).eventually_lt_const (show (0 : ℝ) < 1 / (4 * h) by positivity)).and
        (S.pos.and (hf ζ hζ))))).exists
    have hH : (0 : ℝ) < H w := Nat.cast_pos.2 a4
    have hb' := mem_part.1 hb
    set U := (window (A w.1 + B w.1) (n w) (H w)).filter fun t => t % h = (x + y) % h ∧
      ¬ ‖t • θ w - (c + e)‖ ≤ (h * α + (h * β - h + 1)) / 2 + η / 4
    set V := (range (H w)).filter fun t => (t % h = x ∧ ‖t • θ w - c‖ ≤ h * α / 2) ∧
      n w + t ∉ A w.1
    have hball : ∀ t : ℕ, t • θ w ∈ Metric.ball (p - f) ζ → ‖t • θ w - c‖ ≤ h * α / 2 := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm] at ht
      rw [show t • θ w - c = (t • θ w - (p - f)) + (p - (c + f)) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    have h2 : #(((cls 0 (H w) h x).filter fun t => t • θ w ∈ Metric.ball (p - f) ζ).filter
        fun t => n w + t ∈ A w.1) ≤ #(U ∪ Ico (H w) (H w + L w)) := by
      refine card_le_card_of_injOn (fun t => t + b) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
      intro t ht
      obtain ⟨b1, b2⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨b3, b4⟩ := mem_filter.1 b1
      obtain ⟨b5, b6⟩ := mem_cls.1 b3
      rw [Metric.mem_ball, dist_eq_norm] at b4
      refine mem_coe.2 ?_
      change t + b ∈ _
      by_cases b7 : t + b < H w
      · refine mem_union_left _ (mem_filter.2 ⟨mem_window.2 ⟨b7, ?_⟩, ?_, ?_⟩)
        · exact Set.mem_add.2 ⟨n w + t, b2, b, hb'.1.2, by ring⟩
        · rw [Nat.add_mod, b6, hb'.2]
        · rw [not_le]
          have b8 : p - (c + e) = ((t + b) • θ w - (c + e)) - ((t • θ w - (p - f))
              + (b • θ w - f)) := by rw [add_nsmul]; abel
          have b9 := norm_sub_le ((t + b) • θ w - (c + e)) ((t • θ w - (p - f)) + (b • θ w - f))
          rw [← b8] at b9
          have b10 := norm_add_le (t • θ w - (p - f)) (b • θ w - f)
          have b11 : ‖p - (c + e)‖ = η + (h * α + (h * β - h + 1)) / 2 := by
            simp only [η]; ring
          linarith
      · exact mem_union_right _ (mem_Ico.2 (by omega))
    have h3 : #(((cls 0 (H w) h x).filter fun t => t • θ w ∈ Metric.ball (p - f) ζ).filter
        fun t => n w + t ∉ A w.1) ≤ #V := by
      refine card_le_card fun t ht => ?_
      obtain ⟨b1, b2⟩ := mem_filter.1 ht
      obtain ⟨b3, b4⟩ := mem_filter.1 b1
      obtain ⟨b5, b6⟩ := mem_cls.1 b3
      exact mem_filter.2 ⟨mem_range.2 b5.2, ⟨b6, hball t b4⟩, b2⟩
    have h4 := card_filter_add_card_filter_not (s := (cls 0 (H w) h x).filter fun t =>
      t • θ w ∈ Metric.ball (p - f) ζ) (fun t => n w + t ∈ A w.1)
    have h5 := h2.trans (card_union_le _ _)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h5
    have h6 : #((cls 0 (H w) h x).filter fun t => t • θ w ∈ Metric.ball (p - f) ζ)
        ≤ #U + L w + #V := by omega
    have h7 : (#((cls 0 (H w) h x).filter fun t => t • θ w ∈ Metric.ball (p - f) ζ) : ℝ)
        ≤ #U + L w + #V := by exact_mod_cast h6
    have h8 := (card_cls (a := 0) (b := H w) B0.hx (Nat.zero_le _)).1
    rw [Nat.cast_zero, sub_zero] at h8
    rw [← add_div, ← add_div, div_lt_iff₀ hH] at a2
    rw [div_lt_iff₀ hH] at a3
    have h9 : ζ * ((H w : ℝ) / h - 1) ≤ ζ / (4 * h) * H w := by
      have := mul_le_mul_of_nonneg_left h8 hζ.le
      linarith
    have h10 : ζ / (4 * h) * H w = ζ * (1 / (4 * h) * H w) := by ring
    rw [h10] at h9
    have h11 := le_of_mul_le_mul_left h9 hζ
    have h12 : (H w : ℝ) / h = 4 * (1 / (4 * h) * H w) := by field_simp
    linarith
  have h1 := center_le (by linarith) (by linarith) key
  rw [add_sub_add_left_eq_sub] at h1
  linarith

/-- **Both prefixes are determined by the gap.** -/
theorem Arcs.prefixes (D : Arcs α β A B H n h x y θ c e) (B0 : Base α β A B N H n h x y)
    (S : Scale α β A B N H wit bad) (R : Rows α β A B N) (P : Prefix α A N H L h θ)
    (hv : 0 < h * β - h + 1) :
    ∃ r₀ < h, ∃ d : 𝕋, ∀ η > 0, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)),
      (∀ a ∈ pre (A w.1) (L w), a % h = r₀ ∧ ‖a • θ w - d‖ ≤ h * α / 2 + η) ∧
      ∀ b ∈ pre (B w.1) (L w), b % h = y → ‖b • θ w - e‖ ≤ (h * β - h + 1) / 2 + η := by
  have hh : 0 < h := by have := B0.hx; omega
  obtain ⟨r₀, hr₀, d, h1, h2⟩ := D.exists_arc B0 S R P hv
  refine ⟨r₀, hr₀, d, fun η hη => ?_⟩
  have h3 := eventually_forall_lt (W := (bilim : Filter (ℕ × ℕ)))
    (p := fun w r => r ≠ r₀ → ∀ a ∈ part A L h r w, a • θ w ∈ (∅ : Set 𝕋)) h fun r hr => by
      by_cases hrr : r = r₀
      · exact Eventually.of_forall fun w h => (h hrr).elim
      · exact (clus_cover bilim (part A L h r) θ isOpen_empty (h2 r hr hrr).le).mono
          fun w hw _ => hw
  have h4 := clus_cover bilim (part A L h r₀) θ (Metric.isOpen_ball (x := d) (ε := h * α / 2 + η))
    (h1.trans (Metric.closedBall_subset_ball (by linarith)))
  have h5 := clus_cover bilim (part B L h y) θ
    (Metric.isOpen_ball (x := e) (ε := (h * β - h + 1) / 2 + η))
    ((D.second_arc B0 S R P).trans (Metric.closedBall_subset_ball (by linarith)))
  filter_upwards [h3, h4, h5] with w a1 a2 a3
  refine ⟨fun a ha => ?_, fun b hb hby => ?_⟩
  · have h6 : a % h = r₀ := by
      by_contra h7
      exact a1 _ (Nat.mod_lt a hh) h7 a (mem_part.2 ⟨mem_pre.1 ha, rfl⟩)
    have h7 := a2 a (mem_part.2 ⟨mem_pre.1 ha, h6⟩)
    rw [Metric.mem_ball, dist_eq_norm] at h7
    exact ⟨h6, h7.le⟩
  · have h7 := a3 b (mem_part.2 ⟨mem_pre.1 hb, hby⟩)
    rw [Metric.mem_ball, dist_eq_norm] at h7
    exact h7.le

end AckelsbergRichterStability
