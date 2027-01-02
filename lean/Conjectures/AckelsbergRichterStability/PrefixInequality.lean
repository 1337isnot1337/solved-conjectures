import Conjectures.AckelsbergRichterStability.Rows

/-!
# A prefix inequality for sumsets

If `X` has natural density `u` in `(0, 1)` and `Y` meets every residue class, then the sumset has
density at least `u + (1 - u) d_M(Y) - o(1)` in `[1, M]`.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

/-- The last case: the cyclic sum is a union of classes of a bounded modulus. -/
theorem local_periodic {X Y : Set ℕ} {n H Q q : ℕ} {T : Finset ℕ} {w : ℕ} (hq : 0 < q)
    (hqQ : q ∣ Q) (hQ : 0 < Q) (hHQ : H ≤ Q) (hT : T ⊆ range Q)
    (hper : ∀ s < Q, ∀ t < Q, s % q = t % q → s ∈ T → t ∈ T)
    (hrep : ∀ r < q, ∃ y ∈ Y, y ≤ w ∧ y % q = r) :
    (#T : ℝ) + (1 - #T / Q) * #(window X n H) - q * w - (Q - H)
      - #(T \ window (X + Y) n Q) ≤ #(window (X + Y) n H) := by
  classical
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  set K := (range q).filter fun j => j ∈ T
  have hqQ' : q ≤ Q := Nat.le_of_dvd hQ hqQ
  have hTK : ∀ t < Q, t ∈ T ↔ t % q ∈ K := by
    intro t ht
    have h1 := Nat.mod_lt t hq
    have h2 : t % q < Q := h1.trans_le hqQ'
    have h3 : t % q % q = t % q := Nat.mod_mod _ _
    constructor
    · intro h; exact mem_filter.2 ⟨mem_range.2 h1, hper t ht _ h2 h3.symm h⟩
    · intro h; exact hper _ h2 t ht h3 (mem_filter.1 h).2
  have hcT : (#T : ℝ) * q = #K * Q := by
    obtain ⟨m, rfl⟩ := hqQ
    have h1 : #T = #K * m := by
      have h2 : T = (K ×ˢ range m).image fun p => p.1 + q * p.2 := by
        ext t
        constructor
        · intro ht
          have h3 := mem_range.1 (hT ht)
          refine mem_image.2 ⟨(t % q, t / q), mem_product.2 ⟨(hTK t h3).1 ht, mem_range.2 ?_⟩,
            Nat.mod_add_div t q⟩
          exact Nat.div_lt_of_lt_mul h3
        · intro ht
          obtain ⟨p, h3, rfl⟩ := mem_image.1 ht
          obtain ⟨h4, h5⟩ := mem_product.1 h3
          have h6 := mem_range.1 (mem_filter.1 h4).1
          have h7 := mem_range.1 h5
          have h8 : p.1 + q * p.2 < q * m := by
            have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h7)
            rw [Nat.mul_succ] at this
            omega
          exact (hTK _ h8).2 (by rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h6])
      rw [h2, card_image_of_injOn, card_product, card_range]
      intro p hp p' hp' hpp
      have h6 := mem_range.1 (mem_filter.1 (mem_product.1 (mem_coe.1 hp)).1).1
      have h7 := mem_range.1 (mem_filter.1 (mem_product.1 (mem_coe.1 hp')).1).1
      have hpp : p.1 + q * p.2 = p'.1 + q * p'.2 := hpp
      have h8 : p.1 = p'.1 := by
        have := congrArg (· % q) hpp
        simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h7] using this
      refine Prod.ext h8 (Nat.eq_of_mul_eq_mul_left hq ?_)
      omega
    rw [h1]; push_cast; ring
  obtain ⟨r, hr, hmax⟩ := exists_max_image (range q)
    (fun r => #((window X n H).filter fun t => t % q = r)) ⟨0, mem_range.2 hq⟩
  have hr := mem_range.1 hr
  have hpig : #(window X n H) ≤ q * #((window X n H).filter fun t => t % q = r) := by
    rw [card_eq_sum_card_fiberwise (f := fun t => t % q) (t := range q)
      fun t _ => mem_coe.2 (mem_range.2 (Nat.mod_lt t hq))]
    exact (sum_le_card_nsmul _ _ _ hmax).trans_eq (by rw [card_range, smul_eq_mul])
  have hother : ∀ j ∈ (range q) \ K, #((window X n H).filter fun t => t % q = r)
      ≤ #((window (X + Y) n H).filter fun t => t % q = j) + w := by
    intro j hj
    have hj := mem_range.1 (mem_sdiff.1 hj).1
    obtain ⟨y, hy, hyw, hyr⟩ := hrep ((j + q - r) % q) (Nat.mod_lt _ hq)
    have h1 : #((window X n H).filter fun t => t % q = r)
        ≤ #((window (X + Y) n H).filter (fun t => t % q = j) ∪ Ico H (H + y)) := by
      refine card_le_card_of_injOn (fun t => t + y) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
      intro t ht
      obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨h4, h5⟩ := mem_window.1 h2
      refine mem_coe.2 ?_
      change t + y ∈ _
      rcases lt_or_ge (t + y) H with h6 | h6
      · refine mem_union_left _ (mem_filter.2 ⟨mem_window.2 ⟨h6, ?_⟩, ?_⟩)
        · exact Set.mem_add.2 ⟨n + t, h5, y, hy, by ring⟩
        · rw [Nat.add_mod, h3, hyr, Nat.add_mod_mod, show r + (j + q - r) = j + q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · exact mem_union_right _ (mem_Ico.2 (by omega))
    have h2 := h1.trans (card_union_le _ _)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h2
    omega
  have hsum : #(range q \ K) * #((window X n H).filter fun t => t % q = r)
      ≤ #((window (X + Y) n H).filter fun t => t % q ∉ K) + #(range q \ K) * w := by
    have h1 := sum_le_sum hother
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul] at h1
    refine h1.trans (Nat.add_le_add_right (le_of_eq ?_) _)
    rw [card_eq_sum_card_fiberwise (f := fun t => t % q)
      (s := (window (X + Y) n H).filter fun t => t % q ∉ K) (t := range q \ K) fun t ht =>
        mem_coe.2 (mem_sdiff.2 ⟨mem_range.2 (Nat.mod_lt t hq), (mem_filter.1 (mem_coe.1 ht)).2⟩)]
    refine sum_congr rfl fun j hj => ?_
    rw [filter_filter]
    congr 1
    ext t
    rw [mem_filter, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2 ▸ (mem_sdiff.1 hj).2, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hmain : #T ≤ #((window (X + Y) n H).filter fun t => t % q ∈ K)
      + #(T \ window (X + Y) n Q) + (Q - H) := by
    have h1 : T ⊆ ((window (X + Y) n H).filter (fun t => t % q ∈ K) ∪ T \ window (X + Y) n Q)
        ∪ Ico H Q := by
      intro t ht
      have h2 := mem_range.1 (hT ht)
      rcases lt_or_ge t H with h3 | h3
      · refine mem_union_left _ ?_
        by_cases h4 : t ∈ window (X + Y) n Q
        · exact mem_union_left _ (mem_filter.2 ⟨mem_window.2 ⟨h3, (mem_window.1 h4).2⟩,
            (hTK t h2).1 ht⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨ht, h4⟩)
      · exact mem_union_right _ (mem_Ico.2 ⟨h3, h2⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rwa [Nat.card_Ico] at h2
  have hsplit := card_filter_add_card_filter_not (s := window (X + Y) n H) (fun t => t % q ∈ K)
  have hK : #(range q \ K) + #K = q := by
    rw [card_sdiff_add_card_eq_card (filter_subset _ _), card_range]
  have e1 : (#(window X n H) : ℝ) ≤ q * #((window X n H).filter fun t => t % q = r) := by
    exact_mod_cast hpig
  have e2 : (#(range q \ K) : ℝ) * #((window X n H).filter fun t => t % q = r)
      ≤ #((window (X + Y) n H).filter fun t => t % q ∉ K) + #(range q \ K) * w := by
    exact_mod_cast hsum
  have e3 : (#T : ℝ) ≤ #((window (X + Y) n H).filter fun t => t % q ∈ K)
      + #(T \ window (X + Y) n Q) + (Q - H) := by
    rw [← Nat.cast_sub hHQ]; exact_mod_cast hmain
  have e4 : (#((window (X + Y) n H).filter fun t => t % q ∈ K) : ℝ)
      + #((window (X + Y) n H).filter fun t => t % q ∉ K) = #(window (X + Y) n H) := by
    exact_mod_cast hsplit
  have e5 : (#(range q \ K) : ℝ) + #K = q := by exact_mod_cast hK
  have e6 : (1 - (#T : ℝ) / Q) = #(range q \ K) / q := by
    have : (#T : ℝ) / Q = #K / q := by rw [div_eq_div_iff hQ'.ne' hq'.ne']; exact hcT
    rw [this, eq_sub_of_add_eq e5, sub_div, div_self hq'.ne']
  have e7 : (#(range q \ K) : ℝ) / q * #(window X n H)
      ≤ #(range q \ K) * #((window X n H).filter fun t => t % q = r) := by
    calc _ ≤ (#(range q \ K) : ℝ) / q * (q * #((window X n H).filter fun t => t % q = r)) := by
          gcongr
      _ = _ := by field_simp
  have e8 : (#(range q \ K) : ℝ) * w ≤ q * w := by
    gcongr
    have : (0 : ℝ) ≤ #K := Nat.cast_nonneg _
    linarith
  rw [e6]
  linarith

/-- The local form of the inequality along a family of good starts. -/
theorem local_prefix {X Y : Set ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hY : MeetsAll Y)
    {H n Q : ℕ × ℕ → ℕ} {P X' Y' : ℕ × ℕ → Finset ℕ} {wit : ℕ × ℕ → ℕ}
    (M : LocalModel bilim H n Q (fun _ => Y) (fun _ => X + Y) P X' Y' wit)
    (hdvd : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 0 < Q w)
    (hXw : Tendsto (fun w => (#(window X (n w) (H w)) : ℝ) / H w) bilim (𝓝 u))
    (hP : Tendsto (fun w => (#(P w) : ℝ) / H w) bilim (𝓝 u)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), (u - ε) * H w + (1 - u) * #(window Y (n w) (H w))
      ≤ #(window (X + Y) (n w) (H w)) := by
  classical
  have hHR : Tendsto (fun w => (H w : ℝ)) bilim atTop := tendsto_natCast_atTop_atTop.comp M.top
  obtain ⟨b, hb, hbl⟩ := exists_lim_Icc (bilim) (a := 0) (b := 1)
    (f := fun w => (#(window Y (n w) (H w)) : ℝ) / H w) (Eventually.of_forall fun w =>
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast card_window_le _ _ _)
        (Nat.cast_nonneg _)⟩)
  rcases hb.1.eq_or_lt with h0 | h0
  · rw [← h0] at hbl
    obtain ⟨y, hy, -⟩ := hY 1 one_pos 0
    have h1 := (hXw.sub (hHR.const_div_atTop (y : ℝ))).sub (hbl.const_mul (1 - u))
    rw [sub_zero, mul_zero, sub_zero] at h1
    filter_upwards [h1.eventually_const_lt (show u - ε < u by linarith), M.pos] with w h2 h3
    have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h3
    rw [← mul_div_assoc, ← sub_div, ← sub_div, lt_div_iff₀ hH] at h2
    have h4 : #(window X (n w) (H w)) ≤ #(window (X + Y) (n w) (H w) ∪ Ico (H w) (H w + y)) := by
      refine card_le_card_of_injOn (fun t => t + y) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h)
      intro t ht
      obtain ⟨h4, h5⟩ := mem_window.1 (mem_coe.1 ht)
      refine mem_coe.2 ?_
      change t + y ∈ _
      rcases lt_or_ge (t + y) (H w) with h6 | h6
      · exact mem_union_left _ (mem_window.2 ⟨h6, Set.mem_add.2 ⟨_, h5, y, hy, by ring⟩⟩)
      · exact mem_union_right _ (mem_Ico.2 (by omega))
    have h5 := h4.trans (card_union_le _ _)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h5
    have h6 : (#(window X (n w) (H w)) : ℝ) ≤ #(window (X + Y) (n w) (H w)) + y := by
      exact_mod_cast h5
    linarith
  · obtain ⟨D, hD⟩ := exists_nat_gt (4 / ε)
    have hD0 : (0 : ℝ) < D := lt_trans (by positivity) hD
    have hD' : 0 < D := Nat.cast_pos.1 hD0
    have hDε : 1 / (D : ℝ) ≤ ε / 4 := by
      rw [div_lt_iff₀ hε] at hD
      rw [div_le_iff₀ hD0]; linarith
    obtain ⟨v, hv⟩ : ∃ v, ∀ q < D + 1, 0 < q → ∀ r < q, ∃ y ∈ Y, y ≤ v ∧ y % q = r := by
      choose y hy hy' using fun q r : ℕ => show ∃ y, 0 < q → y ∈ Y ∧ y ≡ r [MOD q] by
        by_cases hq : 0 < q
        · obtain ⟨y, hy⟩ := hY q hq r; exact ⟨y, fun _ => hy⟩
        · exact ⟨0, fun h => (hq h).elim⟩
      refine ⟨(range (D + 1) ×ˢ range (D + 1)).sup fun p => y p.1 p.2, fun q hq hq0 r hr => ?_⟩
      refine ⟨y q r, hy q r hq0, ?_, ?_⟩
      · exact le_sup (f := fun p : ℕ × ℕ => y p.1 p.2) (b := (q, r))
          (mem_product.2 ⟨mem_range.2 hq, mem_range.2 (by omega)⟩)
      · rw [hy' q r hq0, Nat.mod_eq_of_lt hr]
    have hX := M.rescale.2 (M.limX hbl)
    have hY' := M.rescale.2 (M.limY hP)
    have e1 := M.gap
    have e2 := M.spill
    have e3 := hHR.const_div_atTop ((D : ℝ) * v)
    have herr := ((e1.add e2).add e3).add
      (((hX.sub hbl).abs.add (hY'.sub_const u).abs).add (hXw.sub_const u).abs)
    have h1 : (0 : ℝ) + 0 + 0 + (|b - b| + |u - u| + |u - u|) = 0 := by simp
    rw [h1] at herr
    filter_upwards [herr.eventually_lt_const (show 0 < ε / 4 by positivity), M.pos, hdvd, M.le,
      M.subX, M.subY, hX.eventually_const_lt h0, hY'.eventually_const_lt hu0,
      e1.eventually_lt_const one_pos] with w a1 a2 a3 a4 a5 a6 a7 a8 a9
    have hH : (0 : ℝ) < H w := Nat.cast_pos.2 a2
    have hQ : (0 : ℝ) < Q w := Nat.cast_pos.2 a3
    have hHQ : (H w : ℝ) ≤ Q w := by exact_mod_cast a4
    have b1 : (#(X' w) : ℝ) / H w - #(window Y (n w) (H w)) / H w
        = (#(X' w) - #(window Y (n w) (H w))) / H w := (sub_div _ _ _).symm
    have b2 : (#(Y' w) : ℝ) / H w - u = (#(Y' w) - u * H w) / H w := by field_simp
    have b3 : (#(window X (n w) (H w)) : ℝ) / H w - u
        = (#(window X (n w) (H w)) - u * H w) / H w := by field_simp
    rw [b1, b2, b3, abs_div, abs_div, abs_div, Nat.abs_cast, ← add_div, ← add_div, ← add_div,
      ← add_div, ← add_div, div_lt_iff₀ hH] at a1
    set T := cyc (Q w) (X' w) (Y' w)
    set C := #(window (X + Y) (n w) (H w))
    set sp := #(T \ window (X + Y) (n w) (Q w))
    have p1 : (0 : ℝ) ≤ Q w - H w := sub_nonneg.2 hHQ
    have p2 : (0 : ℝ) ≤ sp := Nat.cast_nonneg _
    have p3 : (0 : ℝ) ≤ D * v := by positivity
    have p4 := abs_nonneg ((#(X' w) : ℝ) - #(window Y (n w) (H w)))
    have p5 := abs_nonneg ((#(Y' w) : ℝ) - u * H w)
    have p6 := abs_nonneg ((#(window X (n w) (H w)) : ℝ) - u * H w)
    have p7 := neg_abs_le ((#(X' w) : ℝ) - #(window Y (n w) (H w)))
    have p8 := neg_abs_le ((#(Y' w) : ℝ) - u * H w)
    have p9 := neg_abs_le ((#(window X (n w) (H w)) : ℝ) - u * H w)
    have hYw : (#(window Y (n w) (H w)) : ℝ) ≤ H w := by exact_mod_cast card_window_le _ _ _
    have hXn : (X' w).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h
      rw [h, card_empty, Nat.cast_zero, zero_div] at a7; exact lt_irrefl _ a7
    have hYn : (Y' w).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h
      rw [h, card_empty, Nat.cast_zero, zero_div] at a8; exact lt_irrefl _ a8
    have hXr := a5.trans (window_subset_range _ _ _)
    rcases kneser_cases a3 hD' hXr a6.2 hXn hYn with ⟨q, hq, hqD, hqQ, hper⟩ | h
    · have h2 := local_periodic (X := X) (n := n w) (T := T) hq hqQ a3 a4 (cyc_subset a3 _ _) hper
        fun r hr => hv q (by omega) hq r hr
      have hTX : (#(X' w) : ℝ) ≤ #T := by
        obtain ⟨y, hy⟩ := hYn
        refine Nat.cast_le.2 (card_le_card_of_injOn (fun t => (t + y) % Q w) ?_ ?_)
        · intro t ht; exact mem_coe.2 (mem_cyc.2 ⟨t, mem_coe.1 ht, y, hy, rfl⟩)
        · intro t ht t' ht' htt
          have g1 := mem_range.1 (hXr (mem_coe.1 ht))
          have g2 := mem_range.1 (hXr (mem_coe.1 ht'))
          have g3 : t ≡ t' [MOD Q w] := Nat.ModEq.add_right_cancel' y htt
          rwa [Nat.ModEq, Nat.mod_eq_of_lt g1, Nat.mod_eq_of_lt g2] at g3
      have h3 : (q : ℝ) * v ≤ D * v := by gcongr
      have hTQ : (#T : ℝ) / Q w ≤ 1 := by
        refine div_le_one_of_le₀ ?_ hQ.le
        have := card_le_card (cyc_subset a3 (X' w) (Y' w))
        rw [card_range] at this
        exact_mod_cast this
      have hT0 : (0 : ℝ) ≤ (#T : ℝ) / Q w := by positivity
      set E := |(#(window X (n w) (H w)) : ℝ) - u * H w|
      have h4 : (1 - (#T : ℝ) / Q w) * (u * H w) - E
          ≤ (1 - (#T : ℝ) / Q w) * #(window X (n w) (H w)) := by
        have g1 : (1 - (#T : ℝ) / Q w) * (u * H w - E)
            ≤ (1 - (#T : ℝ) / Q w) * #(window X (n w) (H w)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have g2 := mul_nonneg hT0 p6
        linarith
      have h5 : (#T : ℝ) / Q w * (u * H w) ≤ u * #T := by
        have : (#T : ℝ) / Q w * H w ≤ #T := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hQ]; gcongr
        calc _ = u * ((#T : ℝ) / Q w * H w) := by ring
          _ ≤ _ := by gcongr
      have h6 : (1 - u) * (#(window Y (n w) (H w)) - |(#(X' w) : ℝ) - #(window Y (n w) (H w))|)
          ≤ (1 - u) * #T := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h7 : (1 - u) * |(#(X' w) : ℝ) - #(window Y (n w) (H w))|
          ≤ |(#(X' w) : ℝ) - #(window Y (n w) (H w))| := by
        have := mul_nonneg hu0.le p4
        linarith
      have h8 := mul_nonneg hε.le hH.le
      linarith
    · have h2 : (#T : ℝ) ≤ C + (Q w - H w) + sp := by
        have g1 : #T ≤ #(window (X + Y) (n w) (Q w)) + sp := by
          have g2 := card_le_card (subset_union_right (s₁ := window (X + Y) (n w) (Q w)) (s₂ := T))
          rw [← union_sdiff_self_eq_union] at g2
          exact g2.trans (card_union_le _ _)
        have g3 := (card_window_mono_right (S := X + Y) (n := n w) a4).2
        have g4 : #T ≤ C + (Q w - H w) + sp := by omega
        rw [← Nat.cast_sub a4]; exact_mod_cast g4
      have h3 : (Q w : ℝ) / D ≤ ε / 4 * Q w := by
        calc (Q w : ℝ) / D = 1 / D * Q w := by ring
          _ ≤ _ := by gcongr
      rw [div_lt_iff₀ hH] at a9
      have h4 : ε / 4 * Q w ≤ ε / 4 * (2 * H w) := by gcongr; linarith
      have h5 := mul_nonneg hu0.le (Nat.cast_nonneg (α := ℝ) #(window Y (n w) (H w)))
      linarith

/-- **The prefix inequality.** -/
theorem prefix_inequality {X Y : Set ℕ} {u : ℝ} (hX : HasDensity X u) (hu0 : 0 < u)
    (hu1 : u < 1) (hY : MeetsAll Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, u + (1 - u) * dens Y M - ε ≤ dens (X + Y) M := by
  classical
  by_contra hcon
  obtain ⟨N, hN, hfail⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have hNt : Tendsto N nu atTop := hN.tendsto_atTop.mono_left nu_le
  obtain ⟨H, bad, hrow, hsm, hE, hbad, hmod⟩ := scales (fun _ => Y) (fun _ => Y)
    (fun w => N w.2) (fun _ => hNt) (fun w => disc X u (N w.2)) (fun w => disc_nonneg _ _ _)
    (fun _ => (tendsto_disc hX).comp hNt) (fun _ => 1) (fun _ => 0) (fun _ => one_pos)
  have hsm : Tendsto (fun w => (H w : ℝ) / N w.2) bilim (𝓝 0) := tendsto_bilim_of_rows hsm
  have hE : Tendsto (fun w => disc X u (N w.2) / H w) bilim (𝓝 0) := tendsto_bilim_of_rows hE
  have hNb : Tendsto (fun w : ℕ × ℕ => N w.2) bilim atTop := tendsto_bilim_of_rows fun _ => hNt
  have hHt : Tendsto H bilim atTop := tendsto_bilim_of_rows hrow
  have hHN : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), H w < N w.2 := by
    filter_upwards [hsm.eventually_lt_const one_pos, hNb.eventually_gt_atTop 0] with w h1 h2
    rw [div_lt_one (Nat.cast_pos.2 h2)] at h1
    exact_mod_cast h1
  have hlim : ∀ (f : ℕ × ℕ → ℝ), (∀ᶠ w in (bilim : Filter (ℕ × ℕ)),
      |f w - u * H w| ≤ 2 * disc X u (N w.2)) →
      Tendsto (fun w => f w / H w) bilim (𝓝 u) := by
    intro f hf
    refine lim_of_sub (hHt.eventually_gt_atTop 0) ?_
    have h1 := hE.const_mul 2
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hf] with w h2
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hε1 : Tendsto (fun w : ℕ × ℕ => 1 / ((w.1 : ℝ) + 1)) bilim (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst_bilim
  have hP : ∀ w, pre X (H w) ⊆ Icc 1 (H w) := fun w b hb => mem_Icc.2 (mem_pre.1 hb).1
  have hloc : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∀ n ∈ {n | n ∈ Icc 1 (N w.2) ∧ n ∉ bad w},
      (u - ε / 4) * H w + (1 - u) * #(window Y n (H w)) ≤ #(window (X + Y) n (H w)) := by
    refine eventually_forall_of_choice bilim (p := fun w n =>
      (u - ε / 4) * H w + (1 - u) * #(window Y n (H w)) ≤ #(window (X + Y) n (H w))) fun n hn => ?_
    obtain ⟨Q, X', Y', -, M⟩ := exists_localModel (W := (bilim : Filter (ℕ × ℕ))) (n := n)
      (S := fun _ => Y) (C := fun _ => X + Y) (P := fun w => pre X (H w)) (wit := fun _ => 0)
      (D := fun _ => 1) hHt hε1 (Eventually.of_forall hP)
      (Eventually.of_forall fun w => by
        rw [add_comm X Y]
        exact Set.add_subset_add_left fun b hb => (mem_pre.1 hb).2) (by
        filter_upwards [hmod, hn] with w h3 h4
        obtain ⟨Q, a1, a2, a3, a4⟩ := h3 _ h4.1 h4.2
        exact ⟨Q, a1, a2, a3, (a4 _ (hP w)).1⟩)
    refine local_prefix hu0 hu1 hY M (M.topQ.eventually_gt_atTop 0) (hlim _ ?_) (hlim _ ?_)
      (by positivity)
    · filter_upwards [hn, hHN] with w h1 h2
      have := mem_Icc.1 h1.1
      exact card_window_disc (by omega) (by omega)
    · filter_upwards [hHN] with w h1
      have h2 := le_disc (S := X) (d := u) (M := H w) (N := N w.2) (by omega)
      have h3 := disc_nonneg X u (N w.2)
      rw [card_pre]; linarith
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := (hloc.and ((hbad.eventually_lt_const
    (show 0 < ε / 8 by positivity)).and ((hsm.eventually_lt_const
    (show 0 < ε / 8 by positivity)).and ((hHt.eventually_gt_atTop 0).and
    (hNb.eventually_gt_atTop 0))))).exists
  have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h4
  have hNN : (0 : ℝ) < N w.2 := Nat.cast_pos.2 h5
  rw [div_lt_iff₀ hNN] at h2 h3
  have h6 : ∀ n ∈ Icc 1 (N w.2), (u - ε / 4) * H w + (1 - u) * #(window Y n (H w))
      ≤ #(window (X + Y) n (H w)) + if n ∈ bad w then (H w : ℝ) else 0 := by
    intro n hn
    split_ifs with h
    · have g1 : (#(window Y n (H w)) : ℝ) ≤ H w := by exact_mod_cast card_window_le _ _ _
      have g2 : (1 - u) * #(window Y n (H w)) ≤ (1 - u) * H w :=
        mul_le_mul_of_nonneg_left g1 (by linarith)
      have g3 : (0 : ℝ) ≤ #(window (X + Y) n (H w)) := Nat.cast_nonneg _
      have g4 : 0 ≤ ε / 4 * H w := by positivity
      linarith
    · rw [add_zero]; exact h1 n ⟨hn, h⟩
  have h7 := sum_le_sum h6
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul] at h7
  have h8 : (#((Icc 1 (N w.2)).filter fun n => n ∈ bad w) : ℝ) ≤ #(bad w) := by
    refine Nat.cast_le.2 (card_le_card fun t ht => (mem_filter.1 ht).2)
  have h9 : (∑ n ∈ Icc 1 (N w.2), (#(window (X + Y) n (H w)) : ℝ))
      ≤ H w * (cnt (X + Y) (N w.2) + H w) := by exact_mod_cast (sum_windows (X + Y) (N w.2) (H w)).1
  have h10 : (H w : ℝ) * cnt Y (N w.2)
      ≤ (∑ n ∈ Icc 1 (N w.2), (#(window Y n (H w)) : ℝ)) + H w * H w := by
    exact_mod_cast (sum_windows Y (N w.2) (H w)).2
  have h11 : (1 - u) * (H w * cnt Y (N w.2) - H w * H w)
      ≤ (1 - u) * ∑ n ∈ Icc 1 (N w.2), (#(window Y n (H w)) : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h12 : (#((Icc 1 (N w.2)).filter fun n => n ∈ bad w) : ℝ) * H w ≤ ε / 8 * N w.2 * H w := by
    gcongr; linarith
  have h13 : (H w : ℝ) * ((u - ε / 4) * N w.2 + (1 - u) * cnt Y (N w.2))
      ≤ H w * (cnt (X + Y) (N w.2) + 2 * H w + ε / 8 * N w.2) := by
    have h14 : 0 ≤ u * (H w * H w) := by positivity
    linarith
  have h15 := le_of_mul_le_mul_left h13 hH
  refine hfail w.2 ?_
  rw [cnt_eq_dens, cnt_eq_dens] at h15
  have h16 : (u + (1 - u) * dens Y (N w.2) - ε) * N w.2 ≤ dens (X + Y) (N w.2) * N w.2 := by
    have := mul_nonneg hε.le hNN.le
    linarith
  exact le_of_mul_le_mul_right h16 hNN

end AckelsbergRichterStability
