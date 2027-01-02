import Conjectures.AckelsbergRichterStability.Sparse

/-!
# The sparse exceptional class: the reverse comparison

The comparison with the roles of the two sets exchanged shows that the second set omits exactly one
class in a typical window.  Hence the first set of a late row lies in one class, and the sumset
contains almost every integer outside one class.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

/-- Truncation of the deficits loses too little unless one of the densities vanishes. -/
theorem exists_zero_of_sum {h : ℕ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {ξ : ℕ → ℝ}
    (hξ0 : ∀ j < h, 0 ≤ ξ j) (hξ1 : ∀ j < h, ξ j ≤ 1) (hsum : ∑ j ∈ range h, ξ j = h - 1)
    (hle : (∀ j < h, 0 < ξ j) → ∑ j ∈ range h, min 1 (ξ j + u) ≤ h - 1 + u) :
    ∃ j < h, ξ j = 0 := by
  by_contra! hcon
  have hpos : ∀ j < h, 0 < ξ j := fun j hj => lt_of_le_of_ne (hξ0 j hj) (hcon j hj).symm
  have h1 := hle hpos
  have h2 : ∀ j ∈ range h, 0 ≤ min 1 (ξ j + u) - ξ j := fun j hj =>
    sub_nonneg.2 (le_min (hξ1 j (mem_range.1 hj)) (by linarith))
  have h3 : ∑ j ∈ range h, (min 1 (ξ j + u) - ξ j) ≤ u := by rw [sum_sub_distrib, hsum]; linarith
  have hdef : ∑ j ∈ range h, (1 - ξ j) = 1 := by
    rw [sum_sub_distrib, hsum, sum_const, card_range, nsmul_eq_mul]; ring
  by_cases hbig : ∃ k ∈ range h, u < 1 - ξ k
  · obtain ⟨k, hk, hk'⟩ := hbig
    have h4 : 0 < ∑ j ∈ (range h).erase k, (1 - ξ j) := by
      have h5 : 1 - ξ k + ∑ j ∈ (range h).erase k, (1 - ξ j) = ∑ j ∈ range h, (1 - ξ j) :=
        add_sum_erase (range h) (fun j => 1 - ξ j) hk
      rw [hdef] at h5
      have h6 := hpos k (mem_range.1 hk)
      linarith
    obtain ⟨j, hj, hj'⟩ := exists_lt_of_sum_lt (s := (range h).erase k) (f := fun _ => (0 : ℝ))
      (g := fun j => 1 - ξ j) (by rwa [sum_const_zero])
    obtain ⟨hjk, hjh⟩ := mem_erase.1 hj
    have h7 := sum_le_sum_of_subset_of_nonneg (f := fun j => min 1 (ξ j + u) - ξ j)
      (s := {j, k}) (t := range h) (by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact hjh
        · rwa [mem_singleton.1 hi]) fun i hi _ => h2 i hi
    rw [sum_pair hjk] at h7
    have h8 : min 1 (ξ k + u) - ξ k = u := by rw [min_eq_right (by linarith)]; ring
    have h9 : 0 < min 1 (ξ j + u) - ξ j := sub_pos.2 (lt_min (by linarith) (by linarith))
    linarith
  · push Not at hbig
    have h4 : ∑ j ∈ range h, (min 1 (ξ j + u) - ξ j) = 1 := by
      refine (sum_congr rfl fun j hj => ?_).trans hdef
      rw [min_eq_left (by linarith [hbig j hj])]
    linarith

/-- A lower bound for a cyclic sum by the sections of the first summand. -/
theorem sections_le {Q h D x : ℕ} (hQ0 : 0 < Q) (hQ : h ∣ Q) (hD : 0 < D) (hx : x < h)
    {X Y : Finset ℕ} (hX : X ⊆ range Q) (hY : Y ⊆ range Q) (hYx : ∀ t ∈ Y, t % h = x)
    (hne : ∀ j < h, (X.filter fun t => t % h = j).Nonempty)
    (hm : ∀ q > 0, q ≤ D → h * q ∣ Q → ∀ r < h * q, r % h = x → ∃ p ∈ Y, p % (h * q) = r) :
    ∑ j ∈ range h, min ((Q : ℝ) / h) (#(X.filter fun t => t % h = j) + #Y - Q / h / D)
      ≤ #(cyc Q X Y) := by
  have hh : 0 < h := by omega
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hQh : 0 < Q / h := Nat.div_pos (Nat.le_of_dvd hQ0 hQ) hh
  have hcast : ((Q / h : ℕ) : ℝ) = Q / h := Nat.cast_div hQ hhR
  have hYY : (Y.filter fun t => t % h = x) = Y := filter_true_of_mem hYx
  have hcY : #(sect Q h x Y) = #Y := by rw [card_sect hQ hx hY, hYY]
  have key : ∀ j ∈ range h, min ((Q : ℝ) / h) (#(X.filter fun t => t % h = j) + #Y - Q / h / D)
      ≤ #((cyc Q X Y).filter fun t => t % h = (j + x) % h) := by
    intro j hj
    have hj := mem_range.1 hj
    have h1 := kneser_lower (Q := Q / h) (D := D) (X := sect Q h j X) (Y := sect Q h x Y) hQh hD
      (filter_subset _ _) (filter_subset _ _)
      (by rw [← card_pos, card_sect hQ hj hX, card_pos]; exact hne j hj)
      fun q hq hqD hqQ r hr => by
        have h2 : h * q ∣ Q := by
          obtain ⟨k, rfl⟩ := hQ
          rw [Nat.mul_div_cancel_left _ hh] at hqQ
          exact Nat.mul_dvd_mul_left h hqQ
        have h3 : x + h * r < h * q := by
          have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hr)
          rw [Nat.mul_succ] at this
          omega
        have h4 : (x + h * r) % h = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
        obtain ⟨p, hp, hpr⟩ := hm q hq hqD h2 (x + h * r) h3 h4
        have h5 : x + h * (p / h) = p := by
          conv_lhs => rw [← hYx p hp]
          exact Nat.mod_add_div p h
        refine ⟨p / h, mem_sect.2 ⟨(lt_div_of_class hQ hx).2 ?_, by rwa [h5]⟩, ?_⟩
        · rw [h5]; exact mem_range.1 (hY hp)
        · rw [Nat.mod_mul] at hpr
          have h6 : p % h = x := hYx p hp
          exact Nat.eq_of_mul_eq_mul_left hh (by omega)
    rw [card_sect hQ hj hX, hcY, hcast] at h1
    refine h1.trans (Nat.cast_le.2 ?_)
    have h2 := card_cyc_sect (X := X.filter fun t => t % h = j) (Y := Y) hQ0 hQ hx (x := j)
    have h3 : sect Q h j (X.filter fun t => t % h = j) = sect Q h j X := by
      ext i
      rw [mem_sect, mem_sect, mem_filter, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      tauto
    rw [h3, hYY] at h2
    refine h2.trans (card_le_card fun t ht => ?_)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_cyc.1 ht
    obtain ⟨ha, ha'⟩ := mem_filter.1 ha
    refine mem_filter.2 ⟨mem_cyc.2 ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [Nat.mod_mod_of_dvd _ hQ, Nat.add_mod, ha', hYx b hb]
  refine (sum_le_sum key).trans ?_
  have h1 : ∑ j ∈ range h, #((cyc Q X Y).filter fun t => t % h = (j + x) % h) ≤ #(cyc Q X Y) := by
    rw [card_eq_sum_card_fiberwise (f := fun t => t % h) (s := cyc Q X Y) (t := range h)
      fun t _ => mem_coe.2 (mem_range.2 (Nat.mod_lt t hh))]
    have hinj : Set.InjOn (fun j => (j + x) % h) (range h : Set ℕ) := by
      intro i hi j hj hij
      have hi := mem_range.1 (mem_coe.1 hi)
      have hj := mem_range.1 (mem_coe.1 hj)
      have h2 : i ≡ j [MOD h] := Nat.ModEq.add_right_cancel' x hij
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
    rw [← sum_image (f := fun i => #((cyc Q X Y).filter fun t => t % h = i)) hinj]
    exact sum_le_sum_of_subset (image_subset_iff.2 fun j _ => mem_range.2 (Nat.mod_lt _ hh))
  exact_mod_cast h1

variable {α β : ℝ} {A B : ℕ → Set ℕ} {N H n : ℕ × ℕ → ℕ} {wit : ℕ → ℕ}
  {bad : ℕ × ℕ → Finset ℕ} {h x y : ℕ}

open Classical in
/-- **The second set omits one class in a typical window.** -/
theorem Base.reverse (B0 : Base α β A B N H n h x y) (S : Scale α β A B N H wit bad)
    (R : Rows α β A B N) (hv : h * β - h + 1 = 0) :
    ∃ m : ℕ × ℕ → ℕ, ∃ j₀ < h,
      Tendsto (fun w => (#(window (A w.1 + B w.1) (m w) (H w)) : ℝ) / H w) bilim (𝓝 (α + β)) ∧
      Tendsto (fun w => (#((range (H w)).filter fun t => t % h ≠ j₀ ∧ m w + t ∉ B w.1) : ℝ) / H w)
        bilim (𝓝 0) := by
  have hh : 0 < h := by have := B0.hx; omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  set u := (h : ℝ) * α with hu
  have hu0 : 0 < u := mul_pos hhR R.hα
  have hσ : h * (α + β) = h - 1 + u := by rw [hu]; linarith
  have hu1 : u < 1 := by
    have := mul_lt_mul_of_pos_left R.hσ hhR
    linarith
  obtain ⟨m, hm, hmex, hmC⟩ := S.exists_typical R (excl := fun k w => (Icc 1 (N w)).filter fun m =>
      n w + m ∈ Icc 1 (N w) ∧ (n w + m ∈ bad w ∨ 1 / ((k : ℝ) + 1) * H w <
        |(#(window (A w.1 + B w.1) (n w + m) (H w)) : ℝ) - (α + β) * H w|))
    (fun k l w hkl => by
      refine monotone_filter_right _ fun m _ hm => ⟨hm.1, hm.2.imp id fun h1 => lt_of_le_of_lt ?_ h1⟩
      gcongr)
    (fun k => by
      refine squeeze_zero (fun w => by positivity) (fun w => ?_)
        (S.typical R (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
      refine card_le_card_of_injOn (fun m => n w + m) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h)
      intro m hm
      have hm := (mem_filter.1 (mem_coe.1 hm)).2
      exact mem_coe.2 (mem_filter.2 hm))
  have hlimC : Tendsto (fun w => (#(window (A w.1 + B w.1) (n w + m w) (H w)) : ℝ) / H w) bilim
      (𝓝 (α + β)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hmex k, hm, B0.start, S.pos] with w h1 h2 h3 h4
    have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h4
    have h5 : n w + m w ∈ Icc 1 (N w) := mem_Icc.2 (by omega)
    have h6 : m w ∈ Icc 1 (N w) := mem_Icc.2 (by omega)
    have h7 : ¬ 1 / ((k : ℝ) + 1) * H w
        < |(#(window (A w.1 + B w.1) (n w + m w) (H w)) : ℝ) - (α + β) * H w| := fun h7 =>
      h1 (mem_filter.2 ⟨h6, h5, .inr h7⟩)
    have h8 : (#(window (A w.1 + B w.1) (n w + m w) (H w)) : ℝ) / H w - (α + β)
        = (#(window (A w.1 + B w.1) (n w + m w) (H w)) - (α + β) * H w) / H w := by
      field_simp
    rw [Real.dist_eq, h8, abs_div, Nat.abs_cast, div_lt_iff₀ hH]
    refine (not_lt.1 h7).trans_lt ?_
    gcongr
  have hε : Tendsto (fun w : ℕ × ℕ => 1 / ((w.1 : ℝ) + 1)) bilim (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst_bilim
  have hPI : ∀ w, sec A H n h x w ⊆ Icc 1 (H w) := fun w t ht => by
    have := (mem_sec.1 ht).1
    exact mem_Icc.2 ⟨this.1, this.2.le⟩
  obtain ⟨Q, X, Y, hdvd, M⟩ := exists_localModel (W := (bilim : Filter (ℕ × ℕ))) (n := m)
    (S := fun w => B w.1) (C := fun w => {c | n w + c ∈ A w.1 + B w.1})
    (P := sec A H n h x) (wit := fun w => wit w.1) (D := fun w => w.1.factorial) S.top hε
    (Eventually.of_forall hPI)
    (Eventually.of_forall fun w => by
      rintro c ⟨b, hb, t, ht, rfl⟩
      exact Set.mem_add.2 ⟨n w + t, (mem_sec.1 (mem_coe.1 ht)).2.1, b, hb, by
        change n w + t + b = n w + (b + t); ring⟩) (by
      filter_upwards [S.model, hm] with w h3 h4
      obtain ⟨Q, a1, a2, a3, a4⟩ := h3 (m w) (mem_Icc.2 (by omega)) h4.2.2
      exact ⟨Q, a1, a2, a3, (a4 _ (hPI w)).2⟩)
  have hlimB : Tendsto (fun w => (#(window (B w.1) (m w) (H w)) : ℝ) / H w) bilim (𝓝 β) := by
    refine lim_of_sub S.pos (window_lim S.discB ?_)
    filter_upwards [hm, S.lt R one_pos] with w h1 h2
    have : H w < N w := by rw [one_mul] at h2; exact_mod_cast h2
    omega
  have hX := M.limX hlimB
  have hY := M.limY (B0.lim_sec S R)
  have hQd : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), h ∣ Q w := by
    filter_upwards [hdvd, tendsto_fst_bilim.eventually_ge_atTop h] with w h1 h2
    exact (Nat.dvd_factorial hh h2).trans h1
  have hQ0 : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 0 < Q w := M.topQ.eventually_gt_atTop 0
  have hXr : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), X w ⊆ range (Q w) :=
    M.subX.mono fun w hw => hw.trans (window_subset_range _ _ _)
  have hmeet : ∀ D : ℕ, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∀ q < D + 1, 0 < q → ∀ r < h * q,
      r % h = x → ∃ p ∈ Y w, p % (h * q) = r := by
    intro D
    refine eventually_forall_lt (W := (bilim : Filter (ℕ × ℕ))) (p := fun w q => 0 < q → ∀ r < h * q,
      r % h = x → ∃ p ∈ Y w, p % (h * q) = r) _ fun q _ => ?_
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exact Eventually.of_forall fun w h => by omega
    refine (eventually_forall_lt (W := (bilim : Filter (ℕ × ℕ))) (p := fun w r =>
      r % h = x → ∃ p ∈ Y w, p % (h * q) = r) (h * q) fun r hr => ?_).mono fun w hw _ => hw
    by_cases hrx : r % h = x
    · obtain ⟨c, hc, hc'⟩ := B0.sec_classes S R hv (Nat.mul_pos hh h0) (dvd_mul_right h q) hr hrx
      filter_upwards [hc', M.missY.eventually_lt_const hc, S.pos] with w h1 h2 h3 _
      rw [div_lt_iff₀ (Nat.cast_pos.2 h3)] at h2
      by_contra! hcon
      have h4 : (sec A H n h x w).filter (fun t => t % (h * q) = r) ⊆ sec A H n h x w \ Y w := by
        intro t ht
        obtain ⟨h5, h6⟩ := mem_filter.1 ht
        exact mem_sdiff.2 ⟨h5, fun h7 => hcon t h7 h6⟩
      have h5 : (#((sec A H n h x w).filter fun t => t % (h * q) = r) : ℝ)
          ≤ #(sec A H n h x w \ Y w) := by exact_mod_cast card_le_card h4
      linarith
    · exact Eventually.of_forall fun w h => (hrx h).elim
  have hbd : ∀ j, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)),
      0 ≤ (#((X w).filter fun t => t % h = j) : ℝ) / Q w ∧
      (#((X w).filter fun t => t % h = j) : ℝ) / Q w ≤ 1 := by
    intro j
    filter_upwards [hXr] with w h1
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
    have := (card_filter_le (X w) fun t => t % h = j).trans (card_le_card h1)
    rw [card_range] at this
    exact_mod_cast this
  choose ξ hξ0 hξ using fun j => exists_lim_Icc bilim (hbd j)
  have hsumX : ∑ j ∈ range h, ξ j = β := by
    have h1 := tendsto_finsetSum (range h) fun j _ => hξ j
    refine tendsto_nhds_unique (h1.congr' ?_) hX
    filter_upwards with w
    rw [← sum_div, card_eq_sum_card_fiberwise (f := fun t => t % h) (s := X w) (t := range h)
      fun t _ => mem_coe.2 (mem_range.2 (Nat.mod_lt t hh))]
    push_cast; rfl
  have hcyc : ∀ ε > 0, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)),
      (#(cyc (Q w) (X w) (Y w)) : ℝ) / Q w ≤ α + β + ε := by
    intro ε hε
    have h1 := (M.rescale (f := fun w =>
      (#(window (A w.1 + B w.1) (n w + m w) (H w)) : ℝ))).1 hlimC
    filter_upwards [M.sum_le (half_pos hε), h1.eventually_lt_const
      (show α + β < α + β + ε / 2 by linarith), hQ0, M.le] with w h2 h3 h4 h5
    have hQ' : (0 : ℝ) < Q w := Nat.cast_pos.2 h4
    have h6 : window {c | n w + c ∈ A w.1 + B w.1} (m w) (H w)
        = window (A w.1 + B w.1) (n w + m w) (H w) := by
      ext t; rw [mem_window, mem_window, add_assoc]; rfl
    rw [h6] at h2
    rw [div_lt_iff₀ hQ'] at h3
    rw [div_le_iff₀ hQ']
    have h7 : (H w : ℝ) ≤ Q w := by exact_mod_cast h5
    have h8 : ε / 2 * H w ≤ ε / 2 * Q w := by gcongr
    linarith
  obtain ⟨j₀, hj₀, hzero⟩ := exists_zero_of_sum hu0 hu1 (h := h) (ξ := fun j => h * ξ j)
    (fun j _ => mul_nonneg hhR.le (hξ0 j).1) (fun j hj => by
      have h1 : ξ j ≤ 1 / h := by
        refine le_of_tendsto_of_tendsto (hξ j) (lim_cls (z := j) M.topQ hj) ?_
        filter_upwards [hXr] with w h1
        refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun t ht => ?_))
          (Nat.cast_nonneg _)
        obtain ⟨h2, h3⟩ := mem_filter.1 ht
        exact mem_cls.2 ⟨⟨Nat.zero_le _, mem_range.1 (h1 h2)⟩, h3⟩
      calc (h : ℝ) * ξ j ≤ h * (1 / h) := by gcongr
        _ = 1 := by field_simp)
    (by rw [← mul_sum, hsumX]; linarith) (fun hpos => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨D, hD⟩ := exists_nat_gt (2 * h / ε)
      have hD0 : (0 : ℝ) < D := lt_trans (by positivity) hD
      have hD' : 0 < D := Nat.cast_pos.1 hD0
      have hDε : (h : ℝ) * (1 / D) ≤ ε / 2 := by
        rw [div_lt_iff₀ hε] at hD
        rw [mul_one_div, div_le_iff₀ hD0]; linarith
      have hne : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∀ j < h,
          ((X w).filter fun t => t % h = j).Nonempty :=
        eventually_forall_lt h fun j hj => by
          filter_upwards [(hξ j).eventually_const_lt (pos_of_mul_pos_right (hpos j hj) hhR.le)]
            with w h1
          rw [nonempty_iff_ne_empty]
          intro h2
          rw [h2, card_empty, Nat.cast_zero, zero_div] at h1
          exact lt_irrefl _ h1
      have hlim : Tendsto (fun w => ∑ j ∈ range h, min 1 (h * ((#((X w).filter fun t =>
          t % h = j) : ℝ) / Q w) + h * ((#(Y w) : ℝ) / Q w) - 1 / D)) bilim
          (𝓝 (∑ j ∈ range h, min 1 (h * ξ j + h * α - 1 / D))) :=
        tendsto_finsetSum _ fun j _ => tendsto_const_nhds.min
          ((((hξ j).const_mul _).add (hY.const_mul _)).sub_const _)
      have h1 : ∑ j ∈ range h, min 1 (h * ξ j + h * α - 1 / D) ≤ h * (α + β + ε / (2 * h)) := by
        refine le_of_tendsto hlim ?_
        filter_upwards [hne, hXr, hQd, hQ0, hmeet D, M.subY, hcyc (ε / (2 * h)) (by positivity)]
          with w a1 a2 a3 a4 a5 a6 a7
        have hQ' : (0 : ℝ) < Q w := Nat.cast_pos.2 a4
        have h2 := sections_le a4 a3 hD' B0.hx a2 a6.2
          (fun t ht => (mem_sec.1 (a6.1 ht)).2.2) a1
          fun q hq hqD _ r hr hrx => a5 q (by omega) hq r hr hrx
        have h3 : ∀ j, min 1 (h * ((#((X w).filter fun t => t % h = j) : ℝ) / Q w)
            + h * ((#(Y w) : ℝ) / Q w) - 1 / D) = h / Q w * min ((Q w : ℝ) / h)
              (#((X w).filter fun t => t % h = j) + #(Y w) - Q w / h / D) := by
          intro j
          rw [mul_min_of_nonneg _ _ (by positivity)]
          congr 1 <;> field_simp
        rw [sum_congr rfl fun j _ => h3 j, ← mul_sum]
        calc _ ≤ h / Q w * (#(cyc (Q w) (X w) (Y w)) : ℝ) := by gcongr
          _ = h * ((#(cyc (Q w) (X w) (Y w)) : ℝ) / Q w) := by ring
          _ ≤ _ := by gcongr
      have h2 : ∑ j ∈ range h, min 1 (h * ξ j + u)
          ≤ ∑ j ∈ range h, (min 1 (h * ξ j + h * α - 1 / D) + 1 / D) := by
        refine sum_le_sum fun j _ => ?_
        rw [← min_add_add_right]
        refine min_le_min ?_ (by rw [sub_add_cancel])
        have : (0 : ℝ) < 1 / D := by positivity
        linarith
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h2
      have h3 : (h : ℝ) * (α + β + ε / (2 * h)) = h * (α + β) + ε / 2 := by field_simp
      rw [h3, hσ] at h1
      linarith)
  have hzero : ξ j₀ = 0 := by
    rcases mul_eq_zero.1 hzero with h1 | h1
    · exact (hhR.ne' h1).elim
    · exact h1
  refine ⟨m, j₀, hj₀, hmC, ?_⟩
  have h1 : Tendsto (fun w => (#((range (Q w)).filter fun t => t % h ≠ j₀ ∧ t ∉ X w) : ℝ) / Q w)
      bilim (𝓝 0) := by
    have h2 := ((lim_cls (z := j₀) M.topQ hj₀).const_sub 1).sub (hX.sub (hξ j₀))
    have h3 : 1 - 1 / (h : ℝ) - (β - ξ j₀) = 0 := by rw [hzero]; field_simp; linarith
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [hXr, hQ0] with w a1 a2
    have hQ' : (Q w : ℝ) ≠ 0 := by exact_mod_cast a2.ne'
    have b1 := card_filter_add_card_filter_not (s := range (Q w)) (fun t => t % h = j₀)
    have b2 : (range (Q w)).filter (fun t => t % h = j₀) = cls 0 (Q w) h j₀ := by
      ext t; simp [mem_cls]
    have b3 := card_filter_add_card_filter_not (s := (range (Q w)).filter fun t => ¬ t % h = j₀)
      (fun t => t ∈ X w)
    have b4 := card_filter_add_card_filter_not (s := X w) (fun t => t % h = j₀)
    rw [filter_filter, filter_filter] at b3
    have b5 : (range (Q w)).filter (fun t => ¬ t % h = j₀ ∧ t ∈ X w)
        = (X w).filter fun t => ¬ t % h = j₀ := by
      ext t
      rw [mem_filter, mem_filter]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨a1 h.1, h.2, h.1⟩⟩
    rw [b5] at b3
    rw [b2, card_range] at b1
    have c1 : (#(cls 0 (Q w) h j₀) : ℝ) + #((range (Q w)).filter fun t => ¬ t % h = j₀) = Q w := by
      exact_mod_cast b1
    have c2 : (#((X w).filter fun t => ¬ t % h = j₀) : ℝ)
        + #((range (Q w)).filter fun t => ¬ t % h = j₀ ∧ t ∉ X w)
        = #((range (Q w)).filter fun t => ¬ t % h = j₀) := by exact_mod_cast b3
    have c3 : (#((X w).filter fun t => t % h = j₀) : ℝ) + #((X w).filter fun t => ¬ t % h = j₀)
        = #(X w) := by exact_mod_cast b4
    field_simp
    simp only [ne_eq]
    linarith
  have h2 := (M.rescale (f := fun w =>
    (#((range (Q w)).filter fun t => t % h ≠ j₀ ∧ t ∉ X w) : ℝ))).2 h1
  refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ h2
  filter_upwards [M.subX, M.le] with w a1 a2
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun t ht => ?_)) (Nat.cast_nonneg _)
  obtain ⟨b1, b2, b3⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨mem_range.2 ((mem_range.1 b1).trans_le a2), b2, fun b4 =>
    b3 (mem_window.1 (a1 b4)).2⟩

open Classical in
/-- **The structure of the late rows in the sparse case.** -/
theorem Base.sparse_rows (B0 : Base α β A B N H n h x y) (S : Scale α β A B N H wit bad)
    (R : Rows α β A B N) (hv : h * β - h + 1 = 0) :
    ∀ᶠ i in (nu : Filter ℕ), ∃ r < h, (∀ a ∈ A i, a % h = r) ∧
      Tendsto (fun s => (#((Icc 1 (N (i, s))).filter fun t =>
        t % h ≠ (r + y) % h ∧ t ∉ A i + B i) : ℝ) / N (i, s)) nu (𝓝 0) := by
  have hh : 0 < h := by have := B0.hx; omega
  have hα := R.hα
  have hone : ∀ᶠ i in (nu : Filter ℕ), ∃ r < h, ∀ a ∈ A i, a % h = r := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    obtain ⟨m, j₀, hj₀, hC, hB⟩ := B0.reverse S R hv
    have h1 : ∀ᶠ i in (nu : Filter ℕ), ∃ a ∈ A i, ∃ a' ∈ A i, a % h ≠ a' % h := by
      filter_upwards [hcon] with i hi
      push Not at hi
      obtain ⟨a, ha, -⟩ := hi 0 hh
      obtain ⟨a', ha', hne⟩ := hi (a % h) (Nat.mod_lt a hh)
      exact ⟨a', ha', a, ha, hne⟩
    choose! a ha a' ha' hne using fun i (hi : ∃ a ∈ A i, ∃ a' ∈ A i, a % h ≠ a' % h) => hi
    have h2 := ((hC.add hB).add hB).add (S.const fun i => a i + a' i)
    rw [add_zero, add_zero, add_zero] at h2
    have h3 : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), ∃ a ∈ A w.1, ∃ a' ∈ A w.1, a % h ≠ a' % h :=
      eventually_bilim.2 (h1.mono fun i hi => Eventually.of_forall fun _ => hi)
    obtain ⟨w, h4, h5, h6⟩ := ((h2.eventually_lt_const R.hσ).and (h3.and S.pos)).exists
    have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h6
    set V := (range (H w)).filter fun t => t % h ≠ j₀ ∧ m w + t ∉ B w.1
    have h7 : range (H w) ⊆ ((window (A w.1 + B w.1) (m w) (H w) ∪ V.image fun t => t + a w.1) ∪
        V.image fun t => t + a' w.1) ∪ range (a w.1 + a' w.1) := by
      intro t ht
      have ht := mem_range.1 ht
      rcases lt_or_ge t (a w.1 + a' w.1) with c1 | c1
      · exact mem_union_right _ (mem_range.2 c1)
      refine mem_union_left _ ?_
      have hstep : ∀ b ∈ A w.1, b ≤ t → (t - b) % h ≠ j₀ →
          t ∈ window (A w.1 + B w.1) (m w) (H w) ∨ t ∈ V.image fun t => t + b := by
        intro b hb hbt hj
        by_cases c2 : m w + (t - b) ∈ B w.1
        · exact .inl (mem_window.2 ⟨ht, Set.mem_add.2 ⟨b, hb, _, c2, by omega⟩⟩)
        · exact .inr (mem_image.2 ⟨t - b, mem_filter.2 ⟨mem_range.2 (by omega), hj, c2⟩, by omega⟩)
      by_cases c3 : (t - a w.1) % h = j₀
      · have c4 : (t - a' w.1) % h ≠ j₀ := by
          intro c4
          refine hne w.1 h5 ?_
          have c5 : t - a w.1 ≡ t - a' w.1 [MOD h] := c3.trans c4.symm
          have c6 := c5.add_right (a w.1)
          rw [Nat.sub_add_cancel (by omega)] at c6
          have c7 : t - a' w.1 + a' w.1 ≡ t - a' w.1 + a w.1 [MOD h] := by
            rw [Nat.sub_add_cancel (by omega)]; exact c6
          exact (Nat.ModEq.add_left_cancel' _ c7).symm
        rcases hstep _ (ha' w.1 h5) (by omega) c4 with c5 | c5
        · exact mem_union_left _ (mem_union_left _ c5)
        · exact mem_union_right _ c5
      · rcases hstep _ (ha w.1 h5) (by omega) c3 with c5 | c5
        · exact mem_union_left _ (mem_union_left _ c5)
        · exact mem_union_left _ (mem_union_right _ c5)
    have h8 := card_le_card h7
    have h9 := card_union_le ((window (A w.1 + B w.1) (m w) (H w) ∪ V.image fun t => t + a w.1) ∪
        V.image fun t => t + a' w.1) (range (a w.1 + a' w.1))
    have h10 := card_union_le (window (A w.1 + B w.1) (m w) (H w) ∪ V.image fun t => t + a w.1)
      (V.image fun t => t + a' w.1)
    have h11 := card_union_le (window (A w.1 + B w.1) (m w) (H w)) (V.image fun t => t + a w.1)
    have h12 : #(V.image fun t => t + a w.1) ≤ #V := card_image_le
    have h13 : #(V.image fun t => t + a' w.1) ≤ #V := card_image_le
    rw [card_range] at h8 h9
    have h14 : H w ≤ #(window (A w.1 + B w.1) (m w) (H w)) + #V + #V + (a w.1 + a' w.1) := by omega
    have h15 : (H w : ℝ) ≤ #(window (A w.1 + B w.1) (m w) (H w)) + #V + #V + (a w.1 + a' w.1 : ℕ) := by
      exact_mod_cast h14
    rw [← add_div, ← add_div, ← add_div, div_lt_one hH] at h4
    linarith
  have hmiss := eventually_bilim.1 (B0.missB.eventually_lt_const (show 0 < α / 8 by positivity))
  filter_upwards [hone, hmiss] with i ⟨r, hr, hi⟩ h1
  refine ⟨r, hr, hi, ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun s => by positivity) ?_ (S.rowSmall i)
  filter_upwards [h1, (S.rowA i).eventually_lt_const (show 0 < α / 8 by positivity),
    (S.row i).eventually_gt_atTop ⌈8 / α⌉₊] with s a1 a2 a3
  have hH : (0 : ℝ) < H (i, s) := Nat.cast_pos.2 (by omega)
  have hH8 : 8 < α * H (i, s) := by
    have : 8 / α < H (i, s) := (Nat.le_ceil _).trans_lt (by exact_mod_cast a3)
    rw [div_lt_iff₀ hα] at this; linarith
  rw [div_lt_iff₀ hH] at a1 a2
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  refine (card_le_card (t := Icc 1 (H (i, s))) fun t ht => ?_).trans_eq (by simp)
  obtain ⟨b1, b2, b3⟩ := mem_filter.1 ht
  have b1 := mem_Icc.1 b1
  refine mem_Icc.2 ⟨b1.1, ?_⟩
  by_contra hlt
  have c1 := card_window_disc (S := A i) (d := α) (n := t - H (i, s)) (H := H (i, s))
    (N := N (i, s)) (by omega) (by omega)
  have c2 := (abs_le.1 c1).1
  have c3 : #(window (A i) (t - H (i, s)) (H (i, s))) ≤ #(((range (H (i, s))).filter fun t =>
      t % h ≠ y ∧ t ∉ B i) ∪ {H (i, s)}) := by
    refine card_le_card_of_injOn (fun k => H (i, s) - k) ?_ ?_
    · intro k hk
      obtain ⟨d1, d2⟩ := mem_window.1 (mem_coe.1 hk)
      refine mem_coe.2 ?_
      change H (i, s) - k ∈ _
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0]; exact mem_union_right _ (mem_singleton.2 rfl)
      have d3 : t - H (i, s) + k + (H (i, s) - k) = t := by omega
      refine mem_union_left _ (mem_filter.2 ⟨mem_range.2 (by omega), fun d4 => b2 ?_,
        fun d4 => b3 ?_⟩)
      · rw [← d3, Nat.add_mod, hi _ d2, d4]
      · exact Set.mem_add.2 ⟨_, d2, _, d4, d3⟩
    · intro k hk l hl hkl
      have d1 := (mem_window.1 (mem_coe.1 hk)).1
      have d2 := (mem_window.1 (mem_coe.1 hl)).1
      have d3 : H (i, s) - k = H (i, s) - l := hkl
      omega
  have c4 := c3.trans (card_union_le _ _)
  rw [card_singleton] at c4
  have c5 : (#(window (A i) (t - H (i, s)) (H (i, s))) : ℝ)
      ≤ #((range (H (i, s))).filter fun t => t % h ≠ y ∧ t ∉ B i) + 1 := by exact_mod_cast c4
  linarith

end AckelsbergRichterStability
