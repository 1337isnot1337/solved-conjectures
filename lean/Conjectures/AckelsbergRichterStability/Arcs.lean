import Conjectures.AckelsbergRichterStability.Rows
import Conjectures.AckelsbergRichterStability.Classes

/-!
# The structure of one early window

`exists_base` applies the cyclic input at one typical start near the beginning of the sample.  The
outcome is recorded as facts on the actual sets: `Base` contains what is common to both cases and
`Arcs` contains the description by parallel arcs in the case of positive intervals.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

open Classical in
/-- The information on a typical window that is common to both cases. -/
structure Base (α β : ℝ) (A B : ℕ → Set ℕ) (N H n : ℕ × ℕ → ℕ) (h x y : ℕ) : Prop where
  hx : x < h
  hy : y < h
  nonneg : 0 ≤ h * β - h + 1
  start : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 1 ≤ n w ∧ 4 * n w ≤ N w
  limC : Tendsto (fun w => (#(window (A w.1 + B w.1) (n w) (H w)) : ℝ) / H w) bilim (𝓝 (α + β))
  classA : Tendsto (fun w => (#((window (A w.1) (n w) (H w)).filter fun t => t % h ≠ x) : ℝ) / H w)
    bilim (𝓝 0)
  missB : Tendsto (fun w => (#((range (H w)).filter fun t => t % h ≠ y ∧ t ∉ B w.1) : ℝ) / H w)
    bilim (𝓝 0)

open Classical in
/-- The description of a typical window by parallel arcs, of centers `c`, `e` and lengths
`h α`, `h β - h + 1`. -/
structure Arcs (α β : ℝ) (A B : ℕ → Set ℕ) (H n : ℕ × ℕ → ℕ) (h x y : ℕ) (θ : ℕ × ℕ → 𝕋)
    (c e : 𝕋) : Prop where
  inA : ∀ η > 0, Tendsto (fun w => (#((window (A w.1) (n w) (H w)).filter fun t =>
    ¬ (t % h = x ∧ ‖t • θ w - c‖ ≤ h * α / 2 + η)) : ℝ) / H w) bilim (𝓝 0)
  fullA : Tendsto (fun w => (#((range (H w)).filter fun t => (t % h = x ∧
    ‖t • θ w - c‖ ≤ h * α / 2) ∧ n w + t ∉ A w.1) : ℝ) / H w) bilim (𝓝 0)
  outC : ∀ η > 0, Tendsto (fun w => (#((window (A w.1 + B w.1) (n w) (H w)).filter fun t =>
    t % h = (x + y) % h ∧ ¬ ‖t • θ w - (c + e)‖ ≤ (h * α + (h * β - h + 1)) / 2 + η) : ℝ) / H w)
    bilim (𝓝 0)
  grid : ∀ q > 0, h ∣ q → ∀ r < q, r % h = y → ∀ η > 0, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)),
    ∃ b, b % q = r ∧ (b : ℝ) ≤ η * H w ∧ ‖b • θ w - e‖ ≤ (h * β - h + 1) / 2 + η
  period : ∃ Q : ℕ × ℕ → ℕ, (∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 0 < Q w ∧ Q w • θ w = 0) ∧
    Tendsto (fun w => (Q w : ℝ) / H w) bilim (𝓝 1)
  order : ∀ k > 0, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), (k * h) • θ w ≠ 0

variable {α β : ℝ} {A B : ℕ → Set ℕ} {N H : ℕ × ℕ → ℕ} {wit : ℕ → ℕ} {bad : ℕ × ℕ → Finset ℕ}

theorem exists_base (hG : GriesmerTheorem) (R : Rows α β A B N) (S : Scale α β A B N H wit bad) :
    ∃ n h x y, Base α β A B N H n h x y ∧
      (0 < h * β - h + 1 → ∃ θ c e, Arcs α β A B H n h x y θ c e) := by
  classical
  obtain ⟨n, hn, -, hc⟩ := S.exists_typical R (excl := fun _ _ => ∅) (fun _ _ _ _ => le_rfl)
    (fun _ => by simp)
  have hn' : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), n w ∈ Icc 1 (N w) ∧ n w ∉ bad w :=
    hn.mono fun w h => ⟨mem_Icc.2 (by omega), h.2.2⟩
  obtain ⟨Q, X, Y, M, hm, ha, hb⟩ := S.exists_model R hn'
  have hup : ∀ ε > 0, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)),
      (#(window (A w.1 + B w.1) (n w) (H w)) : ℝ) ≤ (α + β + ε) * H w := by
    intro ε hε
    filter_upwards [hc.eventually_lt_const (show α + β < α + β + ε by linarith), S.pos]
      with w h1 h2
    rw [div_lt_iff₀ (Nat.cast_pos.2 h2)] at h1
    exact h1.le
  have hm' : ∀ q > 0, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), q ∣ Q w → ∀ r < q, ∃ y ∈ Y w, y % q = r :=
    fun q hq => (hm q hq).mono fun w h _ => h.2
  have hin := M.cycIn ha hb hm' hup
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 < 2 ^ k * α := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / α) (one_lt_two (α := ℝ))
    exact ⟨k, by rwa [div_lt_iff₀ R.hα] at hk⟩
  obtain ⟨h, x, y, O⟩ := cyclic_input hG bilim k Q X Y α β hin R.hα R.hβ R.hσ hk
  have hh : 0 < h := by have := O.hx; omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have hQpos : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), 0 < Q w := M.topQ.eventually_gt_atTop 0
  have small : ∀ {f g : ℕ × ℕ → ℕ}, (∀ᶠ w in (bilim : Filter (ℕ × ℕ)), f w ≤ g w) →
      Tendsto (fun w => (g w : ℝ) / H w) bilim (𝓝 0) →
      Tendsto (fun w => (f w : ℝ) / H w) bilim (𝓝 0) := by
    intro f g hfg hg
    refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ hg
    filter_upwards [hfg] with w hw
    gcongr
  refine ⟨n, h, x, y, ⟨O.hx, O.hy, O.nonneg, hn.mono fun w hw => ⟨hw.1, hw.2.1⟩, hc, ?_, ?_⟩, ?_⟩
  · refine small ?_ M.missX
    filter_upwards [O.classX, M.le] with w h1 h2
    refine card_le_card fun t ht => ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 ht
    have h3 := mem_window.1 h3
    exact mem_sdiff.2 ⟨mem_window.2 ⟨h3.1.trans_le h2, h3.2⟩, fun h5 => h4 (h1 t h5)⟩
  · have h0 := (M.rescale (f := fun w => (#((range (Q w)).filter fun t => t % h ≠ y ∧ t ∉ Y w) : ℝ))).2
      O.miss
    refine small ?_ h0
    filter_upwards [M.subY, M.le] with w h1 h2
    refine card_le_card fun t ht => ?_
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 ht
    have h3 := mem_range.1 h3
    exact mem_filter.2 ⟨mem_range.2 (h3.trans_le h2), h4, fun h6 => h5 (mem_pre.1 (h1.1 h6)).2⟩
  intro hv
  obtain ⟨θ, c, e, t1, t2, t3⟩ := O.arcs hv
  set u := (h : ℝ) * α
  set v := (h : ℝ) * β - h + 1
  have hu : 0 < u := mul_pos hhR R.hα
  have huv : u + v < 1 := by
    have : u + v = 1 - h * (1 - (α + β)) := by simp only [u, v]; ring
    rw [this]
    have := mul_pos hhR (sub_pos.2 R.hσ)
    linarith
  have hequi : EquiAlong (bilim : Filter (ℕ × ℕ)) (fun w => cls 0 (Q w) h x) θ :=
    equi_period O.hx (by filter_upwards [hQpos, O.dvd, t1] with w a b c using ⟨a, b, c⟩) t2
  have hcl : ∀ r ≥ 0, r ≤ 1 / 2 → Tendsto (fun w => (#((range (Q w)).filter fun t => t % h = x ∧
      ‖t • θ w - c‖ ≤ r) : ℝ) / H w) bilim (𝓝 (2 * r / h)) := by
    intro r hr0 hr1
    refine (M.rescale (f := fun w => (#((range (Q w)).filter fun t => t % h = x ∧
      ‖t • θ w - c‖ ≤ r) : ℝ))).2 ?_
    refine ((hequi.arc c hr0 hr1).div_const (h : ℝ)).congr' ?_
    filter_upwards [hQpos, O.dvd] with w a b
    have e1 : (cls 0 (Q w) h x).filter (fun t => ‖t • θ w - c‖ ≤ r)
        = (range (Q w)).filter fun t => t % h = x ∧ ‖t • θ w - c‖ ≤ r := by
      ext t; simp only [mem_filter, mem_cls, mem_range, Nat.zero_le, true_and, and_assoc]
    have e2 : (#(cls 0 (Q w) h x) : ℝ) = Q w / h := by
      have h1 := card_outside b O.hx
      have h2 := card_filter_add_card_filter_not (s := range (Q w)) (fun t => t % h = x)
      have h3 : (range (Q w)).filter (fun t => t % h = x) = cls 0 (Q w) h x := by
        ext t; simp only [mem_filter, mem_cls, mem_range, Nat.zero_le, true_and]
      rw [h3, card_range] at h2
      have h4 : (#(cls 0 (Q w) h x) : ℝ) + #((range (Q w)).filter fun t => t % h ≠ x) = Q w := by
        exact_mod_cast h2
      linarith
    rw [e1, e2]
    have : (Q w : ℝ) ≠ 0 := by exact_mod_cast a.ne'
    field_simp
  refine ⟨θ, c, e, ⟨fun η hη => ?_, ?_, fun η hη => ?_, fun q hq hhq r hr hry η hη => ?_,
    ⟨Q, hQpos.and t1, M.ratio⟩, t2⟩⟩
  · refine small ?_ M.missX
    filter_upwards [O.classX, M.le, t3 η hη] with w h1 h2 h3
    refine card_le_card fun t ht => ?_
    obtain ⟨h4, h5⟩ := mem_filter.1 ht
    have h4 := mem_window.1 h4
    exact mem_sdiff.2 ⟨mem_window.2 ⟨h4.1.trans_le h2, h4.2⟩, fun h6 => h5 ⟨h1 t h6, h3.1 t h6⟩⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, η ≤ ε * h / 4 ∧ u / 2 + η ≤ 1 / 2 := by
      refine ⟨min (ε * h / 4) ((1 - u) / 2), lt_min (by positivity) (by linarith), min_le_left _ _, ?_⟩
      linarith [min_le_right (ε * h / 4) ((1 - u) / 2)]
    have l1 := (hcl (u / 2 + η) (by positivity) hη2).sub ((M.rescale
      (f := fun w => (#(X w) : ℝ))).2 (M.limX ha))
    have e1 : 2 * (u / 2 + η) / h - α = 2 * η / h := by simp only [u]; field_simp; ring
    rw [e1] at l1
    have e2 : 2 * η / h < ε := by rw [div_lt_iff₀ hhR]; nlinarith
    filter_upwards [l1.eventually_lt_const e2, M.le, t3 η hη, O.classX, M.subX, S.pos]
      with w h1 h2 h3 h4 h5 h6
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_lt ?_ h1
    rw [← sub_div]
    gcongr
    have h7 : X w ⊆ (range (Q w)).filter fun t => t % h = x ∧ ‖t • θ w - c‖ ≤ u / 2 + η :=
      fun t ht => mem_filter.2 ⟨window_subset_range _ _ _ (h5 ht), h4 t ht, h3.1 t ht⟩
    rw [← Nat.cast_sub (card_le_card h7), ← card_sdiff_of_subset h7]
    have h8 : (range (H w)).filter (fun t => (t % h = x ∧ ‖t • θ w - c‖ ≤ u / 2) ∧
        n w + t ∉ A w.1) ⊆ ((range (Q w)).filter fun t => t % h = x ∧
          ‖t • θ w - c‖ ≤ u / 2 + η) \ X w := by
      intro t ht
      obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := mem_filter.1 ht
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_range.2 ((mem_range.1 a1).trans_le h2), a2, by linarith⟩,
        fun h => a4 (mem_window.1 (h5 h)).2⟩
    exact_mod_cast card_le_card h8
  · have l1 : Tendsto (fun w => (#(window (A w.1 + B w.1) (n w) (Q w) \ cyc (Q w) (X w) (Y w)) : ℝ)
        / H w) bilim (𝓝 0) := by
      have a1 := M.window_lim hc
      have a2 : Tendsto (fun w => (#(cyc (Q w) (X w) (Y w)) : ℝ) / H w) bilim (𝓝 (α + β)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [M.lower ha R.hα hb R.hσ.le hm' (half_pos hε), M.sum_le (half_pos hε),
          hup (ε / 4) (by positivity), M.le, S.pos] with w h1 h2 h3 h4 h5
        have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h5
        have h6 : (H w : ℝ) ≤ Q w := by exact_mod_cast h4
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor
        · rw [sub_lt_iff_lt_add, div_lt_iff₀ hH]; nlinarith
        · rw [sub_lt_comm, lt_div_iff₀ hH]
          rcases le_or_gt (α + β - ε / 2) 0 with h7 | h7
          · have : (0 : ℝ) ≤ #(cyc (Q w) (X w) (Y w)) := Nat.cast_nonneg _
            nlinarith
          · have := mul_le_mul_of_nonneg_left h6 h7.le
            nlinarith
      have a3 := (a1.sub a2).add M.spill
      rw [sub_self, zero_add] at a3
      refine a3.congr fun w => ?_
      rw [← sub_div, ← add_div]
      congr 1
      have b1 := card_sdiff_add_card_inter (window (A w.1 + B w.1) (n w) (Q w))
        (cyc (Q w) (X w) (Y w))
      have b2 := card_sdiff_add_card_inter (cyc (Q w) (X w) (Y w))
        (window (A w.1 + B w.1) (n w) (Q w))
      rw [inter_comm] at b2
      have b1' : (#(window (A w.1 + B w.1) (n w) (Q w) \ cyc (Q w) (X w) (Y w)) : ℝ)
        + #(window (A w.1 + B w.1) (n w) (Q w) ∩ cyc (Q w) (X w) (Y w))
        = #(window (A w.1 + B w.1) (n w) (Q w)) := by exact_mod_cast b1
      have b2' : (#(cyc (Q w) (X w) (Y w) \ window (A w.1 + B w.1) (n w) (Q w)) : ℝ)
        + #(window (A w.1 + B w.1) (n w) (Q w) ∩ cyc (Q w) (X w) (Y w))
        = #(cyc (Q w) (X w) (Y w)) := by exact_mod_cast b2
      linarith
    refine small ?_ l1
    filter_upwards [M.le, t3 (η / 2) (half_pos hη), O.classX, t1, O.dvd] with w h1 h2 h3 h4 h5
    refine card_le_card fun t ht => ?_
    obtain ⟨h6, h7, h8⟩ := mem_filter.1 ht
    have h6 := mem_window.1 h6
    refine mem_sdiff.2 ⟨mem_window.2 ⟨h6.1.trans_le h1, h6.2⟩, fun h9 => h8 ?_⟩
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_cyc.1 h9
    rw [Nat.mod_mod_of_dvd _ h5] at h7
    have h10 : y' % h = y := by
      have a1 : x' + y' ≡ x + y [MOD h] := h7
      have a2 : x' ≡ x [MOD h] := by rw [Nat.ModEq, h3 x' hx', Nat.mod_eq_of_lt O.hx]
      have a3 := Nat.ModEq.add_left_cancel a2 a1
      rw [Nat.ModEq, Nat.mod_eq_of_lt O.hy] at a3
      exact a3
    have h11 : ((x' + y') % Q w) • θ w = x' • θ w + y' • θ w := by
      have := Nat.mod_add_div (x' + y') (Q w)
      rw [← add_nsmul]
      conv_rhs => rw [← this]
      rw [add_nsmul, mul_comm, mul_nsmul', h4, nsmul_zero, add_zero]
    rw [h11, add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    have := h2.1 x' hx'
    have := h2.2 y' hy' h10
    linarith
  · have hwH : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), (wit w.1 : ℝ) ≤ η * H w ∧ wit w.1 < H w := by
      refine eventually_bilim.2 (Eventually.of_forall fun i => ?_)
      have h1 : Tendsto (fun s => η * (H (i, s) : ℝ)) nu atTop :=
        (tendsto_natCast_atTop_atTop.comp (S.row i)).const_mul_atTop hη
      exact (h1.eventually_ge_atTop (wit i : ℝ)).and ((S.row i).eventually_gt_atTop (wit i))
    filter_upwards [hwH, M.keep, tendsto_fst_bilim.eventually_ge_atTop q, M.le, t3 η hη]
      with w h1 h2 h3 h4 h5
    obtain ⟨b, hb, b1, b2, b3⟩ := S.witness w.1 q hq h3 r hr
    refine ⟨b, b3, le_trans (by exact_mod_cast b2) h1.1, h5.2 b ?_ ?_⟩
    · exact h2 b (mem_pre.2 ⟨⟨b1, b2.trans h1.2.le⟩, hb⟩) b2 (by omega)
    · rw [← Nat.mod_mod_of_dvd b hhq, b3, hry]

end AckelsbergRichterStability
