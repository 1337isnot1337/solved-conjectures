import Conjectures.AckelsbergRichterStability.Phase
import Conjectures.AckelsbergRichterStability.Clusters

/-!
# The gap determines both prefixes

In the case of positive intervals the arc missed by the sumset in the window constrains all small
elements of both sets.  `Arcs.prefixes` is the outcome: up to a length `L` that still tends to
infinity in each row, the first set lies in one class and one arc of length `h α + o(1)`, and the
exceptional part of the second set lies in an arc of length `h β - h + 1 + o(1)`.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

variable {α β : ℝ} {A B : ℕ → Set ℕ} {N H n L : ℕ × ℕ → ℕ} {wit : ℕ → ℕ}
  {bad : ℕ × ℕ → Finset ℕ} {h x y : ℕ} {θ : ℕ × ℕ → 𝕋} {c e : 𝕋}

/-- The properties of the length of the prefixes. -/
structure Prefix (α : ℝ) (A : ℕ → Set ℕ) (N H L : ℕ × ℕ → ℕ) (h : ℕ) (θ : ℕ × ℕ → 𝕋) : Prop where
  row : ∀ i, Tendsto (fun s => L (i, s)) nu atTop
  small : Tendsto (fun w => (L w : ℝ) / H w) bilim (𝓝 0)
  fast : ∀ k > 0, Tendsto (fun w => (L w : ℝ) * ‖(k * h) • θ w‖) bilim atTop
  disc : Tendsto (fun w => disc (A w.1) α (N w) / L w) bilim (𝓝 0)

theorem Arcs.exists_prefix (D : Arcs α β A B H n h x y θ c e) (B0 : Base α β A B N H n h x y)
    (S : Scale α β A B N H wit bad) (R : Rows α β A B N) :
    ∃ L, Prefix α A N H L h θ := by
  obtain ⟨k, hk1, hk2, hk3⟩ := diag (W := (bilim : Filter (ℕ × ℕ))) (idx := Prod.fst)
    (P := fun k w => 2 * (k + 1) ≤ H w ∧ disc (A w.1) α (N w) * ((k : ℝ) + 1) ^ 2 ≤ H w ∧
      ∀ j < k + 1, 0 < j → ((k : ℝ) + 1) ^ 2 ≤ H w * ‖(j * h) • θ w‖) tendsto_fst_bilim
    (fun k => by
      have h1 := S.discA.eventually_lt_const (show (0 : ℝ) < 1 / ((k : ℝ) + 1) ^ 2 by positivity)
      have h2 := eventually_forall_lt (W := (bilim : Filter (ℕ × ℕ)))
        (p := fun w j => 0 < j → ((k : ℝ) + 1) ^ 2 ≤ H w * ‖(j * h) • θ w‖) (k + 1)
        (fun j _ => by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · exact Eventually.of_forall fun w h => by omega
          · exact ((D.fast B0 S R h0).eventually_ge_atTop _).mono fun w hw _ => hw)
      filter_upwards [h1, h2, S.top.eventually_ge_atTop (2 * (k + 1)), S.pos] with w a1 a2 a3 a4
      refine ⟨a3, ?_, a2⟩
      rw [div_lt_div_iff₀ (Nat.cast_pos.2 a4) (by positivity)] at a1
      linarith)
  set L : ℕ × ℕ → ℕ := fun w => H w / (k w + 1)
  have hkR : Tendsto (fun w => (k w : ℝ) + 1) bilim atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hk1)
  have hL1 : ∀ w, (L w : ℝ) ≤ H w / (k w + 1) := fun w => by
    have := Nat.cast_div_le (α := ℝ) (m := H w) (n := k w + 1)
    push_cast at this; exact this
  have hL2 : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), (H w : ℝ) ≤ 2 * (k w + 1) * L w := by
    filter_upwards [hk3] with w hw
    have h1 := Nat.div_add_mod (H w) (k w + 1)
    have h2 := Nat.mod_lt (H w) (show 0 < k w + 1 by omega)
    have h3 : 1 ≤ H w / (k w + 1) := (Nat.one_le_div_iff (by omega)).2 (by omega)
    have h4 : H w ≤ 2 * (k w + 1) * L w := by
      change H w ≤ 2 * (k w + 1) * (H w / (k w + 1))
      nlinarith
    exact_mod_cast h4
  refine ⟨L, fun i => ?_, ?_, fun j hj => ?_, ?_⟩
  · refine tendsto_atTop_mono (fun s => ?_) ((Nat.tendsto_div_const_atTop
      (show i + 1 ≠ 0 by omega)).comp (S.row i))
    exact Nat.div_le_div_left (Nat.add_le_add_right (hk2 (i, s)) 1) (Nat.succ_pos _)
  · refine squeeze_zero' (Eventually.of_forall fun w => by positivity) ?_ (hkR.const_div_atTop 1)
    filter_upwards [S.pos] with w h1
    rw [div_le_iff₀ (Nat.cast_pos.2 h1)]
    refine (hL1 w).trans_eq (by ring)
  · refine tendsto_atTop_mono' _ ?_ (hkR.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hk3, hL2, hk1.eventually_ge_atTop j] with w h1 h2 h3
    have h4 := h1.2.2 j (by omega) hj
    have h5 : (0 : ℝ) < k w + 1 := by positivity
    have h6 : ((k w : ℝ) + 1) ^ 2 ≤ 2 * (k w + 1) * L w * ‖(j * h) • θ w‖ :=
      h4.trans (by gcongr)
    have h7 : ((k w : ℝ) + 1) * (k w + 1) ≤ (k w + 1) * (2 * (L w * ‖(j * h) • θ w‖)) := by
      calc _ = ((k w : ℝ) + 1) ^ 2 := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have := le_of_mul_le_mul_left h7 h5
    linarith
  · refine squeeze_zero' (Eventually.of_forall fun w => div_nonneg (disc_nonneg _ _ _)
      (Nat.cast_nonneg _)) ?_ (hkR.const_div_atTop 2)
    filter_upwards [hk3, hL2, S.pos] with w h1 h2 h3
    have h5 : (0 : ℝ) < k w + 1 := by positivity
    have hH : (0 : ℝ) < H w := Nat.cast_pos.2 h3
    have hL : (0 : ℝ) < L w := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * ((k w : ℝ) + 1) by positivity)
        (not_lt.1 hcon)
      linarith
    rw [div_le_div_iff₀ hL h5]
    have h6 := h1.2.1.trans h2
    have h7 : (k w + 1) * (disc (A w.1) α (N w) * (k w + 1)) ≤ (k w + 1) * (2 * L w) := by
      calc _ = disc (A w.1) α (N w) * ((k w : ℝ) + 1) ^ 2 := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    exact le_of_mul_le_mul_left h7 h5

theorem Prefix.top (P : Prefix α A N H L h θ) : Tendsto L bilim atTop := tendsto_bilim_of_rows P.row

theorem Prefix.equi (P : Prefix α A N H L h θ) {r : ℕ} (hr : r < h) :
    EquiAlong (bilim : Filter (ℕ × ℕ)) (fun w => cls 1 (L w + 1) h r) θ := by
  refine equi_interval hr (Eventually.of_forall fun w => by omega) fun k hk => ?_
  refine (P.fast k hk).congr fun w => ?_
  push_cast; ring

theorem Arcs.equi (D : Arcs α β A B H n h x y θ c e) (B0 : Base α β A B N H n h x y)
    (S : Scale α β A B N H wit bad) (R : Rows α β A B N) {r : ℕ} (hr : r < h) :
    EquiAlong (bilim : Filter (ℕ × ℕ)) (fun w => cls 0 (H w) h r) θ := by
  refine equi_interval hr (Eventually.of_forall fun w => by omega) fun k hk => ?_
  refine (D.fast B0 S R hk).congr fun w => ?_
  push_cast; ring

open Classical in
/-- The elements of the prefix of `A i` in a class. -/
noncomputable def part (A : ℕ → Set ℕ) (L : ℕ × ℕ → ℕ) (h r : ℕ) (w : ℕ × ℕ) : Finset ℕ :=
  (pre (A w.1) (L w)).filter fun a => a % h = r

theorem mem_part {r a : ℕ} {w : ℕ × ℕ} :
    a ∈ part A L h r w ↔ ((1 ≤ a ∧ a ≤ L w) ∧ a ∈ A w.1) ∧ a % h = r := by
  simp [part, mem_pre]

/-- The limits of the phases of the first prefix have total length at least `h α`. -/
theorem Prefix.sum_len (P : Prefix α A N H L h θ) (hh : 0 < h)
    (hLN : ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), L w ≤ 2 * N w) :
    h * α ≤ ∑ r ∈ range h, len (clus bilim (part A L h r) θ) := by
  classical
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  set l : ℝ := ∑ r ∈ range h, len (clus bilim (part A L h r) θ)
  have key : ∀ ε > 0, α - ε ≤ (1 / h + ε) * (l + h * (2 * ε)) := by
    intro ε hε
    have h1 : ∀ r < h, ∀ᶠ w in (bilim : Filter (ℕ × ℕ)), (#(part A L h r w) : ℝ)
        ≤ (len (clus bilim (part A L h r) θ) + 2 * ε) * ((1 / h + ε) * L w) := by
      intro r hr
      obtain ⟨η, hη, hη'⟩ := exists_cthickening (isClosed_clus bilim (part A L h r) θ) hε
      filter_upwards [clus_cover bilim (part A L h r) θ Metric.isOpen_thickening
        (Metric.self_subset_thickening hη _), (P.equi hr).le_closed
          (Metric.isClosed_cthickening (δ := η) (E := clus bilim (part A L h r) θ)) hε,
        (P.top.eventually_ge_atTop ⌈1 / ε⌉₊)] with w a1 a2 a3
      have a4 : part A L h r w ⊆ (cls 1 (L w + 1) h r).filter fun t =>
          t • θ w ∈ Metric.cthickening η (clus bilim (part A L h r) θ) := by
        intro t ht
        have b1 := mem_part.1 ht
        exact mem_filter.2 ⟨mem_cls.2 ⟨⟨b1.1.1.1, by omega⟩, b1.2⟩,
          Metric.thickening_subset_cthickening _ _ (a1 t ht)⟩
      have a5 : (#(part A L h r w) : ℝ) ≤ #((cls 1 (L w + 1) h r).filter fun t =>
          t • θ w ∈ Metric.cthickening η (clus bilim (part A L h r) θ)) := by
        exact_mod_cast card_le_card a4
      have a6 := (card_cls (a := 1) (b := L w + 1) hr (by omega)).2
      push_cast at a6
      have a7 : (1 : ℝ) ≤ ε * L w := by
        have : 1 / ε ≤ L w := (Nat.le_ceil _).trans (by exact_mod_cast a3)
        rw [div_le_iff₀ hε] at this
        linarith
      have a8 : (#(cls 1 (L w + 1) h r) : ℝ) ≤ (1 / h + ε) * L w := by
        calc _ ≤ _ := a6
          _ = 1 / h * L w + 1 := by ring
          _ ≤ _ := by linarith
      refine (a5.trans a2).trans ?_
      have := len_nonneg (clus bilim (part A L h r) θ)
      exact mul_le_mul (by linarith) a8 (Nat.cast_nonneg _) (by linarith)
    obtain ⟨w, a1, a2, a3, a4⟩ := ((eventually_forall_lt h h1).and ((P.disc.eventually_lt_const
      hε).and (hLN.and (P.top.eventually_gt_atTop 0)))).exists
    have hL : (0 : ℝ) < L w := Nat.cast_pos.2 a4
    rw [div_lt_iff₀ hL] at a2
    have b1 := (abs_le.1 (le_disc (S := A w.1) (d := α) a3)).1
    have b2 : #(pre (A w.1) (L w)) = ∑ r ∈ range h, #(part A L h r w) :=
      card_eq_sum_card_fiberwise fun a _ => mem_coe.2 (mem_range.2 (Nat.mod_lt a hh))
    have b3 : (cnt (A w.1) (L w) : ℝ) = ∑ r ∈ range h, (#(part A L h r w) : ℝ) := by
      rw [← card_pre, b2]; push_cast; rfl
    have b4 : ∑ r ∈ range h, (#(part A L h r w) : ℝ) ≤ (l + h * (2 * ε)) * ((1 / h + ε) * L w) := by
      refine (sum_le_sum fun r hr => a1 r (mem_range.1 hr)).trans_eq ?_
      rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have b5 : (α - ε) * L w ≤ (1 / h + ε) * (l + h * (2 * ε)) * L w := by
      have : (1 / h + ε) * (l + h * (2 * ε)) * L w = (l + h * (2 * ε)) * ((1 / h + ε) * L w) := by
        ring
      rw [this]; linarith
    exact le_of_mul_le_mul_right b5 hL
  have hc : ContinuousAt (fun ε : ℝ => (1 / h + ε) * (l + h * (2 * ε)) + ε) 0 := by fun_prop
  have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h3 := ge_of_tendsto h2 (b := α) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    linarith [key ε hε])
  have h4 : (1 / (h : ℝ) + 0) * (l + h * (2 * 0)) + 0 = l / h := by ring
  rw [h4, le_div_iff₀ hhR] at h3
  linarith

end AckelsbergRichterStability
