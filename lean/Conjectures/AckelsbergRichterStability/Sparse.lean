import Conjectures.AckelsbergRichterStability.Arcs

/-!
# The sparse exceptional class: the local structure of the first set

If the exceptional part of the second set is sparse, then the sections of the first set in a typical
window are equally distributed in the subclasses of their class.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

theorem tendsto_zero_of_le {ι : Type*} {F : Filter ι} {f : ι → ℝ} (h0 : ∀ w, 0 ≤ f w)
    (h : ∀ ε > 0, ∀ᶠ w in F, f w ≤ ε) : Tendsto f F (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with w hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 w)]
  linarith

variable {α β : ℝ} {A B : ℕ → Set ℕ} {N H n : ℕ × ℕ → ℕ} {wit : ℕ → ℕ}
  {bad : ℕ × ℕ → Finset ℕ} {h x y : ℕ}

theorem Scale.const (S : Scale α β A B N H wit bad) (b : ℕ → ℕ) :
    Tendsto (fun w : ℕ × ℕ => (b w.1 : ℝ) / H w) bilim (𝓝 0) :=
  tendsto_bilim_of_rows fun i =>
    (tendsto_natCast_atTop_atTop.comp (S.row i)).const_div_atTop (b i : ℝ)

theorem card_Ico_add (H b : ℕ) : #(Ico H (H + b)) = b := by
  rw [Nat.card_Ico, Nat.add_sub_cancel_left]

theorem Base.limA (B0 : Base α β A B N H n h x y) (S : Scale α β A B N H wit bad)
    (R : Rows α β A B N) :
    Tendsto (fun w => (#(window (A w.1) (n w) (H w)) : ℝ) / H w) bilim (𝓝 α) := by
  refine lim_of_sub S.pos (window_lim S.discA ?_)
  filter_upwards [B0.start, S.lt R one_pos] with w h1 h2
  have : H w < N w := by rw [one_mul] at h2; exact_mod_cast h2
  omega

open Classical in
/-- The sumset fills all the other classes of the window. -/
theorem Base.missC (B0 : Base α β A B N H n h x y) (S : Scale α β A B N H wit bad)
    (R : Rows α β A B N) :
    Tendsto (fun w => (#((range (H w)).filter fun t => t % h ≠ (x + y) % h ∧
      n w + t ∉ A w.1 + B w.1) : ℝ) / H w) bilim (𝓝 0) := by
  refine tendsto_zero_of_le (fun w => by positivity) fun ε hε => ?_
  set κ := min (ε / 4) (1 / 2)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ1 : κ ≤ ε / 4 := min_le_left _ _
  have hκ2 : κ ≤ 1 / 2 := min_le_right _ _
  have hL : Tendsto (fun w => ((#(window (A w.1) (n w) ⌊κ * H w⌋₊) : ℝ) - α * ⌊κ * H w⌋₊) / H w)
      bilim (𝓝 0) := by
    refine window_lim S.discA ?_
    filter_upwards [B0.start, S.lt R one_pos] with w h1 h2
    have h3 : (⌊κ * H w⌋₊ : ℝ) ≤ H w := (Nat.floor_le (by positivity)).trans (by
      have : (0 : ℝ) ≤ H w := Nat.cast_nonneg _
      nlinarith)
    have h3 : ⌊κ * H w⌋₊ ≤ H w := by exact_mod_cast h3
    have : H w < N w := by rw [one_mul] at h2; exact_mod_cast h2
    omega
  have hHR : Tendsto (fun w => (H w : ℝ)) bilim atTop := tendsto_natCast_atTop_atTop.comp S.top
  have h0 := ((hL.neg).add B0.classA).add (hHR.const_div_atTop α)
  rw [neg_zero, add_zero, add_zero] at h0
  filter_upwards [h0.eventually_lt_const (mul_pos R.hα hκ), S.pos,
    (hHR.const_div_atTop 1).eventually_lt_const (show 0 < ε / 4 by positivity),
    B0.missB.eventually_lt_const (show 0 < ε / 4 by positivity)] with w a1 a2 a3 a4
  have hH : (0 : ℝ) < H w := Nat.cast_pos.2 a2
  rw [← neg_div, ← add_div, ← add_div, div_lt_iff₀ hH] at a1
  rw [div_lt_iff₀ hH] at a3 a4
  have hfl : κ * H w < ⌊κ * H w⌋₊ + 1 := Nat.lt_floor_add_one _
  have hfl2 : (⌊κ * H w⌋₊ : ℝ) ≤ κ * H w := Nat.floor_le (by positivity)
  obtain ⟨t₀, b1, b2⟩ : ∃ t₀ ∈ window (A w.1) (n w) ⌊κ * H w⌋₊, t₀ % h = x := by
    by_contra! hcon
    have h1 : window (A w.1) (n w) ⌊κ * H w⌋₊
        ⊆ (window (A w.1) (n w) (H w)).filter fun t => t % h ≠ x := by
      intro t ht
      have h2 := mem_window.1 ht
      refine mem_filter.2 ⟨mem_window.2 ⟨h2.1.trans_le ?_, h2.2⟩, hcon t ht⟩
      have : (⌊κ * H w⌋₊ : ℝ) ≤ H w := by nlinarith
      exact_mod_cast this
    have h2 : (#(window (A w.1) (n w) ⌊κ * H w⌋₊) : ℝ)
        ≤ #((window (A w.1) (n w) (H w)).filter fun t => t % h ≠ x) := by
      exact_mod_cast card_le_card h1
    have h3 := mul_lt_mul_of_pos_left hfl R.hα
    linarith
  have b1 := mem_window.1 b1
  have hsub : #((range (H w)).filter fun t => t % h ≠ (x + y) % h ∧ n w + t ∉ A w.1 + B w.1)
      ≤ #(range (t₀ + 1)) + #((range (H w)).filter fun t => t % h ≠ y ∧ t ∉ B w.1) := by
    have h1 : (range (H w)).filter (fun t => t % h ≠ (x + y) % h ∧ n w + t ∉ A w.1 + B w.1)
        ⊆ range (t₀ + 1) ∪
          ((range (H w)).filter fun t => t % h ≠ y ∧ t ∉ B w.1).image fun t => t + t₀ := by
      intro t ht
      obtain ⟨c1, c2, c3⟩ := mem_filter.1 ht
      have c1 := mem_range.1 c1
      rcases lt_or_ge t (t₀ + 1) with c4 | c4
      · exact mem_union_left _ (mem_range.2 c4)
      · have c5 : t - t₀ + t₀ = t := by omega
        refine mem_union_right _ (mem_image.2 ⟨t - t₀, mem_filter.2 ⟨mem_range.2 (by omega),
          fun c6 => c2 ?_, fun c6 => c3 ?_⟩, c5⟩)
        · rw [← c5, Nat.add_mod, c6, b2, add_comm x y, Nat.add_mod, Nat.mod_eq_of_lt B0.hy,
            Nat.mod_eq_of_lt B0.hx]
        · exact Set.mem_add.2 ⟨n w + t₀, b1.2, t - t₀, c6, by omega⟩
    exact (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  rw [card_range] at hsub
  have h3 : (#((range (H w)).filter fun t => t % h ≠ (x + y) % h ∧ n w + t ∉ A w.1 + B w.1) : ℝ)
      ≤ (t₀ + 1 : ℕ) + #((range (H w)).filter fun t => t % h ≠ y ∧ t ∉ B w.1) := by
    exact_mod_cast hsub
  have h4 : (t₀ : ℝ) ≤ ⌊κ * H w⌋₊ := by exact_mod_cast b1.1.le
  rw [div_le_iff₀ hH]
  push_cast at h3
  have h5 : κ * H w ≤ ε / 4 * H w := by gcongr
  linarith

open Classical in
/-- The section of the first set in the window. -/
noncomputable def sec (A : ℕ → Set ℕ) (H n : ℕ × ℕ → ℕ) (h x : ℕ) (w : ℕ × ℕ) : Finset ℕ :=
  (Ico 1 (H w)).filter fun t => n w + t ∈ A w.1 ∧ t % h = x

theorem mem_sec {t : ℕ} {w : ℕ × ℕ} :
    t ∈ sec A H n h x w ↔ (1 ≤ t ∧ t < H w) ∧ n w + t ∈ A w.1 ∧ t % h = x := by
  simp [sec]

theorem Base.lim_sec (B0 : Base α β A B N H n h x y) (S : Scale α β A B N H wit bad)
    (R : Rows α β A B N) :
    Tendsto (fun w => (#(sec A H n h x w) : ℝ) / H w) bilim (𝓝 α) := by
  classical
  have hHR : Tendsto (fun w => (H w : ℝ)) bilim atTop := tendsto_natCast_atTop_atTop.comp S.top
  have h1 := ((B0.limA S R).sub B0.classA).sub (hHR.const_div_atTop 1)
  rw [sub_zero, sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 (B0.limA S R) (fun w => ?_) fun w => ?_
  · change _ / _ - _ / _ - _ / _ ≤ _
    rw [← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h2 : window (A w.1) (n w) (H w) ⊆ (sec A H n h x w ∪
        (window (A w.1) (n w) (H w)).filter fun t => t % h ≠ x) ∪ {0} := by
      intro t ht
      have h3 := mem_window.1 ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · exact mem_union_right _ (mem_singleton.2 h0)
      · refine mem_union_left _ ?_
        by_cases h4 : t % h = x
        · exact mem_union_left _ (mem_sec.2 ⟨⟨h0, h3.1⟩, h3.2, h4⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨ht, h4⟩)
    have h5 := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_singleton] at h5
    have h6 : (#(window (A w.1) (n w) (H w)) : ℝ) ≤ #(sec A H n h x w)
      + #((window (A w.1) (n w) (H w)).filter fun t => t % h ≠ x) + 1 := by exact_mod_cast h5
    linarith
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.2 (card_le_card fun t ht => ?_)
    have h3 := mem_sec.1 ht
    exact mem_window.2 ⟨h3.1.2, h3.2.1⟩

theorem lim_cls {ι : Type*} {F : Filter ι} {Q : ι → ℕ} (hQ : Tendsto Q F atTop) {z : ℕ}
    (hz : z < h) : Tendsto (fun w => (#(cls 0 (Q w) h z) : ℝ) / Q w) F (𝓝 (1 / h)) := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
  have g := (tendsto_natCast_atTop_atTop.comp hQ).const_div_atTop (1 : ℝ)
  have g1 := g.const_sub (1 / (h : ℝ))
  have g2 := g.const_add (1 / (h : ℝ))
  rw [sub_zero] at g1
  rw [add_zero] at g2
  have g3 : ∀ w, (Q w : ℝ) / h - 1 ≤ #(cls 0 (Q w) h z) ∧
      (#(cls 0 (Q w) h z) : ℝ) ≤ Q w / h + 1 := fun w => by
    have := card_cls (a := 0) (b := Q w) hz (Nat.zero_le _)
    rwa [Nat.cast_zero, sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g1 g2 ?_ ?_
  · filter_upwards [hQ.eventually_gt_atTop 0] with w hw
    have hH : (0 : ℝ) < Q w := Nat.cast_pos.2 hw
    have g4 : (1 : ℝ) / h - 1 / Q w = (Q w / h - 1) / Q w := by field_simp
    refine g4.trans_le (div_le_div_of_nonneg_right (g3 w).1 hH.le)
  · filter_upwards [hQ.eventually_gt_atTop 0] with w hw
    have hH : (0 : ℝ) < Q w := Nat.cast_pos.2 hw
    have g4 : (1 : ℝ) / h + 1 / Q w = (Q w / h + 1) / Q w := by field_simp
    exact (div_le_div_of_nonneg_right (g3 w).2 hH.le).trans_eq g4.symm

open Classical in
/-- The elements of the sumset in the remaining class of the window. -/
noncomputable def sumSec (A B : ℕ → Set ℕ) (H n : ℕ × ℕ → ℕ) (h z : ℕ) (w : ℕ × ℕ) : Finset ℕ :=
  (window (A w.1 + B w.1) (n w) (H w)).filter fun t => t % h = z

theorem mem_sumSec {z t : ℕ} {w : ℕ × ℕ} :
    t ∈ sumSec A B H n h z w ↔ (t < H w ∧ n w + t ∈ A w.1 + B w.1) ∧ t % h = z := by
  simp [sumSec, mem_window]

/-- The sumset has few elements in the remaining class of the window. -/
theorem Base.lim_sum (B0 : Base α β A B N H n h x y) (S : Scale α β A B N H wit bad)
    (R : Rows α β A B N) (hv : h * β - h + 1 = 0) :
    Tendsto (fun w => (#(sumSec A B H n h ((x + y) % h) w) : ℝ) / H w) bilim (𝓝 α) := by
  classical
  have hh : 0 < h := by have := B0.hx; omega
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have h1 := ((B0.limC.sub_const 1).add (lim_cls S.top (Nat.mod_lt (x + y) hh))).add
    (B0.missC S R)
  have h2 : α + β - 1 + 1 / (h : ℝ) + 0 = α := by
    have : β = 1 - 1 / h := by field_simp; linarith
    rw [this]; ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [S.pos] with w hw
  have hH : (H w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have h3 := card_filter_add_card_filter_not (s := range (H w)) (fun t => t % h = (x + y) % h)
  have h4 : (range (H w)).filter (fun t => t % h = (x + y) % h) = cls 0 (H w) h ((x + y) % h) := by
    ext t; simp [mem_cls]
  have h5 := card_filter_add_card_filter_not (s := (range (H w)).filter fun t =>
    ¬ t % h = (x + y) % h) (fun t => n w + t ∈ A w.1 + B w.1)
  have h6 := card_filter_add_card_filter_not (s := window (A w.1 + B w.1) (n w) (H w))
    (fun t => t % h = (x + y) % h)
  rw [filter_filter, filter_filter] at h5
  have h7 : (range (H w)).filter (fun t => ¬ t % h = (x + y) % h ∧ n w + t ∈ A w.1 + B w.1)
      = (window (A w.1 + B w.1) (n w) (H w)).filter fun t => ¬ t % h = (x + y) % h := by
    ext t; simp only [mem_filter, mem_window, mem_range]; tauto
  rw [h7] at h5
  rw [h4, card_range] at h3
  have h8 : (#(cls 0 (H w) h ((x + y) % h)) : ℝ) + #((range (H w)).filter fun t =>
      ¬ t % h = (x + y) % h) = H w := by exact_mod_cast h3
  have h9 : (#((window (A w.1 + B w.1) (n w) (H w)).filter fun t => ¬ t % h = (x + y) % h) : ℝ)
      + #((range (H w)).filter fun t => ¬ t % h = (x + y) % h ∧ n w + t ∉ A w.1 + B w.1)
      = #((range (H w)).filter fun t => ¬ t % h = (x + y) % h) := by exact_mod_cast h5
  have h10 : (#(sumSec A B H n h ((x + y) % h) w) : ℝ)
      + #((window (A w.1 + B w.1) (n w) (H w)).filter fun t => ¬ t % h = (x + y) % h)
      = #(window (A w.1 + B w.1) (n w) (H w)) := by exact_mod_cast h6
  field_simp
  simp only [ne_eq]
  linarith

/-- **The section has many elements in each subclass.** -/
theorem Base.sec_classes (B0 : Base α β A B N H n h x y) (S : Scale α β A B N H wit bad)
    (R : Rows α β A B N) (hv : h * β - h + 1 = 0) {q r : ℕ} (hq : 0 < q) (hhq : h ∣ q)
    (hr : r < q) (hrx : r % h = x) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ w in (bilim : Filter (ℕ × ℕ)),
      c * H w ≤ #((sec A H n h x w).filter fun t => t % q = r) := by
  classical
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  choose b hb hb' using fun (i r' : ℕ) => R.meets i q hq (y + r + (q - r'))
  refine ⟨α / (4 * q), by have := R.hα; positivity, ?_⟩
  have h1 := (((((B0.lim_sum S R hv).add (S.const fun i => b i r)).sub
    (B0.lim_sec S R)).const_mul (q : ℝ)).add (S.const fun i => ∑ r' ∈ range q, b i r'))
  have h2 : (q : ℝ) * (α + 0 - α) + 0 = 0 := by ring
  rw [h2] at h1
  have hα := R.hα
  filter_upwards [h1.eventually_lt_const (show 0 < α / 4 by positivity), S.pos,
    (B0.lim_sec S R).eventually_const_lt (show α / 2 < α by linarith)] with w a1 a2 a3
  have hH : (0 : ℝ) < H w := Nat.cast_pos.2 a2
  set P := sec A H n h x w
  set Z := sumSec A B H n h ((x + y) % h) w
  set P₀ := P.image fun t => t + b w.1 r
  have hcls : ∀ r' < q, ∀ t, t % q = r' → t + b w.1 r' ≡ y + r [MOD q] := by
    intro r' hr' t ht
    have g1 : t + b w.1 r' ≡ r' + (y + r + (q - r')) [MOD q] :=
      Nat.ModEq.add (by rw [Nat.ModEq, ht, Nat.mod_eq_of_lt hr']) (hb' w.1 r')
    rw [show r' + (y + r + (q - r')) = y + r + q by omega] at g1
    exact g1.trans (by rw [Nat.ModEq, Nat.add_mod_right])
  have hmap : ∀ r' < q, ∀ t ∈ P, t % q = r' → t + b w.1 r' ∈ Z ∪ Ico (H w) (H w + b w.1 r') := by
    intro r' hr' t ht htr
    have g1 := mem_sec.1 ht
    rcases lt_or_ge (t + b w.1 r') (H w) with g2 | g2
    · refine mem_union_left _ (mem_sumSec.2 ⟨⟨g2, ?_⟩, ?_⟩)
      · exact Set.mem_add.2 ⟨n w + t, g1.2.1, _, hb w.1 r', by ring⟩
      · have g3 := (hcls r' hr' t htr).of_dvd hhq
        rw [g3, Nat.add_mod, hrx, Nat.mod_eq_of_lt B0.hy, add_comm]
    · exact mem_union_right _ (mem_Ico.2 (by omega))
  have hP₀ : P₀ ⊆ Z ∪ Ico (H w) (H w + b w.1 r) := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hc
    have g1 := mem_sec.1 ht
    change t + b w.1 r ∈ _
    rcases lt_or_ge (t + b w.1 r) (H w) with g2 | g2
    · refine mem_union_left _ (mem_sumSec.2 ⟨⟨g2, ?_⟩, ?_⟩)
      · exact Set.mem_add.2 ⟨n w + t, g1.2.1, _, hb w.1 r, by ring⟩
      · have g3 := (hb' w.1 r).of_dvd hhq
        have g4 : y + r + (q - r) = y + q := by omega
        rw [Nat.ModEq, g4, Nat.add_mod y q, Nat.mod_eq_zero_of_dvd hhq, add_zero, Nat.mod_mod] at g3
        rw [Nat.add_mod, g1.2.2, g3, Nat.add_mod x y, Nat.mod_eq_of_lt B0.hx]
    · exact mem_union_right _ (mem_Ico.2 (by omega))
  have hcP : #P₀ = #P := card_image_of_injective _ (add_left_injective _)
  have h3 : #(Z \ P₀) + #P ≤ #Z + b w.1 r := by
    have g1 := card_sdiff_add_card_eq_card hP₀
    have g2 := card_le_card (sdiff_subset_sdiff (subset_union_left (s₁ := Z)
      (s₂ := Ico (H w) (H w + b w.1 r))) (le_refl P₀))
    have g3 := card_union_le Z (Ico (H w) (H w + b w.1 r))
    rw [card_Ico_add] at g3
    omega
  have h4 : ∀ r' ∈ range q, #(P.filter fun t => t % q = r')
      ≤ #(Z \ P₀) + #(P.filter fun t => t % q = r) + b w.1 r' := by
    intro r' hr'
    have hr' := mem_range.1 hr'
    have g1 : #(P.filter fun t => t % q = r') ≤ #(((Z \ P₀) ∪
        (P.filter fun t => t % q = r).image fun t => t + b w.1 r) ∪
          Ico (H w) (H w + b w.1 r')) := by
      refine card_le_card_of_injOn (fun t => t + b w.1 r') ?_
        (fun _ _ _ _ h => Nat.add_right_cancel h)
      intro t ht
      obtain ⟨g2, g3⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 ?_
      change t + b w.1 r' ∈ _
      rcases mem_union.1 (hmap r' hr' t g2 g3) with g4 | g4
      · refine mem_union_left _ ?_
        by_cases g5 : t + b w.1 r' ∈ P₀
        · obtain ⟨p, g6, g7⟩ := mem_image.1 g5
          refine mem_union_right _ (mem_image.2 ⟨p, mem_filter.2 ⟨g6, ?_⟩, g7⟩)
          have g7 : p + b w.1 r = t + b w.1 r' := g7
          have g8 := hcls r' hr' t g3
          rw [← g7] at g8
          have g9 := (hcls r hr r (Nat.mod_eq_of_lt hr)).symm
          have g10 := Nat.ModEq.add_right_cancel' _ (g8.trans g9)
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hr] at g10
        · exact mem_union_left _ (mem_sdiff.2 ⟨g4, g5⟩)
      · exact mem_union_right _ g4
    refine g1.trans ((card_union_le _ _).trans ?_)
    rw [card_Ico_add]
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) _
  have h5 : #P = ∑ r' ∈ range q, #(P.filter fun t => t % q = r') :=
    card_eq_sum_card_fiberwise fun a _ => mem_coe.2 (mem_range.2 (Nat.mod_lt a hq))
  have h6 := h5.trans_le (sum_le_sum h4)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h6
  have h7 : (#P : ℝ) ≤ q * (#(Z \ P₀) + #(P.filter fun t => t % q = r))
      + (∑ r' ∈ range q, b w.1 r' : ℕ) := by exact_mod_cast h6
  have h8 : (#(Z \ P₀) : ℝ) + #P ≤ #Z + b w.1 r := by exact_mod_cast h3
  have h9 : (q : ℝ) * #(Z \ P₀) ≤ q * (#Z + b w.1 r - #P) := by gcongr; linarith
  rw [← add_div, ← sub_div, ← mul_div_assoc, ← add_div, div_lt_iff₀ hH] at a1
  rw [lt_div_iff₀ hH] at a3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end AckelsbergRichterStability
