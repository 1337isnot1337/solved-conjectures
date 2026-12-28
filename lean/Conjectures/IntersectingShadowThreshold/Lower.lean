import Conjectures.IntersectingShadowThreshold.Payment

/-!
# Intersecting shadow thresholds: the constructions

Section 3 of the written proof: a pair from (3) is extended over two different pools of outside
points. This gives the lower bound in Theorem 1.
-/

namespace IntersectingShadowThreshold

open Finset Filter Topology
open scoped FinsetFamily

/-- Extend each member of `𝒜` by all `q`-subsets of `[m, m + N)`. -/
def extend (m N q : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (𝒜 ×ˢ powersetCard q (Ico m (m + N))).image fun p => p.1 ∪ p.2

lemma mem_extend {m N q : ℕ} {𝒜 : Finset (Finset ℕ)} {Y : Finset ℕ} :
    Y ∈ extend m N q 𝒜 ↔ ∃ X ∈ 𝒜, ∃ U ⊆ Ico m (m + N), #U = q ∧ X ∪ U = Y := by
  simp only [extend, mem_image, mem_product, mem_powersetCard, Prod.exists]
  constructor
  · rintro ⟨X, U, ⟨h1, h2, h3⟩, h4⟩; exact ⟨X, h1, U, h2, h3, h4⟩
  · rintro ⟨X, h1, U, h2, h3, h4⟩; exact ⟨X, U, ⟨h1, h2, h3⟩, h4⟩

lemma union_inter_range {m N : ℕ} {X U : Finset ℕ} (hX : X ⊆ range m) (hU : U ⊆ Ico m (m + N)) :
    (X ∪ U) ∩ range m = X ∧ (X ∪ U) \ range m = U := by
  have h : ∀ a, (a ∈ X → a < m) ∧ (a ∈ U → m ≤ a) := fun a =>
    ⟨fun h => mem_range.1 (hX h), fun h => (mem_Ico.1 (hU h)).1⟩
  constructor
  · ext a
    have := h a
    rw [mem_inter, mem_union, mem_range]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · have := this.2 h1; omega
    · exact fun h1 => ⟨Or.inl h1, this.1 h1⟩
  · ext a
    have := h a
    rw [Finset.mem_sdiff, mem_union, mem_range]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (this.1 h1) h2
      · exact h1
    · exact fun h1 => ⟨Or.inr h1, not_lt.2 (this.2 h1)⟩

lemma card_extend {m N q : ℕ} {𝒜 : Finset (Finset ℕ)} (h : ∀ X ∈ 𝒜, X ⊆ range m) :
    #(extend m N q 𝒜) = #𝒜 * N.choose q := by
  rw [extend, card_image_of_injOn, card_product, card_powersetCard, Nat.card_Ico,
    Nat.add_sub_cancel_left]
  rintro ⟨X, U⟩ h1 ⟨X', U'⟩ h2 he
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h1 h2 he
  have e1 := union_inter_range (h X h1.1) h1.2.1
  have e2 := union_inter_range (h X' h2.1) h2.2.1
  rw [he] at e1
  rw [Prod.mk.injEq]
  exact ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩

/-- Display (9): shadow sets that lose an outside point are few. -/
lemma card_shadow_extend {m N q j : ℕ} {𝒜 : Finset (Finset ℕ)} (h : ∀ X ∈ 𝒜, X ⊆ range m) :
    #(∂^[j] (extend m N q 𝒜)) ≤ #(∂^[j] 𝒜) * N.choose q + 2 ^ m * low q N := by
  have hsub : ∂^[j] (extend m N q 𝒜) ⊆
      ((∂^[j] 𝒜) ×ˢ powersetCard q (Ico m (m + N))).image (fun p => p.1 ∪ p.2) ∪
      ((range m).powerset ×ˢ (Ico m (m + N)).powerset.filter (fun T => #T < q)).image
        (fun p => p.1 ∪ p.2) := by
    intro S hS
    obtain ⟨Y, hY, h1, h2⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS
    obtain ⟨X, hX, U, hU, hUq, rfl⟩ := mem_extend.1 hY
    have e := union_inter_range (h X hX) hU
    have hS' : S ∩ range m ∪ S \ range m = S := by rw [union_comm, sdiff_union_inter]
    have hSU : S \ range m ⊆ U := by
      rw [← e.2]; exact sdiff_subset_sdiff h1 (Subset.refl _)
    have hSX : S ∩ range m ⊆ X := by
      rw [← e.1]; exact inter_subset_inter_right h1
    rw [mem_union]
    rcases (card_le_card hSU).lt_or_eq with hc | hc
    · right
      refine mem_image.2 ⟨(S ∩ range m, S \ range m), ?_, hS'⟩
      rw [mem_product, mem_powerset, mem_filter, mem_powerset]
      exact ⟨inter_subset_right, hSU.trans hU, hUq ▸ hc⟩
    · left
      have hUe := eq_of_subset_of_card_le hSU hc.ge
      refine mem_image.2 ⟨(S ∩ range m, S \ range m), ?_, hS'⟩
      rw [mem_product, mem_powersetCard]
      refine ⟨mem_shadow_iterate_iff_exists_sdiff.2 ⟨X, hX, hSX, ?_⟩, hSU.trans hU,
        hc.trans hUq⟩
      rw [← h2]; congr 1
      ext a
      have h3 := @hU a
      have h4 : a ∈ X → a ∈ range m := fun h0 => h X hX h0
      have h5 := congrArg (a ∈ ·) hUe
      simp only [Finset.mem_sdiff, mem_inter, mem_union, mem_range, mem_Ico, eq_iff_iff] at *
      constructor
      · rintro ⟨h6, h7⟩; exact ⟨Or.inl h6, fun h8 => h7 ⟨h8, h4 h6⟩⟩
      · rintro ⟨h6 | h6, h7⟩
        · exact ⟨h6, fun h8 => h7 h8.1⟩
        · exact absurd (h5.2 h6).1 h7
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_image_le.trans ?_
    rw [card_product, card_powersetCard, Nat.card_Ico, Nat.add_sub_cancel_left]
  · refine card_image_le.trans ?_
    rw [card_product, card_powerset, card_range, card_lowsets, Nat.card_Ico,
      Nat.add_sub_cancel_left]

lemma excess_extend {m N q j : ℕ} (g : ℝ) {𝒜 : Finset (Finset ℕ)} (h : ∀ X ∈ 𝒜, X ⊆ range m) :
    excess g j 𝒜 * N.choose q - 2 ^ m * low q N ≤ excess g j (extend m N q 𝒜) := by
  have h1 : (#(∂^[j] (extend m N q 𝒜)) : ℝ) ≤ #(∂^[j] 𝒜) * N.choose q + 2 ^ m * low q N := by
    exact_mod_cast card_shadow_extend h
  have h2 : (#(extend m N q 𝒜) : ℝ) = #𝒜 * N.choose q := by exact_mod_cast card_extend h
  unfold excess
  rw [h2]; linarith

lemma extend_subset {m N q a n : ℕ} {𝒜 : Finset (Finset ℕ)}
    (h : 𝒜 ⊆ powersetCard a (range m)) (hn : m + N ≤ n) :
    extend m N q 𝒜 ⊆ powersetCard (a + q) (range n) := by
  intro Y hY
  obtain ⟨X, hX, U, hU, hUq, rfl⟩ := mem_extend.1 hY
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 (h hX)
  refine mem_powersetCard.2 ⟨union_subset (h1.trans (range_mono (by omega))) fun a ha => ?_, ?_⟩
  · have := mem_Ico.1 (hU ha); exact mem_range.2 (by omega)
  · rw [card_union_of_disjoint, h2, hUq]
    refine disjoint_left.2 fun a ha hb => ?_
    have := mem_Ico.1 (hU hb); have := mem_range.1 (h1 ha); omega

lemma excess_union (g : ℝ) (j : ℕ) {𝒜 ℬ : Finset (Finset ℕ)} (h : Disjoint 𝒜 ℬ) :
    excess g j 𝒜 + excess g j ℬ ≤ excess g j (𝒜 ∪ ℬ) := by
  have h1 : ∂^[j] (𝒜 ∪ ℬ) ⊆ ∂^[j] 𝒜 ∪ ∂^[j] ℬ := by
    intro S hS
    obtain ⟨X, hX, h1⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS
    rcases mem_union.1 hX with hX | hX
    · exact mem_union_left _ (mem_shadow_iterate_iff_exists_sdiff.2 ⟨X, hX, h1⟩)
    · exact mem_union_right _ (mem_shadow_iterate_iff_exists_sdiff.2 ⟨X, hX, h1⟩)
  have h2 : (#(∂^[j] (𝒜 ∪ ℬ)) : ℝ) ≤ #(∂^[j] 𝒜) + #(∂^[j] ℬ) := by
    exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
  have h3 : (#(𝒜 ∪ ℬ) : ℝ) = #𝒜 + #ℬ := by exact_mod_cast card_union_of_disjoint h
  unfold excess
  rw [h3]; linarith

/-! ### The smaller pool -/

/-- A pool size `N(n) ≤ n - m`, tending to infinity, with `C(N, q) / C(n, s) → x`. -/
lemma exists_pool {q s : ℕ} (hs : 1 ≤ s) (hsq : s < q) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ (∀ n, N n ≤ n - m) ∧
      Tendsto (fun n => ((N n).choose q : ℝ) / n.choose s) atTop (𝓝 x) := by
  classical
  set P : ℕ → ℕ → Prop := fun n N => (N.choose q : ℝ) ≤ x * n.choose s with hP
  set N : ℕ → ℕ := fun n => Nat.findGreatest (P n) (n - m) with hN
  have hle : ∀ n, N n ≤ n - m := fun n => Nat.findGreatest_le _
  have hspec : ∀ n, ((N n).choose q : ℝ) ≤ x * n.choose s := by
    intro n
    refine Nat.findGreatest_spec (P := P n) (Nat.zero_le (n - m)) ?_
    rw [hP]; simp only
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    push_cast; positivity
  have hT : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    have h1 := ((choose_tendsto_atTop hs).const_mul_atTop hx).eventually_ge_atTop
      (B.choose q : ℝ)
    filter_upwards [h1, eventually_ge_atTop (B + m)] with n h1 h2
    exact Nat.le_findGreatest (by omega) h1
  refine ⟨N, hT, hle, ?_⟩
  have hbig : ∀ᶠ n : ℕ in atTop, x * n.choose s < (n - m).choose q := by
    have h1 := ((choose_isLittleO hsq).tendsto_div_nhds_zero).const_mul x
    rw [mul_zero] at h1
    filter_upwards [h1.eventually_lt (choose_sub_div_tendsto q m) zero_lt_one,
      eventually_ge_atTop q] with n h2 h3
    have hpos : (0 : ℝ) < n.choose q := by exact_mod_cast Nat.choose_pos h3
    rw [← mul_div_assoc] at h2
    exact (div_lt_div_iff_of_pos_right hpos).1 h2
  have hnext : ∀ᶠ n : ℕ in atTop, x * n.choose s < (N n + 1).choose q := by
    filter_upwards [hbig] with n h1
    have h2 : N n ≠ n - m := by
      intro h; have := hspec n; rw [h] at this; linarith
    have h3 : N n + 1 ≤ n - m := by have := hle n; omega
    have := Nat.findGreatest_is_greatest (P := P n) (Nat.lt_succ_self _) h3
    exact not_le.1 this
  have hr : Tendsto (fun n => x * (((N n).choose q : ℝ) / (N n + 1).choose q)) atTop (𝓝 x) := by
    have := ((choose_sub_div_tendsto q 1).comp
      ((tendsto_add_atTop_nat 1).comp hT)).const_mul x
    simpa [Function.comp_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr tendsto_const_nhds ?_ ?_
  · filter_upwards [hnext, eventually_ge_atTop s] with n h1 h2
    have hpos : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos h2
    have hpos' : (0 : ℝ) < (N n + 1).choose q := lt_trans (by positivity) h1
    rw [← mul_div_assoc, div_le_div_iff₀ hpos' hpos]
    have h3 : (0 : ℝ) ≤ (N n).choose q := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop s] with n h2
    have hpos : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos h2
    rw [div_le_iff₀ hpos]; exact hspec n

/-- The construction of Section 3. -/
theorem lower_pair {t j w s ℓ : ℕ} (hs : 1 ≤ s) (hℓ : ℓ < t + w + 1)
    {𝒜 ℬ : Finset (Finset ℕ)}
    (hA : 𝒜 ⊆ powersetCard (t + w + 1) (range (t + 2 * w + 2)))
    (hB : ℬ ⊆ powersetCard ℓ (range (t + 2 * w + 2))) (hint : TInt t (𝒜 ∪ ℬ))
    {x : ℝ} (hx : 0 < x)
    (hpos : 0 < excess (widthRatio t j w) j 𝒜 + x * excess (widthRatio t j w) j ℬ)
    {y : ℝ} (hy : y < #𝒜 + x * #ℬ) :
    ∀ᶠ n : ℕ in atTop, y * n.choose s < maxBad t j w (t + w + 1 + s) n := by
  set m := t + 2 * w + 2 with hm
  set g := widthRatio t j w with hg
  set q := t + w + 1 + s - ℓ with hq
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_pool hs (by omega : s < q) m hx
  have h1 := choose_sub_div_tendsto s m
  have hsize : Tendsto (fun n : ℕ => #𝒜 * (((n - m).choose s : ℝ) / n.choose s) +
      #ℬ * (((N n).choose q : ℝ) / n.choose s)) atTop (𝓝 (#𝒜 + x * #ℬ)) := by
    have := (h1.const_mul (#𝒜 : ℝ)).add (hN3.const_mul (#ℬ : ℝ))
    rwa [mul_one, mul_comm (#ℬ : ℝ) x] at this
  have hexc : Tendsto (fun n : ℕ => (excess g j 𝒜 * (((n - m).choose s : ℝ) / n.choose s) -
      2 ^ m * ((low s n : ℝ) / n.choose s)) + (excess g j ℬ * (((N n).choose q : ℝ) / n.choose s) -
      2 ^ m * (((low q (N n) : ℝ) / (N n).choose q) * (((N n).choose q : ℝ) / n.choose s))))
      atTop (𝓝 (excess g j 𝒜 + x * excess g j ℬ)) := by
    have h2 := (h1.const_mul (excess g j 𝒜)).sub ((low_div_tendsto s).const_mul (2 ^ m))
    have h3 := (hN3.const_mul (excess g j ℬ)).sub
      ((((low_div_tendsto q).comp hN1).mul hN3).const_mul (2 ^ m))
    have h4 := h2.add h3
    simpa [mul_comm x] using h4
  filter_upwards [hsize.eventually_const_lt hy, hexc.eventually_const_lt hpos,
    eventually_ge_atTop (m + s), hN1.eventually_ge_atTop q] with n e1 e2 e3 e4
  have hc : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (by omega)
  have hc' : (0 : ℝ) < (N n).choose q := by exact_mod_cast Nat.choose_pos e4
  have hAg := ground_of_subset hA
  have hBg := ground_of_subset hB
  have hdis : Disjoint (extend m (n - m) s 𝒜) (extend m (N n) q ℬ) := by
    refine disjoint_left.2 fun Y hY hY' => ?_
    obtain ⟨X, hX, U, hU, -, rfl⟩ := mem_extend.1 hY
    obtain ⟨X', hX', U', hU', -, he⟩ := mem_extend.1 hY'
    have f1 := (union_inter_range (hAg X hX) hU).1
    rw [← he, (union_inter_range (hBg X' hX') hU').1] at f1
    have f2 := sized_of_subset hA hX
    have f3 := sized_of_subset hB hX'
    rw [f1] at f3; omega
  have hsub : extend m (n - m) s 𝒜 ∪ extend m (N n) q ℬ ⊆
      powersetCard (t + w + 1 + s) (range n) := by
    refine union_subset (extend_subset hA (by omega)) ?_
    have := extend_subset (N := N n) (q := q) (n := n) hB (by have := hN2 n; omega)
    rwa [show ℓ + q = t + w + 1 + s by omega] at this
  have hproj : ∀ Y ∈ extend m (n - m) s 𝒜 ∪ extend m (N n) q ℬ, ∃ X ∈ 𝒜 ∪ ℬ, X ⊆ Y := by
    intro Y hY
    rcases mem_union.1 hY with hY | hY
    · obtain ⟨X, hX, U, -, -, rfl⟩ := mem_extend.1 hY
      exact ⟨X, mem_union_left _ hX, subset_union_left⟩
    · obtain ⟨X, hX, U, -, -, rfl⟩ := mem_extend.1 hY
      exact ⟨X, mem_union_right _ hX, subset_union_left⟩
  have hint' : TInt t (extend m (n - m) s 𝒜 ∪ extend m (N n) q ℬ) := by
    intro Y hY Y' hY'
    obtain ⟨X, hX, h2⟩ := hproj Y hY
    obtain ⟨X', hX', h3⟩ := hproj Y' hY'
    exact (hint X hX X' hX').trans (card_le_card (inter_subset_inter h2 h3))
  have hexc' : 0 < excess g j (extend m (n - m) s 𝒜 ∪ extend m (N n) q ℬ) := by
    refine lt_of_lt_of_le ?_ (excess_union g j hdis)
    refine lt_of_lt_of_le ?_ (add_le_add (excess_extend g hAg) (excess_extend g hBg))
    have h2 := mul_pos e2 hc
    have h3 : (low s (n - m) : ℝ) ≤ low s n := by
      unfold low
      exact_mod_cast sum_le_sum fun i _ => Nat.choose_le_choose i (Nat.sub_le n m)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ m)
    have e : ((excess g j 𝒜 * (((n - m).choose s : ℝ) / n.choose s) -
      2 ^ m * ((low s n : ℝ) / n.choose s)) + (excess g j ℬ * (((N n).choose q : ℝ) / n.choose s) -
      2 ^ m * (((low q (N n) : ℝ) / (N n).choose q) * (((N n).choose q : ℝ) / n.choose s)))) *
        n.choose s = (excess g j 𝒜 * (n - m).choose s - 2 ^ m * low s n) +
          (excess g j ℬ * (N n).choose q - 2 ^ m * low q (N n)) := by
      field_simp
    rw [e] at h2
    linarith
  have hM := le_maxBad hsub hint' hexc'
  refine lt_of_lt_of_le ?_ (Nat.cast_le.2 hM : (_ : ℝ) ≤ _)
  rw [card_union_of_disjoint hdis, card_extend hAg, card_extend hBg]
  have h2 := mul_lt_mul_of_pos_right e1 hc
  have e : (#𝒜 * (((n - m).choose s : ℝ) / n.choose s) +
      #ℬ * (((N n).choose q : ℝ) / n.choose s)) * n.choose s =
      #𝒜 * (n - m).choose s + #ℬ * (N n).choose q := by field_simp
  rw [e] at h2
  push_cast
  exact h2

/-! ### The full family -/

lemma rho_mid_lt {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) :
    rho j (t + w + 1) (t + 2 * w + 2) < R j t w := by
  have h1 := rho_succ t j w w
  rw [show t + w + 1 + (w + 1) = t + 2 * w + 2 by ring,
    show t + w + 1 + w = t + 2 * w + 1 by ring] at h1
  have h2 := rho_low w hjt.le
  have hR := R_pos (v := w) hjt.le
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hjt' : (j : ℝ) < t := by exact_mod_cast hjt
  have hw : (0 : ℝ) ≤ w := by positivity
  have p1 : (0 : ℝ) < t + w + 1 - j := by linarith
  have p2 : (0 : ℝ) < (w + 1 + j) * (t + w + 1 - j) := by positivity
  refine lt_of_mul_lt_mul_right ?_ p2.le
  have e : rho j (t + w + 1) (t + 2 * w + 2) * ((w + 1 + j) * (t + w + 1 - j)) =
      R j t w * ((t + w + 1) * (w + 1)) := by
    linear_combination (t + w + 1 - (j : ℝ)) * h1 + ((w : ℝ) + 1) * h2
  rw [e]
  refine mul_lt_mul_of_pos_left ?_ hR
  nlinarith [mul_pos hj' (sub_pos.2 hjt')]

lemma shadow_powersetCard_subset (j a n : ℕ) :
    ∂^[j] (powersetCard a (range n)) ⊆ powersetCard (a - j) (range n) := by
  intro S hS
  obtain ⟨X, hX, h1, h2⟩ := mem_shadow_iterate_iff_exists_mem_card_add.1 hS
  obtain ⟨h3, h4⟩ := mem_powersetCard.1 hX
  exact mem_powersetCard.2 ⟨h1.trans h3, by omega⟩

/-- All `d`-sets on `[m]` form a `t`-intersecting family of positive difference. -/
lemma full_excess {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) :
    0 < excess (widthRatio t j w) j (powersetCard (t + w + 1) (range (t + 2 * w + 2))) := by
  have h1 := card_le_card (shadow_powersetCard_subset j (t + w + 1) (t + 2 * w + 2))
  rw [card_powersetCard, card_range] at h1
  have h1' : (#(∂^[j] (powersetCard (t + w + 1) (range (t + 2 * w + 2)))) : ℝ) ≤
      (t + 2 * w + 2).choose (t + w + 1 - j) := by exact_mod_cast h1
  have hC : (0 : ℝ) < (t + 2 * w + 2).choose (t + w + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h2 := choose_ratio (N := t + 2 * w + 2) (e := t + w + 1) (j := j) (by omega) (by omega)
  have h3 : ((t + 2 * w + 2).choose (t + w + 1 - j) : ℝ) / (t + 2 * w + 2).choose (t + w + 1) <
      R j t w := by rw [h2]; exact rho_mid_lt w hj hjt
  rw [div_lt_iff₀ hC] at h3
  unfold excess
  rw [widthRatio_eq w hjt.le, card_powersetCard, card_range]
  linarith

lemma full_tInt (t w : ℕ) : TInt t (powersetCard (t + w + 1) (range (t + 2 * w + 2))) := by
  intro X hX Y hY
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hX
  obtain ⟨h3, h4⟩ := mem_powersetCard.1 hY
  have h5 := card_union_add_card_inter X Y
  have h6 := card_le_card (union_subset h1 h3)
  rw [card_range] at h6
  omega

/-- **Lower bound in Theorem 1.** -/
theorem eventually_lt_maxBad {t j w s : ℕ} (hj : 1 ≤ j) (hjt : j < t) (hs1 : 1 ≤ s)
    {y : ℝ} (hy : y < threshold t j w) :
    ∀ᶠ n : ℕ in atTop, y * n.choose s < maxBad t j w (t + w + 1 + s) n := by
  rcases (threshold_isGreatest t j w).1 with h | ⟨𝒜, ℬ, ℓ, h, he⟩
  · refine lower_pair (ℓ := t) (𝒜 := powersetCard (t + w + 1) (range (t + 2 * w + 2)))
      (ℬ := ∅) hs1 (by omega) (Subset.refl _) (empty_subset _) ?_ one_pos ?_ ?_
    · rw [union_empty]; exact full_tInt t w
    · rw [excess_empty, mul_zero, add_zero]; exact full_excess w hj hjt
    · rw [h] at hy
      rw [card_powersetCard, card_range]; simpa using hy
  · have hB : (0 : ℝ) < #ℬ := by exact_mod_cast h.neB.card_pos
    set x₀ : ℝ := excess (widthRatio t j w) j 𝒜 / -excess (widthRatio t j w) j ℬ with hx₀
    have hneg := h.negB
    have hx₀pos : 0 < x₀ := div_pos h.posA (by linarith)
    have hval : threshold t j w = #𝒜 + x₀ * #ℬ := by
      rw [he, pairValue, hx₀]
      congr 1
      have h1 : (#(∂^[j] ℬ) : ℝ) / #ℬ - widthRatio t j w =
          -excess (widthRatio t j w) j ℬ / #ℬ := by
        unfold excess; field_simp; ring
      rw [h1, div_div_eq_mul_div, div_mul_eq_mul_div]
    set η : ℝ := (threshold t j w - y) / (2 * #ℬ) with hη
    have hηpos : 0 < η := div_pos (by linarith) (by positivity)
    set x := max (x₀ / 2) (x₀ - η) with hx
    have hx1 : 0 < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hx2 : x < x₀ := max_lt (by linarith) (by linarith)
    refine lower_pair hs1 h.lt h.subA h.subB h.int hx1 ?_ ?_
    · have h1 : x₀ * -excess (widthRatio t j w) j ℬ = excess (widthRatio t j w) j 𝒜 :=
        div_mul_cancel₀ _ (by linarith)
      have h2 := mul_lt_mul_of_pos_right hx2 (by linarith : 0 < -excess (widthRatio t j w) j ℬ)
      linarith
    · have h1 : x₀ - η ≤ x := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hB.le
      have h3 : η * #ℬ = (threshold t j w - y) / 2 := by rw [hη]; field_simp
      linarith

end IntersectingShadowThreshold
