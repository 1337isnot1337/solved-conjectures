import Conjectures.IntersectingShadowThreshold.Upper

/-!
# Intersecting shadow thresholds: paying for the exceptional sections

The counting part of Sections 4 and 5, ending with `M(n) ≤ K C(n, s)` for all large `n`.
-/

namespace IntersectingShadowThreshold

open Finset Filter Topology
open scoped FinsetFamily

/-! ### Counting tails -/

lemma card_lowsets (s : ℕ) (G : Finset ℕ) :
    #(G.powerset.filter fun T => #T < s) = low s #G := by
  have : G.powerset.filter (fun T => #T < s) =
      (range s).biUnion fun i => powersetCard i G := by
    ext T
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨#T, h2, h1, rfl⟩
    · rintro ⟨i, h1, h2, rfl⟩; exact ⟨h2, h1⟩
  rw [this, card_biUnion]
  · simp [low]
  · intro i _ i' _ hne
    refine disjoint_left.2 fun T hT hT' => hne ?_
    rw [← (mem_powersetCard.1 hT).2, (mem_powersetCard.1 hT').2]

/-- Tails with least element `r`. -/
def tailsAt (s n r : ℕ) : Finset (Finset ℕ) :=
  (powersetCard s (range n)).filter fun T => r ∈ T ∧ ∀ y ∈ T, r ≤ y

lemma card_tailsAt {s n r : ℕ} (hs : 1 ≤ s) (hr : r < n) :
    #(tailsAt s n r) = (n - (r + 1)).choose (s - 1) := by
  have : tailsAt s n r = (powersetCard (s - 1) (Ico (r + 1) n)).image (insert r) := by
    ext T
    simp only [tailsAt, mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨T.erase r, ⟨fun a ha => ?_, by rw [card_erase_of_mem h3, h2]⟩, insert_erase h3⟩
      obtain ⟨ha1, ha2⟩ := mem_erase.1 ha
      have := h4 a ha2
      have := mem_range.1 (h1 ha2)
      exact mem_Ico.2 ⟨by omega, this⟩
    · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
      have hrS : r ∉ S := fun h => by have := mem_Ico.1 (h1 h); omega
      refine ⟨⟨insert_subset (mem_range.2 hr) fun a ha => ?_, ?_⟩, mem_insert_self _ _, ?_⟩
      · exact mem_range.2 (mem_Ico.1 (h1 ha)).2
      · rw [card_insert_of_notMem hrS, h2]; omega
      · intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · have := mem_Ico.1 (h1 hy); omega
  rw [this, card_image_of_injOn, card_powersetCard, Nat.card_Ico]
  intro S hS S' hS' he
  have h1 : r ∉ S := fun h => by have := mem_Ico.1 ((mem_powersetCard.1 hS).1 h); omega
  have h2 : r ∉ S' := fun h => by have := mem_Ico.1 ((mem_powersetCard.1 hS').1 h); omega
  rw [← erase_insert h1, he, erase_insert h2]

/-- Tails with at least two elements in `[P]` are few. -/
lemma card_two_low (s n P : ℕ) :
    #((powersetCard s (range n)).filter fun T => 2 ≤ #(T ∩ range P)) ≤
      2 ^ P * low (s - 1) n := by
  rw [← card_range n, ← card_lowsets, ← card_range P, ← card_powerset, card_range P,
    ← card_product, card_range n]
  refine card_le_card_of_injOn (fun T => (T ∩ range P, T \ range P)) ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    obtain ⟨h1, h3⟩ := mem_powersetCard.1 h1
    have := card_sdiff_add_card_inter T (range P)
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter]
    exact ⟨inter_subset_right, sdiff_subset.trans h1, by omega⟩
  · intro T _ T' _ he
    simp only [Prod.mk.injEq] at he
    rw [← sdiff_union_inter T (range P), he.1, he.2, sdiff_union_inter]

/-! ### The small case -/

/-- On a fixed finite ground set negative differences are uniformly negative. -/
lemma exists_delta (g : ℝ) (j P : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ 𝒢 ⊆ (range P).powerset, excess g j 𝒢 < 0 → excess g j 𝒢 ≤ -δ * #𝒢 := by
  classical
  set 𝔊 := (range P).powerset.powerset.filter fun 𝒢 => excess g j 𝒢 < 0 with hG
  rcases 𝔊.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun 𝒢 h1 h2 => ?_⟩
    have : 𝒢 ∈ 𝔊 := mem_filter.2 ⟨mem_powerset.2 h1, h2⟩
    rw [h] at this; simp at this
  · obtain ⟨𝒢₀, h1, h2⟩ := exists_min_image 𝔊 (fun 𝒢 => -excess g j 𝒢 / #𝒢) h
    have hpos : ∀ 𝒢, excess g j 𝒢 < 0 → (0 : ℝ) < #𝒢 := by
      intro 𝒢 h3
      have : 𝒢.Nonempty := by
        rw [nonempty_iff_ne_empty]; intro he; rw [he, excess_empty] at h3
        exact lt_irrefl _ h3
      exact_mod_cast this.card_pos
    have h3 := (mem_filter.1 h1).2
    refine ⟨-excess g j 𝒢₀ / #𝒢₀, div_pos (by linarith) (hpos _ h3), fun 𝒢 h4 h5 => ?_⟩
    have h6 := h2 𝒢 (mem_filter.2 ⟨mem_powerset.2 h4, h5⟩)
    have h7 := hpos _ h5
    rw [le_div_iff₀ h7] at h6
    linarith

/-- If `𝓕` has positive difference and every member of `𝒥` hits `(t, w)`, then
`|𝓕| = O(n^{s-1})`. -/
theorem small_case {t j s : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) (hs1 : 1 ≤ s) :
    ∃ c : ℝ, ∀ n, ∀ 𝓕 ⊆ powersetCard (t + w + 1 + s) (range n), Shifted 𝓕 → TInt t 𝓕 →
      0 < excess (R j t w) j 𝓕 →
      (∀ X ∈ regUnion (t + 2 * w + 2) (t + 2 * w + 2 + 2 * s) s n 𝓕, Hit t w X) →
      (#𝓕 : ℝ) ≤ c * low s n := by
  set P := t + 2 * w + 2 + 2 * s with hP
  set g := R j t w with hg
  have hgpos : 0 < g := R_pos hjt.le
  obtain ⟨δ, hδ, hδ'⟩ := exists_delta g j P
  refine ⟨2 ^ P * (1 + g / δ), fun n 𝓕 hF hs hint hpos hit => ?_⟩
  have hsz := sized_of_subset hF
  obtain ⟨X₀, hX₀, hmiss⟩ := exists_miss hjt.le hpos
  have hsp := split_traces P 𝓕
  have hneg : ∀ U ∈ outer P 𝓕, s ≤ #U → excess g j (traces P 𝓕 U) < 0 := by
    intro U hU hc
    obtain ⟨X₁, hX₁, he₁⟩ := mem_image.1 hU
    have hne : (traces P 𝓕 U).Nonempty := ⟨_, mem_traces.2 ⟨X₁, hX₁, he₁, rfl⟩⟩
    have hUn : U ⊆ range n := by
      rw [← he₁]; exact sdiff_subset.trans (ground_of_subset hF X₁ hX₁)
    have hUP : ∀ y ∈ U, P ≤ y := by
      intro y hy; rw [← he₁] at hy
      simpa using (mem_sdiff.1 hy).2
    have htsz := traces_sized (p := P) hsz U
    rcases hc.eq_or_lt with hc | hc
    · have hJ : ∀ Z ∈ traces P 𝓕 U, Hit t w Z := by
        intro Z hZ
        have hZP := traces_subset hZ
        refine hit Z (mem_regUnion.2 ⟨U, hUn, hc.symm, ⟨fun y hy => ?_, ?_⟩, ?_, ?_⟩)
        · have := hUP y hy; omega
        · have : U ∩ range P = ∅ := by
            rw [← disjoint_iff_inter_eq_empty, disjoint_left]
            intro a ha ha'; have := hUP a ha; have := mem_range.1 ha'; omega
          rw [this]; simp
        · exact hsp.mem U hU Z hZ
        · intro x hx y hy
          exact (mem_range.1 (hZP hx)).trans_le (hUP y hy)
      have := width_lt hj hjt hJ hne fun Z hZ => by rw [htsz hZ]; omega
      unfold excess; linarith
    · have hJ : ∀ Z ∈ traces P 𝓕 U, 1 ≤ w ∧ Hit (t + 1) (w - 1) Z := by
        intro Z hZ
        obtain ⟨Y, hY, -, hYZ⟩ := mem_traces.1 hZ
        obtain ⟨r, hr⟩ := exists_prefix (hj.trans hjt.le) hs hint hX₀ hY
        have h1 := pre_le_card X₀ r
        have h2 := pre_le_card Y r
        rw [hsz hX₀] at h1
        rw [hsz hY] at h2
        have h3 := pre_mono Y (by omega : r ≤ P)
        have h4 : pre Y P = #Z := by rw [← hYZ]; rfl
        have h5 : #Z = t + w + 1 + s - #U := htsz hZ
        obtain ⟨hw, hh⟩ := hit_of_miss hmiss (by omega) hr
        exact ⟨hw, by rw [← hYZ]; exact (hit_trace (by omega)).2 hh⟩
      obtain ⟨Z, hZ⟩ := hne
      exact gap_excess_neg (hJ Z hZ).1 hj hjt.le ⟨Z, hZ⟩ fun Z hZ => (hJ Z hZ).2
  -- comparison of the two parts
  have hcardF : (#𝓕 : ℝ) = ∑ U ∈ outer P 𝓕, (#(traces P 𝓕 U) : ℝ) := by exact_mod_cast hsp.card
  have hterm : ∀ U ∈ outer P 𝓕, excess g j (traces P 𝓕 U) ≤
      -δ * #(traces P 𝓕 U) + if #U < s then (g + δ) * 2 ^ P else 0 := by
    intro U hU
    have hsub : traces P 𝓕 U ⊆ (range P).powerset := fun Z hZ => mem_powerset.2 (traces_subset hZ)
    split_ifs with h
    · have h1 : (#(traces P 𝓕 U) : ℝ) ≤ 2 ^ P := by
        have := card_le_card hsub
        rw [card_powerset, card_range] at this; exact_mod_cast this
      have h2 : (0 : ℝ) ≤ #(∂^[j] (traces P 𝓕 U)) := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ g + δ)
      unfold excess; linarith
    · rw [add_zero]; exact hδ' _ hsub (hneg U hU (not_lt.1 h))
  have hcount : (#((outer P 𝓕).filter fun U => #U < s) : ℝ) ≤ low s n := by
    rw [← card_range n, ← card_lowsets]
    norm_cast
    apply card_le_card
    intro U hU
    obtain ⟨h1, h2⟩ := mem_filter.1 hU
    obtain ⟨X, hX, rfl⟩ := mem_image.1 h1
    exact mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans (ground_of_subset hF X hX)), h2⟩
  have h1 := hpos.trans_le ((hsp.excess_le g j).trans (sum_le_sum hterm))
  rw [sum_add_distrib, ← mul_sum, ← hcardF, ← sum_filter, sum_const, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (g + δ) * 2 ^ P)
  refine le_of_mul_le_mul_left ?_ hδ
  have e : δ * (2 ^ P * (1 + g / δ) * low s n) = low s n * ((g + δ) * 2 ^ P) := by
    field_simp; ring
  rw [e]; linarith

/-! ### The main case -/

/-- The bound for `|𝓕|` before the asymptotic comparison. -/
theorem main_case {t j w s n : ℕ} (hj : 1 ≤ j) (hjt : j < t) (hs1 : 1 ≤ s)
    (hn : t + 2 * w + 4 ≤ n) {𝓕 : Finset (Finset ℕ)}
    (hF : 𝓕 ⊆ powersetCard (t + w + 1 + s) (range n)) (hs : Shifted 𝓕) (hint : TInt t 𝓕)
    (hpos : 0 < excess (R j t w) j 𝓕) {X₀ : Finset ℕ}
    (hX₀ : X₀ ∈ regUnion (t + 2 * w + 2) (t + 2 * w + 2 + 2 * s) s n 𝓕) (hmiss : ¬ Hit t w X₀) :
    (#𝓕 : ℝ) + ((t + 2 * w + 4) * (t + 2 * w + 2).choose (t + w + 1)) *
        (n - (t + 2 * w + 4)).choose (s - 1) ≤
      threshold t j w * n.choose s +
        ((∑ r ∈ range (t + 2 * w + 4), pay t j w r) * (n - 1).choose (s - 1) +
        (2 ^ (t + 2 * w + 2 + 2 * s) * (1 + thetaMax t j w * R j t w) *
          2 ^ (t + 2 * w + 2 + 2 * s)) * low (s - 1) n) := by
  classical
  set m := t + 2 * w + 2 with hm
  set P := m + 2 * s with hP
  set g := R j t w with hg
  set K := threshold t j w with hK
  set C : ℝ := (m.choose (t + w + 1) : ℝ) with hC
  have hCK : C ≤ K := choose_le_threshold t j w
  have ht : 1 ≤ t := by omega
  have hgpos : 0 < g := R_pos hjt.le
  have hθm := thetaMax_nonneg w hjt.le
  have hsz := sized_of_subset hF
  have htr : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, t ≤ #(X ∩ Y ∩ range P) := fun X hX Y hY =>
    trace_inter ht hs hint hX hY (by rw [hsz hX, hsz hY]; omega)
  obtain ⟨θ, h0, h1, hθ⟩ := exists_theta hj hjt.le (regUnion_sized (m := m) (P := P) hsz)
    (regUnion_shifted hs) (regUnion_tInt (by omega) hs1 hsz hs htr) hX₀ hmiss
  have hsp := split_section hsz (ground_of_subset hF)
  set V : Finset ℕ → ℝ := fun T => #(section_ 𝓕 T) + θ * excess g j (section_ 𝓕 T) with hV
  have hsum : (#𝓕 : ℝ) ≤ ∑ T ∈ powersetCard s (range n), V T := by
    rw [hV, sum_add_distrib, ← mul_sum]
    have h4 := mul_le_mul_of_nonneg_left (hsp.excess_le g j) h0
    have h5 : (#𝓕 : ℝ) = ∑ T ∈ powersetCard s (range n), (#(section_ 𝓕 T) : ℝ) := by
      exact_mod_cast hsp.card
    have := mul_nonneg h0 hpos.le
    linarith
  set c₁ : ℝ := 2 ^ P * (1 + thetaMax t j w * g) with hc₁
  -- pointwise bound
  have hpt : ∀ T ∈ powersetCard s (range n), V T ≤ K +
      (∑ r ∈ range (m + 2), if T ∈ tailsAt s n r then pay t j w r - C else 0) +
      if 2 ≤ #(T ∩ range P) then c₁ else 0 := by
    intro T hT
    have hTs := (mem_powersetCard.1 hT).2
    have hTn := (mem_powersetCard.1 hT).1
    have hTne : T.Nonempty := card_pos.1 (by omega)
    have hc₁0 : 0 ≤ c₁ := by positivity
    have hK0 : 0 ≤ K := le_trans (by positivity) hCK
    have hlast : 0 ≤ (if 2 ≤ #(T ∩ range P) then c₁ else 0 : ℝ) := by split_ifs <;> simp [hc₁0]
    set u := T.min' hTne with hu
    have huT : u ∈ T := min'_mem _ _
    have hmin : ∀ y ∈ T, u ≤ y := fun y hy => min'_le _ _ hy
    by_cases hlow : u < m + 2
    · have hsingle : (∑ r ∈ range (m + 2), if T ∈ tailsAt s n r then pay t j w r - C else 0) =
          pay t j w u - C := by
        rw [sum_eq_single u]
        · rw [ite_eq_left]
          exact mem_filter.2 ⟨hT, huT, hmin⟩
        · intro r _ hne
          rw [ite_eq_right]
          intro h
          obtain ⟨-, h2, h3⟩ := mem_filter.1 h
          exact hne (le_antisymm (h3 u huT) (hmin r h2))
        · intro h; exact absurd (mem_range.2 hlow) h
      rw [hsingle]
      have hsub : section_ 𝓕 T ⊆ powersetCard (t + w + 1) (range u) := fun Z hZ =>
        mem_powersetCard.2 ⟨fun a ha => mem_range.2 ((mem_section.1 hZ).2 a ha u huT),
          section_sized hsz hTs hZ⟩
      have := score_le hjt.le h0 h1 hsub
      have h7 : V T ≤ pay t j w u := this
      linarith
    · have hzero : (∑ r ∈ range (m + 2), if T ∈ tailsAt s n r then pay t j w r - C else 0) =
          0 := by
        refine sum_eq_zero fun r hr => ?_
        rw [ite_eq_right]
        intro h
        obtain ⟨-, h2, -⟩ := mem_filter.1 h
        have := hmin r h2
        have := mem_range.1 hr
        omega
      rw [hzero, add_zero]
      by_cases hex : 2 ≤ #(T ∩ range P)
      · rw [ite_eq_left hex]
        have huP : u < P := by
          obtain ⟨a, ha⟩ : (T ∩ range P).Nonempty := card_pos.1 (by omega)
          obtain ⟨h2, h3⟩ := mem_inter.1 ha
          exact (hmin a h2).trans_lt (mem_range.1 h3)
        have hsub : section_ 𝓕 T ⊆ (range P).powerset := fun Z hZ => mem_powerset.2 fun a ha =>
          mem_range.2 (((mem_section.1 hZ).2 a ha u huT).trans huP)
        have h2 : (#(section_ 𝓕 T) : ℝ) ≤ 2 ^ P := by
          have := card_le_card hsub
          rw [card_powerset, card_range] at this; exact_mod_cast this
        have h3 : excess g j (section_ 𝓕 T) ≤ g * 2 ^ P := by
          have h4 : (0 : ℝ) ≤ #(∂^[j] (section_ 𝓕 T)) := by positivity
          have := mul_le_mul_of_nonneg_left h2 hgpos.le
          unfold excess; linarith
        have h4 : θ * excess g j (section_ 𝓕 T) ≤ thetaMax t j w * (g * 2 ^ P) :=
          (mul_le_mul_of_nonneg_left h3 h0).trans
            (mul_le_mul_of_nonneg_right h1 (by positivity))
        have : V T ≤ c₁ := by
          rw [hV, hc₁]; simp only; linarith
        linarith
      · rw [ite_eq_right hex, add_zero]
        refine hθ _ fun Z hZ => ?_
        obtain ⟨h2, h3⟩ := mem_section.1 hZ
        refine mem_regUnion.2 ⟨T, hTn, hTs, ⟨fun y hy => ?_, by omega⟩, h2, h3⟩
        have := hmin y hy; omega
  have hall := hsum.trans (sum_le_sum hpt)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_powersetCard, card_range, nsmul_eq_mul,
    ← sum_filter, sum_const, nsmul_eq_mul, sum_comm] at hall
  -- the low tails
  have hlowsum : ∑ r ∈ range (m + 2), ∑ T ∈ powersetCard s (range n),
      (if T ∈ tailsAt s n r then pay t j w r - C else 0) ≤
      (∑ r ∈ range (m + 2), pay t j w r) * (n - 1).choose (s - 1) -
        ((m + 2) * C) * (n - (m + 2)).choose (s - 1) := by
    have e1 : ∀ r ∈ range (m + 2), ∑ T ∈ powersetCard s (range n),
        (if T ∈ tailsAt s n r then pay t j w r - C else 0) ≤
        pay t j w r * (n - 1).choose (s - 1) - C * (n - (m + 2)).choose (s - 1) := by
      intro r hr
      have hr := mem_range.1 hr
      have h2 : (powersetCard s (range n)).filter (· ∈ tailsAt s n r) = tailsAt s n r := by
        ext T; simp only [tailsAt, mem_filter]; tauto
      rw [← sum_filter, h2, sum_const, card_tailsAt hs1 (by omega), nsmul_eq_mul]
      have h3 : ((n - (r + 1)).choose (s - 1) : ℝ) ≤ (n - 1).choose (s - 1) := by
        exact_mod_cast Nat.choose_le_choose _ (by omega)
      have h4 : ((n - (m + 2)).choose (s - 1) : ℝ) ≤ (n - (r + 1)).choose (s - 1) := by
        exact_mod_cast Nat.choose_le_choose _ (by omega)
      have h5 := mul_le_mul_of_nonneg_left h3 (pay_nonneg w r hjt.le)
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C)
      linarith
    refine (sum_le_sum e1).trans (le_of_eq ?_)
    rw [sum_sub_distrib, sum_mul, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  have htwo : (#((powersetCard s (range n)).filter fun T => 2 ≤ #(T ∩ range P)) : ℝ) * c₁ ≤
      (c₁ * 2 ^ P) * low (s - 1) n := by
    have h2 : (#((powersetCard s (range n)).filter fun T => 2 ≤ #(T ∩ range P)) : ℝ) ≤
        2 ^ P * low (s - 1) n := by exact_mod_cast card_two_low s n P
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ c₁)
    linarith
  have hmc : (m : ℝ) + 2 = t + 2 * w + 4 := by rw [hm]; push_cast; ring
  rw [hmc] at hlowsum
  linarith

lemma le_maxBad {t j w k n : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜 ⊆ powersetCard k (range n))
    (ht : TInt t 𝒜) (hpos : 0 < excess (widthRatio t j w) j 𝒜) : #𝒜 ≤ maxBad t j w k n := by
  classical
  unfold maxBad
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 h, ht, hpos⟩)

/-- `M(n)` is zero or attained. -/
lemma maxBad_spec (t j w k n : ℕ) : maxBad t j w k n = 0 ∨
    ∃ 𝒜 ⊆ powersetCard k (range n), TInt t 𝒜 ∧ 0 < excess (widthRatio t j w) j 𝒜 ∧
      #𝒜 = maxBad t j w k n := by
  classical
  unfold maxBad
  set 𝔉 := (powersetCard k (range n)).powerset.filter fun 𝒜 =>
    TInt t 𝒜 ∧ 0 < excess (widthRatio t j w) j 𝒜
  rcases 𝔉.eq_empty_or_nonempty with h | h
  · left; rw [h]; simp
  · right
    obtain ⟨𝒜, h1, h2⟩ := exists_mem_eq_sup 𝔉 h card
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
    exact ⟨𝒜, mem_powerset.1 h3, h4, h5, h2.symm⟩

/-- A counterexample may be taken shifted. -/
lemma maxBad_spec_shifted (t j w k n : ℕ) : maxBad t j w k n = 0 ∨
    ∃ 𝒜 ⊆ powersetCard k (range n), Shifted 𝒜 ∧ TInt t 𝒜 ∧
      0 < excess (widthRatio t j w) j 𝒜 ∧ #𝒜 = maxBad t j w k n := by
  rcases maxBad_spec t j w k n with h | ⟨𝒜, h1, h2, h3, h4⟩
  · exact Or.inl h
  · obtain ⟨𝒜', s1, r1, t1⟩ := exists_shifted 𝒜
    exact Or.inr ⟨𝒜', r1.subset h1, s1, t1 t h2, h3.trans_le r1.excess_le, r1.card.trans h4⟩

/-- **Upper bound in Theorem 1**, at the constant itself. -/
theorem eventually_maxBad_le {t j w s : ℕ} (hj : 1 ≤ j) (hjt : j < t) (hs1 : 1 ≤ s) :
    ∀ᶠ n : ℕ in atTop,
      (maxBad t j w (t + w + 1 + s) n : ℝ) ≤ threshold t j w * n.choose s := by
  obtain ⟨c, hc⟩ := small_case w hj hjt hs1
  have hC : (0 : ℝ) < (t + 2 * w + 2).choose (t + w + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hK := choose_le_threshold t j w
  have h1 := eventually_low (hC.trans_le hK) c s
  have h2 := eventually_payment (sum_nonneg fun r _ => pay_nonneg w r hjt.le)
    (pay_sum w hj hjt) (2 ^ (t + 2 * w + 2 + 2 * s) * (1 + thetaMax t j w * R j t w) *
          2 ^ (t + 2 * w + 2 + 2 * s)) (s - 1) (t + 2 * w + 4)
  filter_upwards [h1, h2, eventually_ge_atTop (t + 2 * w + 4)] with n hn1 hn2 hn3
  rcases maxBad_spec_shifted t j w (t + w + 1 + s) n with h | ⟨𝓕, hF, hs, hint, hpos, he⟩
  · rw [h]
    have := hC.trans_le hK
    push_cast; positivity
  · rw [← he]
    rw [widthRatio_eq w hjt.le] at hpos
    by_cases hall : ∀ X ∈ regUnion (t + 2 * w + 2) (t + 2 * w + 2 + 2 * s) s n 𝓕, Hit t w X
    · exact (hc n 𝓕 hF hs hint hpos hall).trans hn1
    · push Not at hall
      obtain ⟨X₀, hX₀, hmiss⟩ := hall
      have := main_case hj hjt hs1 hn3 hF hs hint hpos hX₀ hmiss
      linarith

end IntersectingShadowThreshold
