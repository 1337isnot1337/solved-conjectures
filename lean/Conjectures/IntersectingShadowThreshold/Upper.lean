import Conjectures.IntersectingShadowThreshold.Threshold
import Conjectures.IntersectingShadowThreshold.Asymp

/-!
# Intersecting shadow thresholds: the upper bound in positive degree

Sections 4 and 5 of the written proof. Throughout `d = t + w + 1`, `m = t + 2w + 2`,
`k = d + s` with `s ≥ 1`, and `P = m + 2s = 2k - t`.
-/

namespace IntersectingShadowThreshold

open Finset Filter Topology
open scoped FinsetFamily

/-- A tail is regular if all its elements are at least `m + 2` (so there are at least `m + 2`
earlier points) and at most one lies in `[P]`. -/
def Regular (m P : ℕ) (T : Finset ℕ) : Prop := (∀ y ∈ T, m + 2 ≤ y) ∧ #(T ∩ range P) ≤ 1

open Classical in
/-- The union `𝒥` of the regular sections. -/
noncomputable def regUnion (m P s n : ℕ) (𝓕 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  ((powersetCard s (range n)).filter (Regular m P)).biUnion (section_ 𝓕)

lemma mem_regUnion {m P s n : ℕ} {𝓕 : Finset (Finset ℕ)} {X : Finset ℕ} :
    X ∈ regUnion m P s n 𝓕 ↔ ∃ T, T ⊆ range n ∧ #T = s ∧ Regular m P T ∧ X ∪ T ∈ 𝓕 ∧
      ∀ x ∈ X, ∀ y ∈ T, x < y := by
  simp only [regUnion, mem_biUnion, mem_filter, mem_powersetCard, mem_section, and_assoc]

lemma regUnion_sized {m P d s n : ℕ} {𝓕 : Finset (Finset ℕ)}
    (h : (𝓕 : Set (Finset ℕ)).Sized (d + s)) :
    (regUnion m P s n 𝓕 : Set (Finset ℕ)).Sized d := by
  intro X hX
  obtain ⟨T, -, h2, -, h4, h5⟩ := mem_regUnion.1 hX
  exact section_sized h h2 (mem_section.2 ⟨h4, h5⟩)

lemma regUnion_shifted {m P s n : ℕ} {𝓕 : Finset (Finset ℕ)} (h : Shifted 𝓕) :
    Shifted (regUnion m P s n 𝓕) := by
  intro X hX y hy x hxy hx
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := mem_regUnion.1 hX
  have hxT : x ∉ T := fun hT => lt_asymm hxy (h5 y hy x hT)
  have hyT : y ∉ T := fun hT => lt_irrefl _ (h5 y hy y hT)
  refine mem_regUnion.2 ⟨T, h1, h2, h3, ?_, ?_⟩
  · have := h _ h4 y (mem_union_left _ hy) x hxy (by simp [hx, hxT])
    convert this using 1
    ext a; simp only [mem_union, mem_insert, mem_erase]; grind
  · intro a ha z hz
    rcases mem_insert.1 ha with rfl | ha
    · exact hxy.trans (h5 y hy z hz)
    · exact h5 a (mem_of_mem_erase ha) z hz

/-- The intersection property of two regular sections whose tails start in this order. -/
lemma regular_inter {t d m P : ℕ} (hm : m + t = 2 * d) {𝓕 : Finset (Finset ℕ)}
    (hs : Shifted 𝓕) (htr : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, t ≤ #(X ∩ Y ∩ range P))
    {X Y T T' : Finset ℕ} (hX : X ∪ T ∈ 𝓕) (hY : Y ∪ T' ∈ 𝓕) (hXc : #X = d) (hYc : #Y = d)
    (hXT : ∀ x ∈ X, ∀ y ∈ T, x < y) (hreg : Regular m P T) {u : ℕ} (hu : u ∈ T)
    (huT : ∀ y ∈ T, u ≤ y) (huT' : ∀ y ∈ T', u ≤ y) : t ≤ #(X ∩ Y) := by
  by_contra hlt
  rw [not_le] at hlt
  have hone : ∀ a ∈ T, a < P → a = u := by
    intro a ha haP
    have huP : u < P := (huT a ha).trans_lt haP
    exact card_le_one.1 hreg.2 a (by simp [ha, haP]) u (by simp [hu, huP])
  have h1 := htr _ hX _ hY
  have hsub : (X ∪ T) ∩ (Y ∪ T') ∩ range P ⊆ insert u (X ∩ Y) := by
    intro a ha
    simp only [mem_inter, mem_union, mem_range, mem_insert] at ha ⊢
    obtain ⟨⟨h2 | h2, h3⟩, h4⟩ := ha
    · right
      refine ⟨h2, h3.resolve_right fun h => ?_⟩
      have := hXT a h2 u hu
      have := huT' a h
      omega
    · left; exact hone a h2 h4
  have hcard : #(X ∩ Y) + 1 = t := by
    have := (h1.trans (card_le_card hsub)).trans (card_insert_le _ _)
    omega
  -- a free point below `u`
  have hfree : ∃ q < u, q ∉ X ∪ Y := by
    by_contra hn
    push Not at hn
    have h2 : range u ⊆ X ∪ Y := fun q hq => hn q (mem_range.1 hq)
    have h3 := card_le_card h2
    have h4 := card_union_add_card_inter X Y
    have h5 := hreg.1 u hu
    rw [card_range] at h3
    omega
  obtain ⟨q, hqu, hq⟩ := hfree
  rw [mem_union, not_or] at hq
  have hqT : q ∉ T := fun h => by have := huT q h; omega
  have hqT' : q ∉ T' := fun h => by have := huT' q h; omega
  have h2 := hs _ hX u (mem_union_right _ hu) q hqu (by simp [hq.1, hqT])
  have h3 := htr _ h2 _ hY
  have hsub' : insert q ((X ∪ T).erase u) ∩ (Y ∪ T') ∩ range P ⊆ X ∩ Y := by
    intro a ha
    simp only [mem_inter, mem_union, mem_range, mem_insert, mem_erase] at ha ⊢
    obtain ⟨⟨rfl | ⟨h5, h2 | h2⟩, h9⟩, h4⟩ := ha
    · rcases h9 with h9 | h9
      · exact absurd h9 hq.2
      · exact absurd h9 hqT'
    · refine ⟨h2, h9.resolve_right fun h => ?_⟩
      have := hXT a h2 u hu
      have := huT' a h
      omega
    · exact absurd (hone a h2 h4) h5
  have := card_le_card hsub'
  omega

/-- **The common intersection condition** of Section 4. -/
theorem regUnion_tInt {t d m P s n : ℕ} (hm : m + t = 2 * d) (hs1 : 1 ≤ s)
    {𝓕 : Finset (Finset ℕ)} (hsz : (𝓕 : Set (Finset ℕ)).Sized (d + s)) (hs : Shifted 𝓕)
    (htr : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, t ≤ #(X ∩ Y ∩ range P)) : TInt t (regUnion m P s n 𝓕) := by
  intro X hX Y hY
  have hXc := regUnion_sized hsz hX
  have hYc := regUnion_sized hsz hY
  obtain ⟨T, -, h2, h3, h4, h5⟩ := mem_regUnion.1 hX
  obtain ⟨T', -, h2', h3', h4', h5'⟩ := mem_regUnion.1 hY
  have hT : T.Nonempty := card_pos.1 (by omega)
  have hT' : T'.Nonempty := card_pos.1 (by omega)
  rcases le_total (T.min' hT) (T'.min' hT') with h | h
  · exact regular_inter hm hs htr h4 h4' hXc hYc h5 h3 (min'_mem T hT)
      (fun y hy => min'_le _ _ hy) (fun y hy => h.trans (min'_le _ _ hy))
  · rw [inter_comm]
    exact regular_inter hm hs htr h4' h4 hYc hXc h5' h3' (min'_mem T' hT')
      (fun y hy => min'_le _ _ hy) (fun y hy => h.trans (min'_le _ _ hy))

/-! ### One weight for all regular sections -/

/-- If a shifted `t`-intersecting family `𝒥` of `d`-sets has a member missing `(t, w)`, one
weight `θ` bounds the score of all its subfamilies by `K`. -/
theorem exists_theta {t j w : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) {𝒥 : Finset (Finset ℕ)}
    (hsz : (𝒥 : Set (Finset ℕ)).Sized (t + w + 1)) (hs : Shifted 𝒥) (hint : TInt t 𝒥)
    {X₀ : Finset ℕ} (hX₀ : X₀ ∈ 𝒥) (hmiss : ¬ Hit t w X₀) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ thetaMax t j w ∧
      ∀ 𝒢 ⊆ 𝒥, #𝒢 + θ * excess (R j t w) j 𝒢 ≤ threshold t j w := by
  classical
  have ht : 1 ≤ t := hj.trans hjt
  set m := t + 2 * w + 2 with hm
  set 𝓗 := 𝒥.image (· ∩ range m) with hH
  have hHint : TInt t 𝓗 := by
    intro Z hZ Z' hZ'
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hZ
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hZ'
    rw [← inter_inter_distrib_right]
    exact trace_inter ht hs hint hX hY (by rw [hsz hX, hsz hY]; omega)
  have hlow : ∀ Z ∈ 𝓗, #Z < t + w + 1 → 1 ≤ w ∧ Hit (t + 1) (w - 1) Z := by
    intro Z hZ hc
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hZ
    obtain ⟨r, hr⟩ := exists_prefix ht hs hint hX₀ hY
    have h1 := pre_le_card X₀ r
    have h2 := pre_le_card Y r
    rw [hsz hX₀] at h1
    rw [hsz hY] at h2
    have h3 := pre_mono Y (by omega : r ≤ m)
    have h4 : pre Y m = #(Y ∩ range m) := rfl
    obtain ⟨hw, hh⟩ := hit_of_miss hmiss (by omega) hr
    exact ⟨hw, (hit_trace (by omega)).2 hh⟩
  set q : Finset (Finset ℕ) → ℝ :=
    fun ℬ => 1 / ((#(∂^[j] ℬ) : ℝ) / #ℬ - R j t w) with hq
  set 𝔅 := 𝓗.powerset.filter fun ℬ : Finset (Finset ℕ) => ℬ.Nonempty ∧
    ∃ ℓ < t + w + 1, (ℬ : Set (Finset ℕ)).Sized ℓ with hB
  have hB1 : ∀ ℬ ∈ 𝔅, ℬ ⊆ 𝓗 ∧ ℬ.Nonempty ∧ ∃ ℓ < t + w + 1, (ℬ : Set (Finset ℕ)).Sized ℓ := by
    intro ℬ h
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
    exact ⟨mem_powerset.1 h1, h2, h3⟩
  have hB2 : ∀ ℬ ∈ 𝔅, 0 < (#(∂^[j] ℬ) : ℝ) / #ℬ - R j t w ∧ q ℬ ≤ thetaMax t j w ∧
      excess (R j t w) j ℬ < 0 := by
    intro ℬ h
    obtain ⟨h1, h2, ℓ, h3, h4⟩ := hB1 ℬ h
    have h5 : ∀ Z ∈ ℬ, 1 ≤ w ∧ Hit (t + 1) (w - 1) Z := fun Z hZ =>
      hlow Z (h1 hZ) (by rw [h4 hZ]; exact h3)
    obtain ⟨Z, hZ⟩ := h2
    have hw := (h5 Z hZ).1
    have h6 := inv_le_of_gap hw hj hjt ⟨Z, hZ⟩ (gap_ratio (j := j) hw hjt fun Z hZ => (h5 Z hZ).2)
    exact ⟨h6.1, h6.2, gap_excess_neg hw hj hjt ⟨Z, hZ⟩ fun Z hZ => (h5 Z hZ).2⟩
  -- the maximal weight
  have hθ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ thetaMax t j w ∧ (∀ ℬ ∈ 𝔅, q ℬ ≤ θ) ∧
      (θ = 0 ∨ ∃ ℬ ∈ 𝔅, θ = q ℬ) := by
    rcases 𝔅.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, thetaMax_nonneg w hjt, by simp [h], Or.inl rfl⟩
    · obtain ⟨ℬ, h1, h2⟩ := exists_max_image 𝔅 q h
      exact ⟨q ℬ, (one_div_pos.2 (hB2 ℬ h1).1).le, (hB2 ℬ h1).2.1, h2, Or.inr ⟨ℬ, h1, rfl⟩⟩
  obtain ⟨θ, h0, h1, h2, h3⟩ := hθ
  refine ⟨θ, h0, h1, fun 𝒢 hG => ?_⟩
  have hneg : ∀ ℬ ∈ 𝔅, #ℬ + θ * excess (R j t w) j ℬ ≤ 0 := by
    intro ℬ h
    obtain ⟨p1, -, p2⟩ := hB2 ℬ h
    have hc : (0 : ℝ) < #ℬ := by exact_mod_cast (hB1 ℬ h).2.1.card_pos
    have h4 := mul_le_mul_of_nonpos_right (h2 ℬ h) p2.le
    have h5 : q ℬ * excess (R j t w) j ℬ = - #ℬ := by
      rw [hq]
      simp only
      rw [one_div_mul_eq_div, div_eq_iff p1.ne']
      unfold excess
      field_simp
      ring
    linarith
  have hK : ((t + 2 * w + 2).choose (t + w + 1) : ℝ) ≤ threshold t j w :=
    choose_le_threshold t j w
  have hsp := split_traces m 𝒢
  have hsum : #𝒢 + θ * excess (R j t w) j 𝒢 ≤
      ∑ U ∈ outer m 𝒢, (#(traces m 𝒢 U) + θ * excess (R j t w) j (traces m 𝒢 U)) := by
    rw [sum_add_distrib, ← mul_sum]
    have h4 := mul_le_mul_of_nonneg_left (hsp.excess_le (R j t w) j) h0
    have h5 : (#𝒢 : ℝ) = ∑ U ∈ outer m 𝒢, (#(traces m 𝒢 U) : ℝ) := by exact_mod_cast hsp.card
    linarith
  have hGs : (𝒢 : Set (Finset ℕ)).Sized (t + w + 1) := hsz.mono (by exact_mod_cast hG)
  have htrH : ∀ U, traces m 𝒢 U ⊆ 𝓗 := by
    intro U Z hZ
    obtain ⟨X, hX, -, rfl⟩ := mem_traces.1 hZ
    exact mem_image_of_mem _ (hG hX)
  have hterm : ∀ U ∈ outer m 𝒢, (#(traces m 𝒢 U) + θ * excess (R j t w) j (traces m 𝒢 U)) ≤
      if U = ∅ then threshold t j w else 0 := by
    intro U hU
    split_ifs with hUe
    · subst hUe
      have hsz' := traces_sized (p := m) hGs ∅
      rw [card_empty, Nat.sub_zero] at hsz'
      have hsub : traces m 𝒢 ∅ ⊆ powersetCard (t + w + 1) (range m) := fun Z hZ =>
        mem_powersetCard.2 ⟨traces_subset hZ, hsz' hZ⟩
      have hc : (#(traces m 𝒢 ∅) : ℝ) ≤ (t + 2 * w + 2).choose (t + w + 1) := by
        have := card_le_card hsub
        rw [card_powersetCard, card_range] at this; exact_mod_cast this
      by_cases hE : excess (R j t w) j (traces m 𝒢 ∅) ≤ 0
      · have := mul_nonpos_of_nonneg_of_nonpos h0 hE
        linarith
      · rcases h3 with rfl | ⟨ℬ, hBm, rfl⟩
        · linarith
        · obtain ⟨b1, b2, ℓ, b3, b4⟩ := hB1 ℬ hBm
          have hp : Pair t j w ℓ (traces m 𝒢 ∅) ℬ := by
            refine ⟨hsub, ?_, ?_, b3, ?_, b2, ?_, ?_, ?_⟩
            · intro Z hZ
              obtain ⟨X, -, rfl⟩ := mem_image.1 (b1 hZ)
              exact mem_powersetCard.2 ⟨inter_subset_right, b4 hZ⟩
            · obtain ⟨Z, hZ⟩ := b2
              have := hHint Z (b1 hZ) Z (b1 hZ)
              rwa [inter_self, b4 hZ] at this
            · rw [nonempty_iff_ne_empty]
              intro he; rw [he, excess_empty] at hE; exact hE le_rfl
            · rw [widthRatio_eq w hjt]; exact not_le.1 hE
            · rw [widthRatio_eq w hjt]; exact (hB2 ℬ hBm).2.2
            · exact hHint.mono (union_subset (htrH ∅) b1)
          have := pairValue_le_threshold hp
          rw [pairValue, widthRatio_eq w hjt] at this
          rw [hq]; simp only
          rw [one_div_mul_eq_div]; exact this
    · refine hneg _ (mem_filter.2 ⟨mem_powerset.2 (htrH U), ?_, t + w + 1 - #U, ?_, ?_⟩)
      · obtain ⟨X, hX, he⟩ := mem_image.1 hU
        exact ⟨_, mem_traces.2 ⟨X, hX, he, rfl⟩⟩
      · have : 0 < #U := card_pos.2 (nonempty_iff_ne_empty.2 hUe)
        omega
      · exact traces_sized hGs U
  refine hsum.trans ((sum_le_sum hterm).trans ?_)
  rw [sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact le_trans (by positivity) hK

end IntersectingShadowThreshold
