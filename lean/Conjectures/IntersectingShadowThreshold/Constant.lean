import Conjectures.IntersectingShadowThreshold.Lower
import Conjectures.IntersectingShadowThreshold.Colex

/-!
# Intersecting shadow thresholds: the constant scale

Section 6 of the written proof. Here `k = d = t + w + 1` and `m = 2k - t = t + 2w + 2`.
-/

namespace IntersectingShadowThreshold

open Finset
open scoped FinsetFamily

/-- The possible traces: subsets of `[m]` with between `t` and `k` elements. -/
def traceSets (t w : ℕ) : Finset (Finset ℕ) :=
  (range (t + 2 * w + 2)).powerset.filter fun X => t ≤ #X ∧ #X ≤ t + w + 1

/-- The total `Σ_X a_X`. -/
def total (t w : ℕ) (a : Finset ℕ → ℕ) : ℕ := ∑ X ∈ traceSets t w, a X

/-- The constraints of Section 6 on the integers `a_X`, ending with (14). Here
`k = t + w + 1`, `m = t + 2w + 2` and `C = C(m, k)`. -/
structure Admissible (t j w : ℕ) (a : Finset ℕ → ℕ) : Prop where
  one_le : 1 ≤ total t w a
  lt : total t w a < 2 * (t + 2 * w + 2).choose (t + w + 1)
  full : ∀ X ∈ traceSets t w, #X = t + w + 1 → a X ≤ 1
  int : TInt t ((traceSets t w).filter fun X => 0 < a X)
  shadow : ((∑ Y ∈ (range (t + 2 * w + 2)).powerset.filter (fun Y => #Y ≤ t + w + 1 - j),
      ((traceSets t w).filter fun X => Y ⊆ X ∧ #X ≤ #Y + j).sup fun X =>
        colexShadow (t + w + 1 - #X) (t + w + 1 - j - #Y) (a X) : ℕ) : ℝ) <
      widthRatio t j w * total t w a

/-- The constant `K₀` of Theorem 2: the largest total of an admissible choice
(see `constantThreshold_eq`). -/
noncomputable def constantThreshold (t j w : ℕ) : ℕ :=
  sSup {N | ∃ a, Admissible t j w a ∧ N = total t w a}

/-! ### Fibres over a trace -/

lemma union_sdiff_union {X U Y V : Finset ℕ} (h1 : Y ⊆ X) (h2 : V ⊆ U) (h3 : Disjoint X U) :
    (X ∪ U) \ (Y ∪ V) = (X \ Y) ∪ (U \ V) := by
  ext x
  have h4 := @h1 x
  have h5 := @h2 x
  have h6 : x ∈ X → x ∉ U := fun hx => disjoint_left.1 h3 hx
  simp only [mem_sdiff, mem_union]
  tauto

/-- The outside parts of the members with trace `X` on `[m]`. -/
def fibre (m : ℕ) (𝓕 : Finset (Finset ℕ)) (X : Finset ℕ) : Finset (Finset ℕ) :=
  (𝓕.filter fun F => F ∩ range m = X).image (· \ range m)

lemma mem_fibre {m : ℕ} {𝓕 : Finset (Finset ℕ)} {X U : Finset ℕ} :
    U ∈ fibre m 𝓕 X ↔ ∃ F ∈ 𝓕, F ∩ range m = X ∧ F \ range m = U := by
  simp [fibre, and_assoc]

lemma card_fibre (m : ℕ) (𝓕 : Finset (Finset ℕ)) (X : Finset ℕ) :
    #(fibre m 𝓕 X) = #(𝓕.filter fun F => F ∩ range m = X) := by
  refine card_image_of_injOn fun F hF F' hF' he => ?_
  have h1 := (mem_filter.1 hF).2
  have h2 := (mem_filter.1 hF').2
  rw [← sdiff_union_inter F (range m), he, h1, ← h2, sdiff_union_inter]

lemma fibre_sized {m k : ℕ} {𝓕 : Finset (Finset ℕ)} (h : (𝓕 : Set (Finset ℕ)).Sized k)
    (X : Finset ℕ) : (fibre m 𝓕 X : Set (Finset ℕ)).Sized (k - #X) := by
  intro U hU
  obtain ⟨F, hF, rfl, rfl⟩ := mem_fibre.1 hU
  have := card_sdiff_add_card_inter F (range m)
  rw [h hF] at this
  omega

/-- The outside parts of a shadow set with trace `Y` come from the shadows of the fibres. -/
lemma fibre_shadow_subset {m j : ℕ} {𝓕 : Finset (Finset ℕ)} {X Y : Finset ℕ}
    (hYX : Y ⊆ X) (hc : #X ≤ #Y + j) :
    ∂^[j - (#X - #Y)] (fibre m 𝓕 X) ⊆ fibre m (∂^[j] 𝓕) Y := by
  intro V hV
  obtain ⟨U, hU, h1, h2⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hV
  obtain ⟨F, hF, rfl, rfl⟩ := mem_fibre.1 hU
  have hYm : Y ⊆ range m := hYX.trans inter_subset_right
  have hVm : ∀ a ∈ V, a ∉ range m := fun a ha => (mem_sdiff.1 (h1 ha)).2
  have e1 : (Y ∪ V) ∩ range m = Y := by
    ext a
    have := @hYm a
    have := hVm a
    simp only [mem_inter, mem_union] at *
    tauto
  have e2 : (Y ∪ V) \ range m = V := by
    ext a
    have := @hYm a
    have := hVm a
    simp only [mem_sdiff, mem_union] at *
    tauto
  refine mem_fibre.2 ⟨Y ∪ V, mem_shadow_iterate_iff_exists_sdiff.2 ⟨F, hF, ?_, ?_⟩, e1, e2⟩
  · exact union_subset (hYX.trans inter_subset_left) (h1.trans sdiff_subset)
  · have h3 : F \ (Y ∪ V) = ((F ∩ range m) \ Y) ∪ ((F \ range m) \ V) := by
      ext a
      have := @hYm a
      have := hVm a
      simp only [mem_sdiff, mem_union, mem_inter] at *
      tauto
    rw [h3, card_union_of_disjoint, card_sdiff_of_subset hYX, h2]
    · have := card_le_card hYX; omega
    · refine disjoint_left.2 fun a ha hb => ?_
      exact (mem_sdiff.1 (mem_sdiff.1 hb).1).2 (mem_inter.1 (mem_sdiff.1 ha).1).2

/-! ### Every counterexample has fewer than `2C` members -/

theorem const_bound {t j w : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) {𝓕 : Finset (Finset ℕ)}
    (hsz : (𝓕 : Set (Finset ℕ)).Sized (t + w + 1)) (hs : Shifted 𝓕) (hint : TInt t 𝓕)
    (hpos : 0 < excess (R j t w) j 𝓕) :
    #𝓕 < 2 * (t + 2 * w + 2).choose (t + w + 1) := by
  classical
  obtain ⟨X₀, hX₀, hmiss⟩ := exists_miss hjt hpos
  set m := t + 2 * w + 2 with hm
  have hθ := thetaMax_nonneg w hjt
  have hsp := split_traces m 𝓕
  have hterm : ∀ U ∈ outer m 𝓕, (#(traces m 𝓕 U) + thetaMax t j w *
      excess (R j t w) j (traces m 𝓕 U)) ≤ if U = ∅ then pay t j w m else 0 := by
    intro U hU
    have hsz' := traces_sized (p := m) hsz U
    split_ifs with hUe
    · subst hUe
      rw [card_empty, Nat.sub_zero] at hsz'
      exact score_le hjt hθ le_rfl fun Z hZ => mem_powersetCard.2 ⟨traces_subset hZ, hsz' hZ⟩
    · have hU0 : 0 < #U := card_pos.2 (nonempty_iff_ne_empty.2 hUe)
      have hJ : ∀ Z ∈ traces m 𝓕 U, 1 ≤ w ∧ Hit (t + 1) (w - 1) Z := by
        intro Z hZ
        obtain ⟨Y, hY, -, hYZ⟩ := mem_traces.1 hZ
        obtain ⟨r, hr⟩ := exists_prefix (hj.trans hjt) hs hint hX₀ hY
        have h1 := pre_le_card X₀ r
        have h2 := pre_le_card Y r
        rw [hsz hX₀] at h1
        rw [hsz hY] at h2
        have h3 := pre_mono Y (by omega : r ≤ m)
        have h4 : pre Y m = #Z := by rw [← hYZ]; rfl
        have h5 : #Z = t + w + 1 - #U := hsz' hZ
        obtain ⟨hw, hh⟩ := hit_of_miss hmiss (by omega) hr
        exact ⟨hw, by rw [← hYZ]; exact (hit_trace (by omega)).2 hh⟩
      obtain ⟨X, hX, he⟩ := mem_image.1 hU
      exact gap_score (hJ _ (mem_traces.2 ⟨X, hX, he, rfl⟩)).1 hj hjt fun Z hZ => (hJ Z hZ).2
  have h1 := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq'] at h1
  have h2 := mul_le_mul_of_nonneg_left (hsp.excess_le (R j t w) j) hθ
  have h3 := mul_nonneg hθ hpos.le
  have h4 : (#𝓕 : ℝ) = ∑ U ∈ outer m 𝓕, (#(traces m 𝓕 U) : ℝ) := by exact_mod_cast hsp.card
  have h5 : (if ∅ ∈ outer m 𝓕 then pay t j w m else 0) ≤ pay t j w m := by
    split_ifs
    · exact le_rfl
    · exact pay_nonneg w m hjt
  have h6 := pay_mid w hj hjt
  have : (#𝓕 : ℝ) < 2 * m.choose (t + w + 1) := by linarith
  exact_mod_cast this

/-! ### From a counterexample to admissible integers -/

theorem admissible_of_family {t j w : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) {𝓕 : Finset (Finset ℕ)}
    (hsz : (𝓕 : Set (Finset ℕ)).Sized (t + w + 1)) (hs : Shifted 𝓕) (hint : TInt t 𝓕)
    (hpos : 0 < excess (widthRatio t j w) j 𝓕) :
    ∃ a, Admissible t j w a ∧ #𝓕 = total t w a := by
  classical
  have ht : 1 ≤ t := hj.trans hjt
  set m := t + 2 * w + 2 with hm
  have htr : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, t ≤ #(X ∩ Y ∩ range m) := fun X hX Y hY =>
    trace_inter ht hs hint hX hY (by rw [hsz hX, hsz hY]; omega)
  have hmaps : ∀ F ∈ 𝓕, F ∩ range m ∈ traceSets t w := by
    intro F hF
    refine mem_filter.2 ⟨mem_powerset.2 inter_subset_right, ?_, ?_⟩
    · have := htr F hF F hF; rwa [inter_self] at this
    · have := card_le_card (inter_subset_left (s₁ := F) (s₂ := range m))
      rwa [hsz hF] at this
  have htotal : #𝓕 = total t w fun X => #(fibre m 𝓕 X) := by
    rw [card_eq_sum_card_fiberwise (f := fun F => F ∩ range m) (t := traceSets t w) hmaps]
    exact sum_congr rfl fun X _ => (card_fibre m 𝓕 X).symm
  refine ⟨fun X => #(fibre m 𝓕 X), ⟨?_, ?_, ?_, ?_, ?_⟩, htotal⟩
  · rw [← htotal, Nat.one_le_iff_ne_zero]
    intro h0
    rw [card_eq_zero.1 h0, excess_empty] at hpos
    exact lt_irrefl _ hpos
  · rw [← htotal]
    rw [widthRatio_eq w hjt] at hpos
    exact const_bound hj hjt hsz hs hint hpos
  · intro X _ hX
    refine card_le_one.2 fun U hU V hV => ?_
    have h1 := fibre_sized hsz X hU
    have h2 := fibre_sized hsz X hV
    rw [hX, Nat.sub_self] at h1 h2
    rw [card_eq_zero.1 h1, card_eq_zero.1 h2]
  · intro X hX Y hY
    obtain ⟨-, hX⟩ := mem_filter.1 hX
    obtain ⟨-, hY⟩ := mem_filter.1 hY
    obtain ⟨U, hU⟩ := card_pos.1 hX
    obtain ⟨V, hV⟩ := card_pos.1 hY
    obtain ⟨F, hF, rfl, -⟩ := mem_fibre.1 hU
    obtain ⟨G, hG, rfl, -⟩ := mem_fibre.1 hV
    rw [← inter_inter_distrib_right]
    exact htr F hF G hG
  · rw [← htotal]
    have hle : (∑ Y ∈ (range m).powerset.filter (fun Y => #Y ≤ t + w + 1 - j),
        ((traceSets t w).filter fun X => Y ⊆ X ∧ #X ≤ #Y + j).sup fun X =>
          colexShadow (t + w + 1 - #X) (t + w + 1 - j - #Y) #(fibre m 𝓕 X)) ≤ #(∂^[j] 𝓕) := by
      have h1 : ∑ Y ∈ (range m).powerset.filter (fun Y => #Y ≤ t + w + 1 - j),
          #((∂^[j] 𝓕).filter fun S => S ∩ range m = Y) ≤ #(∂^[j] 𝓕) := by
        rw [← card_biUnion]
        · exact card_le_card (biUnion_subset.2 fun Y _ => filter_subset _ _)
        · intro Y _ Y' _ hne
          exact disjoint_left.2 fun S hS hS' =>
            hne ((mem_filter.1 hS).2.symm.trans (mem_filter.1 hS').2)
      refine (sum_le_sum fun Y hY => ?_).trans h1
      refine Finset.sup_le fun X hX => ?_
      obtain ⟨hX, hYX, hc⟩ := mem_filter.1 hX
      have hXk := (mem_filter.1 hX).2.2
      have hYk := (mem_filter.1 hY).2
      rw [← card_fibre]
      refine (colexShadow_le (fibre_sized hsz X)).trans (card_le_card ?_)
      have := card_le_card hYX
      rw [show t + w + 1 - #X - (t + w + 1 - j - #Y) = j - (#X - #Y) by omega]
      exact fibre_shadow_subset hYX hc
    have hle' : ((∑ Y ∈ (range m).powerset.filter (fun Y => #Y ≤ t + w + 1 - j),
        ((traceSets t w).filter fun X => Y ⊆ X ∧ #X ≤ #Y + j).sup fun X =>
          colexShadow (t + w + 1 - #X) (t + w + 1 - j - #Y) #(fibre m 𝓕 X) : ℕ) : ℝ) ≤
        #(∂^[j] 𝓕) := by exact_mod_cast hle
    unfold excess at hpos
    linarith

/-! ### From admissible integers to a counterexample -/

/-- The segments moved behind `[m]`. -/
def movedSeg (m u a : ℕ) : Finset (Finset ℕ) :=
  (colexSeg u a).map (mapEmbedding (addLeftEmbedding m)).toEmbedding

lemma mem_movedSeg {m u a : ℕ} {U : Finset ℕ} (h : U ∈ movedSeg m u a) :
    U ⊆ Ico m (m + (u + a)) ∧ #U = u := by
  obtain ⟨V, hV, rfl⟩ := mem_map.1 h
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 (colexSeg_subset u a hV)
  refine ⟨fun x hx => ?_, by simpa using h2⟩
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  have := mem_range.1 (h1 hy)
  simp only [addLeftEmbedding_apply, mem_Ico]
  omega

/-- The family realizing the integers `a_X`. -/
def realize (t w : ℕ) (a : Finset ℕ → ℕ) : Finset (Finset ℕ) :=
  (traceSets t w).biUnion fun X =>
    (movedSeg (t + 2 * w + 2) (t + w + 1 - #X) (a X)).image (X ∪ ·)

lemma mem_realize {t w : ℕ} {a : Finset ℕ → ℕ} {F : Finset ℕ} : F ∈ realize t w a ↔
    ∃ X ∈ traceSets t w, ∃ U ∈ movedSeg (t + 2 * w + 2) (t + w + 1 - #X) (a X), X ∪ U = F := by
  simp [realize]

lemma traceSets_subset {t w : ℕ} {X : Finset ℕ} (h : X ∈ traceSets t w) :
    X ⊆ range (t + 2 * w + 2) := mem_powerset.1 (mem_filter.1 h).1

lemma colexShadow_nonempty {t j w : ℕ} {a : Finset ℕ → ℕ} (h : Admissible t j w a)
    {X : Finset ℕ} (hX : X ∈ traceSets t w) :
    Colex.IsInitSeg (colexSeg (t + w + 1 - #X) (a X)) (t + w + 1 - #X) ∧
      #(colexSeg (t + w + 1 - #X) (a X)) = a X := by
  apply colexSeg_spec
  have := (mem_filter.1 hX).2.2
  by_cases hc : #X = t + w + 1
  · exact Or.inr (h.full X hX hc)
  · left; omega

theorem family_of_admissible {t j w n : ℕ} (hjt : j ≤ t) {a : Finset ℕ → ℕ}
    (h : Admissible t j w a)
    (hn : t + 2 * w + 2 + (t + w + 1) + 2 * (t + 2 * w + 2).choose (t + w + 1) ≤ n) :
    total t w a ≤ maxBad t j w (t + w + 1) n := by
  classical
  set m := t + 2 * w + 2 with hm
  set 𝓕 := realize t w a with hF
  have hale : ∀ X ∈ traceSets t w, a X ≤ total t w a := fun X hX =>
    single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hX
  have hcard : #𝓕 = total t w a := by
    rw [hF, realize, card_biUnion]
    · refine sum_congr rfl fun X hX => ?_
      rw [card_image_of_injOn, movedSeg, card_map, (colexShadow_nonempty h hX).2]
      intro U hU V hV he
      simp only at he
      have e1 := (union_inter_range (traceSets_subset hX) (mem_movedSeg hU).1).2
      have e2 := (union_inter_range (traceSets_subset hX) (mem_movedSeg hV).1).2
      rw [← e1, he, e2]
    · intro X hX Y hY hne
      refine disjoint_left.2 fun F hF hF' => hne ?_
      obtain ⟨U, hU, rfl⟩ := mem_image.1 hF
      obtain ⟨V, hV, he⟩ := mem_image.1 hF'
      have e1 := (union_inter_range (traceSets_subset hX) (mem_movedSeg hU).1).1
      have e2 := (union_inter_range (traceSets_subset hY) (mem_movedSeg hV).1).1
      rw [← e1, ← he, e2]
  have hsub : 𝓕 ⊆ powersetCard (t + w + 1) (range n) := by
    intro F hF
    obtain ⟨X, hX, U, hU, rfl⟩ := mem_realize.1 hF
    obtain ⟨h1, h2⟩ := mem_movedSeg hU
    have h3 := traceSets_subset hX
    have h4 := (mem_filter.1 hX).2.2
    have h5 := hale X hX
    have h6 : total t w a < 2 * m.choose (t + w + 1) := h.lt
    refine mem_powersetCard.2 ⟨union_subset (h3.trans (range_mono (by omega))) fun x hx => ?_, ?_⟩
    · have := mem_Ico.1 (h1 hx); exact mem_range.2 (by omega)
    · rw [card_union_of_disjoint, h2]
      · omega
      · refine disjoint_left.2 fun x hx hx' => ?_
        have := mem_range.1 (h3 hx); have := mem_Ico.1 (h1 hx'); omega
  have hint : TInt t 𝓕 := by
    intro F hF G hG
    obtain ⟨X, hX, U, hU, rfl⟩ := mem_realize.1 hF
    obtain ⟨Y, hY, V, hV, rfl⟩ := mem_realize.1 hG
    have hp : ∀ X ∈ traceSets t w, ∀ U ∈ movedSeg m (t + w + 1 - #X) (a X), 0 < a X := by
      intro X hX U hU
      rw [← (colexShadow_nonempty h hX).2]
      obtain ⟨V, hV, -⟩ := mem_map.1 hU
      exact card_pos.2 ⟨V, hV⟩
    refine (h.int X (mem_filter.2 ⟨hX, hp X hX U hU⟩) Y (mem_filter.2 ⟨hY, hp Y hY V hV⟩)).trans ?_
    exact card_le_card (inter_subset_inter subset_union_left subset_union_left)
  have hshadow : #(∂^[j] 𝓕) ≤
      ∑ Y ∈ (range m).powerset.filter (fun Y => #Y ≤ t + w + 1 - j),
        ((traceSets t w).filter fun X => Y ⊆ X ∧ #X ≤ #Y + j).sup fun X =>
          colexShadow (t + w + 1 - #X) (t + w + 1 - j - #Y) (a X) := by
    have hmaps : ∀ S ∈ ∂^[j] 𝓕,
        S ∩ range m ∈ (range m).powerset.filter fun Y => #Y ≤ t + w + 1 - j := by
      intro S hS
      refine mem_filter.2 ⟨mem_powerset.2 inter_subset_right, ?_⟩
      have h1 := (sized_of_subset hsub).shadow_iterate (k := j) hS
      rw [← h1]; exact card_le_card inter_subset_left
    rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ range m) hmaps]
    refine sum_le_sum fun Y hY => ?_
    have hYk := (mem_filter.1 hY).2
    rw [← card_fibre]
    set I := (traceSets t w).filter fun X => Y ⊆ X ∧ #X ≤ #Y + j with hI
    set D : Finset ℕ → Finset (Finset ℕ) := fun X =>
      ∂^[t + w + 1 - #X - (t + w + 1 - j - #Y)] (colexSeg (t + w + 1 - #X) (a X)) with hD
    have hinc : fibre m (∂^[j] 𝓕) Y ⊆
        (I.biUnion D).map (mapEmbedding (addLeftEmbedding m)).toEmbedding := by
      intro V hV
      obtain ⟨S, hS, hSY, hSV⟩ := mem_fibre.1 hV
      obtain ⟨F, hF, h1, h2⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS
      obtain ⟨X, hX, U, hU, rfl⟩ := mem_realize.1 hF
      obtain ⟨e1, e2⟩ := union_inter_range (traceSets_subset hX) (mem_movedSeg hU).1
      have hYX : Y ⊆ X := by
        rw [← hSY, ← e1]; exact inter_subset_inter_right h1
      have hVU : V ⊆ U := by
        rw [← hSV, ← e2]; exact sdiff_subset_sdiff h1 (Subset.refl _)
      have hS' : S = Y ∪ V := by
        rw [← hSY, ← hSV, union_comm, sdiff_union_inter]
      have hXU : Disjoint X U := by
        refine disjoint_left.2 fun x hx hx' => ?_
        have := mem_range.1 (traceSets_subset hX hx)
        have := mem_Ico.1 ((mem_movedSeg hU).1 hx'); omega
      have hsplit : (X ∪ U) \ S = (X \ Y) ∪ (U \ V) := by
        rw [hS']; exact union_sdiff_union hYX hVU hXU
      have hcount : #X - #Y + #(U \ V) = j := by
        rw [← h2, hsplit, card_union_of_disjoint, card_sdiff_of_subset hYX]
        exact disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hXU)
      have hYXc := card_le_card hYX
      have hXk := (mem_filter.1 hX).2.2
      have hV1 : V ∈ ∂^[t + w + 1 - #X - (t + w + 1 - j - #Y)]
          (movedSeg m (t + w + 1 - #X) (a X)) := by
        refine mem_shadow_iterate_iff_exists_sdiff.2 ⟨U, hU, hVU, ?_⟩
        omega
      rw [movedSeg, shadow_iterate_map] at hV1
      obtain ⟨V', hV', he⟩ := mem_map.1 hV1
      refine mem_map.2 ⟨V', mem_biUnion.2 ⟨X, mem_filter.2 ⟨hX, hYX, by omega⟩, hV'⟩, he⟩
    refine (card_le_card hinc).trans ?_
    rw [card_map]
    refine card_biUnion_chain I D fun X hX X' hX' => ?_
    have hi : ∀ X ∈ I, Colex.IsInitSeg (D X) (t + w + 1 - j - #Y) := by
      intro X hX
      obtain ⟨hX, hYX, hc⟩ := mem_filter.1 hX
      have h1 := shadow_initSeg (colexShadow_nonempty h hX).1 (colexSeg_subset _ _)
        (t + w + 1 - #X - (t + w + 1 - j - #Y))
      have hXk := (mem_filter.1 hX).2.2
      have := card_le_card hYX
      rwa [show t + w + 1 - #X - (t + w + 1 - #X - (t + w + 1 - j - #Y)) =
        t + w + 1 - j - #Y by omega] at h1
    exact (hi X hX).total (hi X' hX')
  rw [← hcard]
  refine le_maxBad hsub hint ?_
  have h1 := h.shadow
  have h2 : (#(∂^[j] 𝓕) : ℝ) ≤ _ := Nat.cast_le.2 hshadow
  unfold excess
  rw [hcard]
  linarith

/-! ### Theorem 2 -/

lemma choose_le_maxBad {t j w n : ℕ} (hj : 1 ≤ j) (hjt : j < t) (hn : t + 2 * w + 2 ≤ n) :
    (t + 2 * w + 2).choose (t + w + 1) ≤ maxBad t j w (t + w + 1) n := by
  have := le_maxBad (k := t + w + 1) (n := n)
    (powersetCard_mono (range_mono hn)) (full_tInt t w) (full_excess w hj hjt)
  rwa [card_powersetCard, card_range] at this

/-- For large `n` the maximum `M(n)` is the largest total of an admissible choice. -/
theorem maxBad_isGreatest {t j w n : ℕ} (hj : 1 ≤ j) (hjt : j < t)
    (hn : t + 2 * w + 2 + (t + w + 1) + 2 * (t + 2 * w + 2).choose (t + w + 1) ≤ n) :
    IsGreatest {N | ∃ a, Admissible t j w a ∧ N = total t w a} (maxBad t j w (t + w + 1) n) := by
  constructor
  · have hC : 0 < (t + 2 * w + 2).choose (t + w + 1) := Nat.choose_pos (by omega)
    have h1 := choose_le_maxBad (n := n) (w := w) hj hjt (by omega)
    rcases maxBad_spec_shifted t j w (t + w + 1) n with h | ⟨𝓕, hF, hs, hint, hpos, he⟩
    · omega
    · obtain ⟨a, ha, h2⟩ := admissible_of_family hj hjt.le (sized_of_subset hF) hs hint hpos
      exact ⟨a, ha, he.symm.trans h2⟩
  · rintro N ⟨a, ha, rfl⟩
    exact family_of_admissible hjt.le ha hn

theorem constantThreshold_eq {t j w n : ℕ} (hj : 1 ≤ j) (hjt : j < t)
    (hn : t + 2 * w + 2 + (t + w + 1) + 2 * (t + 2 * w + 2).choose (t + w + 1) ≤ n) :
    maxBad t j w (t + w + 1) n = constantThreshold t j w :=
  (maxBad_isGreatest hj hjt hn).csSup_eq.symm

lemma constantThreshold_isGreatest {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) :
    IsGreatest {N | ∃ a, Admissible t j w a ∧ N = total t w a} (constantThreshold t j w) := by
  have h := maxBad_isGreatest (w := w) hj hjt le_rfl
  rwa [constantThreshold_eq hj hjt le_rfl] at h

/-- `C ≤ K₀ < 2C`. -/
theorem constantThreshold_bounds {t j : ℕ} (w : ℕ) (hj : 1 ≤ j) (hjt : j < t) :
    (t + 2 * w + 2).choose (t + w + 1) ≤ constantThreshold t j w ∧
      constantThreshold t j w < 2 * (t + 2 * w + 2).choose (t + w + 1) := by
  constructor
  · rw [← constantThreshold_eq (w := w) hj hjt le_rfl]
    exact choose_le_maxBad hj hjt (by omega)
  · obtain ⟨a, ha, h⟩ := (constantThreshold_isGreatest w hj hjt).1
    rw [h]; exact ha.lt

end IntersectingShadowThreshold
