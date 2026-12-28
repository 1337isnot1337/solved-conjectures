import Conjectures.IntersectingShadowThreshold.Width

/-!
# Intersecting shadow thresholds: splitting a family into sections

Two splittings are used: by the part of a member outside a prefix `[p]`, and by its last `s`
elements. In both cases sizes add up and the shadows of the sections embed disjointly.
-/

namespace IntersectingShadowThreshold

open Finset
open scoped FinsetFamily

/-- The difference `D(𝒜) = g |𝒜| - |∂^j 𝒜|` of (1). -/
noncomputable def excess (g : ℝ) (j : ℕ) (𝒜 : Finset (Finset ℕ)) : ℝ := g * #𝒜 - #(∂^[j] 𝒜)

@[simp] lemma excess_empty (g : ℝ) (j : ℕ) : excess g j ∅ = 0 := by simp [excess]

/-- `𝒜` is the disjoint union of the families `{Z ∪ T : Z ∈ 𝒞 T}` for `T ∈ I`, and the same
decomposition is unique for subsets of the sets `Z`. -/
structure Split (𝒜 I : Finset (Finset ℕ)) (𝒞 : Finset ℕ → Finset (Finset ℕ)) : Prop where
  disj : ∀ T ∈ I, ∀ Z ∈ 𝒞 T, Disjoint Z T
  mem : ∀ T ∈ I, ∀ Z ∈ 𝒞 T, Z ∪ T ∈ 𝒜
  surj : ∀ X ∈ 𝒜, ∃ T ∈ I, ∃ Z ∈ 𝒞 T, Z ∪ T = X
  inj : ∀ T ∈ I, ∀ T' ∈ I, ∀ Z ∈ 𝒞 T, ∀ Z' ∈ 𝒞 T', ∀ S ⊆ Z, ∀ S' ⊆ Z', S ∪ T = S' ∪ T' → T = T'

namespace Split

variable {𝒜 I : Finset (Finset ℕ)} {𝒞 : Finset ℕ → Finset (Finset ℕ)}

lemma sum_shadow (h : Split 𝒜 I 𝒞) (j : ℕ) : ∑ T ∈ I, #(∂^[j] (𝒞 T)) ≤ #(∂^[j] 𝒜) := by
  have hc : ∀ T ∈ I, #(∂^[j] (𝒞 T)) = #((∂^[j] (𝒞 T)).image (· ∪ T)) := by
    intro T hT
    rw [card_image_of_injOn]
    intro S hS S' hS' he
    obtain ⟨Z, hZ, h1, -⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS
    obtain ⟨Z', hZ', h1', -⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS'
    have d1 := disjoint_of_subset_left h1 (h.disj T hT Z hZ)
    have d2 := disjoint_of_subset_left h1' (h.disj T hT Z' hZ')
    simp only at he
    rw [← union_sdiff_cancel_right d1, he, union_sdiff_cancel_right d2]
  rw [sum_congr rfl hc, ← card_biUnion]
  · apply card_le_card
    intro Y hY
    obtain ⟨T, hT, hY⟩ := mem_biUnion.1 hY
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hY
    obtain ⟨Z, hZ, h1, h2⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS
    refine mem_shadow_iterate_iff_exists_sdiff.2
      ⟨Z ∪ T, h.mem T hT Z hZ, union_subset_union_left h1, ?_⟩
    rw [← h2]; congr 1
    have := h.disj T hT Z hZ
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 (subset_union_right (s₁ := S)),
      union_empty, sdiff_union_distrib, inter_eq_left]
    intro a ha
    exact mem_sdiff.2 ⟨(mem_sdiff.1 ha).1, disjoint_left.1 this (mem_sdiff.1 ha).1⟩
  · intro T hT T' hT' hne
    refine disjoint_left.2 fun Y hY hY' => hne ?_
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hY
    obtain ⟨S', hS', he⟩ := mem_image.1 hY'
    obtain ⟨Z, hZ, h1, -⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS
    obtain ⟨Z', hZ', h1', -⟩ := mem_shadow_iterate_iff_exists_sdiff.1 hS'
    exact h.inj T hT T' hT' Z hZ Z' hZ' S h1 S' h1' he.symm

lemma card (h : Split 𝒜 I 𝒞) : #𝒜 = ∑ T ∈ I, #(𝒞 T) := by
  refine le_antisymm ?_ (by simpa using h.sum_shadow 0)
  have : 𝒜 ⊆ I.biUnion fun T => (𝒞 T).image (· ∪ T) := by
    intro X hX
    obtain ⟨T, hT, Z, hZ, he⟩ := h.surj X hX
    exact mem_biUnion.2 ⟨T, hT, mem_image.2 ⟨Z, hZ, he⟩⟩
  exact (card_le_card this).trans (card_biUnion_le.trans (sum_le_sum fun T _ => card_image_le))

lemma excess_le (h : Split 𝒜 I 𝒞) (g : ℝ) (j : ℕ) :
    excess g j 𝒜 ≤ ∑ T ∈ I, excess g j (𝒞 T) := by
  have h1 : (∑ T ∈ I, (#(∂^[j] (𝒞 T)) : ℝ)) ≤ #(∂^[j] 𝒜) := by exact_mod_cast h.sum_shadow j
  have h2 : (#𝒜 : ℝ) = ∑ T ∈ I, (#(𝒞 T) : ℝ) := by exact_mod_cast h.card
  unfold excess
  rw [sum_sub_distrib, ← mul_sum, ← h2]
  linarith

end Split

/-! ### Traces on a prefix -/

/-- The traces on `[p]` of the members whose part outside `[p]` is `U`. -/
def traces (p : ℕ) (𝒜 : Finset (Finset ℕ)) (U : Finset ℕ) : Finset (Finset ℕ) :=
  (𝒜.filter fun X => X \ range p = U).image (· ∩ range p)

/-- The parts outside `[p]`. -/
def outer (p : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) := 𝒜.image (· \ range p)

lemma mem_traces {p : ℕ} {𝒜 : Finset (Finset ℕ)} {U Z : Finset ℕ} :
    Z ∈ traces p 𝒜 U ↔ ∃ X ∈ 𝒜, X \ range p = U ∧ X ∩ range p = Z := by
  simp [traces, and_assoc]

lemma split_traces (p : ℕ) (𝒜 : Finset (Finset ℕ)) : Split 𝒜 (outer p 𝒜) (traces p 𝒜) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro T - Z hZ
    obtain ⟨X, -, rfl, rfl⟩ := mem_traces.1 hZ
    exact (disjoint_sdiff_inter X (range p)).symm
  · rintro T - Z hZ
    obtain ⟨X, hX, rfl, rfl⟩ := mem_traces.1 hZ
    rwa [union_comm, sdiff_union_inter]
  · intro X hX
    exact ⟨_, mem_image_of_mem _ hX, _, mem_traces.2 ⟨X, hX, rfl, rfl⟩,
      by rw [union_comm, sdiff_union_inter]⟩
  · rintro T - T' - Z hZ Z' hZ' S hS S' hS' he
    obtain ⟨X, -, rfl, rfl⟩ := mem_traces.1 hZ
    obtain ⟨X', -, rfl, rfl⟩ := mem_traces.1 hZ'
    ext a
    have h1 := @hS a
    have h2 := @hS' a
    have h3 := congrArg (a ∈ ·) he
    simp only [mem_union, mem_inter, mem_sdiff, eq_iff_iff] at *
    grind

lemma traces_subset {p : ℕ} {𝒜 : Finset (Finset ℕ)} {U Z : Finset ℕ} (h : Z ∈ traces p 𝒜 U) :
    Z ⊆ range p := by
  obtain ⟨X, -, -, rfl⟩ := mem_traces.1 h
  exact inter_subset_right

lemma traces_sized {p a : ℕ} {𝒜 : Finset (Finset ℕ)} (h : (𝒜 : Set (Finset ℕ)).Sized a)
    (U : Finset ℕ) : (traces p 𝒜 U : Set (Finset ℕ)).Sized (a - #U) := by
  intro Z hZ
  obtain ⟨X, hX, rfl, rfl⟩ := mem_traces.1 hZ
  have := card_sdiff_add_card_inter X (range p)
  rw [h hX] at this
  omega

/-! ### Last elements -/

/-- The sets `Z` lying entirely below `T` with `Z ∪ T ∈ 𝒜`. -/
def section_ (𝒜 : Finset (Finset ℕ)) (T : Finset ℕ) : Finset (Finset ℕ) :=
  (𝒜.filter fun X => T ⊆ X ∧ ∀ x ∈ X \ T, ∀ y ∈ T, x < y).image (· \ T)

lemma mem_section {𝒜 : Finset (Finset ℕ)} {T Z : Finset ℕ} :
    Z ∈ section_ 𝒜 T ↔ Z ∪ T ∈ 𝒜 ∧ ∀ x ∈ Z, ∀ y ∈ T, x < y := by
  simp only [section_, mem_image, mem_filter]
  constructor
  · rintro ⟨X, ⟨hX, h1, h2⟩, rfl⟩
    exact ⟨by rwa [sdiff_union_of_subset h1], h2⟩
  · rintro ⟨h1, h2⟩
    have hd : Disjoint Z T := disjoint_left.2 fun a ha hb => lt_irrefl _ (h2 a ha a hb)
    have : (Z ∪ T) \ T = Z := union_sdiff_cancel_right hd
    exact ⟨Z ∪ T, ⟨h1, subset_union_right, by rwa [this]⟩, this⟩

lemma section_sized {𝒜 : Finset (Finset ℕ)} {d s : ℕ} (h : (𝒜 : Set (Finset ℕ)).Sized (d + s))
    {T : Finset ℕ} (hT : #T = s) : (section_ 𝒜 T : Set (Finset ℕ)).Sized d := by
  intro Z hZ
  obtain ⟨h1, h2⟩ := mem_section.1 hZ
  have hd : Disjoint Z T := disjoint_left.2 fun a ha hb => lt_irrefl _ (h2 a ha a hb)
  have := h h1
  rw [card_union_of_disjoint hd] at this
  omega

/-- Every set of size `d + s` splits into a lower part of size `d` and its last `s` elements. -/
lemma exists_tail (d s : ℕ) : ∀ X : Finset ℕ, #X = d + s →
    ∃ T ⊆ X, #T = s ∧ ∀ x ∈ X \ T, ∀ y ∈ T, x < y := by
  induction s with
  | zero => intro X _; exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ s ih =>
    intro X hX
    have hne : X.Nonempty := card_pos.1 (by omega)
    set M := X.max' hne
    have hM : M ∈ X := max'_mem _ _
    obtain ⟨T, h1, h2, h3⟩ := ih (X.erase M) (by rw [card_erase_of_mem hM, hX]; omega)
    have hMT : M ∉ T := fun h => by simpa using h1 h
    refine ⟨insert M T, insert_subset hM (h1.trans (erase_subset _ _)), by
      rw [card_insert_of_notMem hMT, h2], ?_⟩
    intro x hx y hy
    rw [mem_sdiff, mem_insert, not_or] at hx
    rcases mem_insert.1 hy with rfl | hy
    · exact lt_of_le_of_ne (le_max' _ _ hx.1) hx.2.1
    · exact h3 x (mem_sdiff.2 ⟨mem_erase.2 ⟨hx.2.1, hx.1⟩, hx.2.2⟩) y hy

lemma tail_unique {S S' T T' : Finset ℕ} (hc : #T = #T') (h : ∀ x ∈ S, ∀ y ∈ T, x < y)
    (h' : ∀ x ∈ S', ∀ y ∈ T', x < y) (he : S ∪ T = S' ∪ T') : T = T' := by
  by_contra hne
  have h1 : ¬ T ⊆ T' := fun hs => hne (eq_of_subset_of_card_le hs hc.ge)
  have h2 : ¬ T' ⊆ T := fun hs => hne (eq_of_subset_of_card_le hs hc.le).symm
  obtain ⟨a, ha, ha'⟩ := not_subset.1 h1
  obtain ⟨b, hb, hb'⟩ := not_subset.1 h2
  have ha2 : a ∈ S' := by
    have : a ∈ S' ∪ T' := he ▸ mem_union_right _ ha
    exact (mem_union.1 this).resolve_right ha'
  have hb2 : b ∈ S := by
    have : b ∈ S ∪ T := he ▸ mem_union_right _ hb
    exact (mem_union.1 this).resolve_right hb'
  exact lt_asymm (h b hb2 a ha) (h' a ha2 b hb)

lemma split_section {𝒜 : Finset (Finset ℕ)} {d s n : ℕ}
    (h : (𝒜 : Set (Finset ℕ)).Sized (d + s)) (hn : ∀ X ∈ 𝒜, X ⊆ range n) :
    Split 𝒜 (powersetCard s (range n)) (section_ 𝒜) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T _ Z hZ
    exact disjoint_left.2 fun a ha hb => lt_irrefl _ ((mem_section.1 hZ).2 a ha a hb)
  · intro T _ Z hZ; exact (mem_section.1 hZ).1
  · intro X hX
    obtain ⟨T, h1, h2, h3⟩ := exists_tail d s X (h hX)
    refine ⟨T, mem_powersetCard.2 ⟨h1.trans (hn X hX), h2⟩, X \ T, mem_section.2 ⟨?_, h3⟩, ?_⟩
    · rwa [sdiff_union_of_subset h1]
    · exact sdiff_union_of_subset h1
  · intro T hT T' hT' Z hZ Z' hZ' S hS S' hS' he
    refine tail_unique ?_ (fun x hx => (mem_section.1 hZ).2 x (hS hx))
      (fun x hx => (mem_section.1 hZ').2 x (hS' hx)) he
    rw [(mem_powersetCard.1 hT).2, (mem_powersetCard.1 hT').2]

/-! ### The gap (7) -/

/-- Families all of whose members hit `(t + 1, w - 1)` have shadow ratio at least
`γ (w + j) / w`. -/
lemma gap_ratio {t j w : ℕ} (hw : 1 ≤ w) (hjt : j ≤ t) {ℬ : Finset (Finset ℕ)}
    (hit : ∀ X ∈ ℬ, Hit (t + 1) (w - 1) X) :
    R j t w * (w + j) * #ℬ ≤ w * #(∂^[j] ℬ) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have h1 := width_le (j := j) (by omega : j ≤ t + 1) hit
  have h2 := R_gap j t v
  rw [Nat.add_sub_cancel] at h1
  push_cast
  rw [← h2]
  have : (0 : ℝ) ≤ v + 1 := by positivity
  nlinarith

/-- The weight `θ = w / (γ j)`, the upper bound in (12). -/
noncomputable def thetaMax (t j w : ℕ) : ℝ := w / (R j t w * j)

lemma thetaMax_nonneg {t j : ℕ} (w : ℕ) (hjt : j ≤ t) : 0 ≤ thetaMax t j w := by
  have := R_pos (v := w) hjt
  unfold thetaMax; positivity

/-- With `θ = w / (γ j)` such a family has nonpositive score. -/
lemma gap_score {t j w : ℕ} (hw : 1 ≤ w) (hj : 1 ≤ j) (hjt : j ≤ t) {ℬ : Finset (Finset ℕ)}
    (hit : ∀ X ∈ ℬ, Hit (t + 1) (w - 1) X) :
    #ℬ + thetaMax t j w * excess (R j t w) j ℬ ≤ 0 := by
  have h := gap_ratio hw hjt hit
  have hR := R_pos (v := w) hjt
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have : thetaMax t j w * excess (R j t w) j ℬ =
      (w * excess (R j t w) j ℬ) / (R j t w * j) := by unfold thetaMax; ring
  rw [this, ← le_neg_iff_add_nonpos_left, div_le_iff₀ (by positivity)]
  unfold excess
  nlinarith

lemma gap_excess_neg {t j w : ℕ} (hw : 1 ≤ w) (hj : 1 ≤ j) (hjt : j ≤ t)
    {ℬ : Finset (Finset ℕ)} (hne : ℬ.Nonempty) (hit : ∀ X ∈ ℬ, Hit (t + 1) (w - 1) X) :
    excess (R j t w) j ℬ < 0 := by
  have h := gap_score hw hj hjt hit
  have h2 := thetaMax_nonneg w hjt
  have h3 : (0 : ℝ) < #ℬ := by exact_mod_cast hne.card_pos
  by_contra hn
  have := mul_nonneg h2 (not_lt.1 hn)
  linarith

/-- A family of positive difference has a member missing `(t, w)`. -/
lemma exists_miss {t j w : ℕ} (hjt : j ≤ t) {𝒜 : Finset (Finset ℕ)}
    (h : 0 < excess (R j t w) j 𝒜) : ∃ X ∈ 𝒜, ¬ Hit t w X := by
  by_contra hn
  push Not at hn
  have := width_le hjt hn
  unfold excess at h
  linarith

end IntersectingShadowThreshold
