import StarRounding

/-! # Applying the rounded rank-one bound inside every link -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {P : Finset A}
    {r i j t : ℕ}

/-- Removing P from each edge through P leaves the link on the remaining vertices. -/
def linkFamily (E : Finset (Finset A)) (P : Finset A) : Finset (Finset A) :=
  (E.filter (P ⊆ ·)).image (· \ P)

theorem linkFamily_card (E : Finset (Finset A)) (P : Finset A) :
    (linkFamily E P).card = linkDegree E P := by
  apply card_image_of_injOn
  intro F hf G hg eq
  exact (sdiff_union_of_subset (mem_filter.mp hf).2).symm.trans
    ((congrArg (fun X => X ∪ P) eq).trans (sdiff_union_of_subset (mem_filter.mp hg).2))

/-- Each j-set in a link either has no extensions or is disjoint from P.
In the latter case its support is contained in the support at their union. -/
theorem ShortLinks.in_link (cap : ShortLinks E (i+j) t) (hp : P.card = i) :
    ShortLinks (linkFamily E P) j t := by
  intro Q hq
  rcases ((linkFamily E P).filter (Q ⊆ ·)).eq_empty_or_nonempty with empty | ⟨X, hx⟩
  · simp [empty]
  obtain ⟨hx, qx⟩ := mem_filter.mp hx
  obtain ⟨F, _, rfl⟩ := mem_image.mp hx
  have dis : Disjoint P Q :=
    disjoint_left.mpr fun _ hv hq => (mem_sdiff.mp (qx hq)).2 hv
  have size : (P ∪ Q).card = i+j := by rw [card_union_of_disjoint dis, hp, hq]
  refine le_trans (card_le_card ?_) (cap (P ∪ Q) size)
  intro v hv
  obtain ⟨mem, out⟩ := mem_sdiff.mp hv
  obtain ⟨Y, hy, vy⟩ := mem_biUnion.mp mem
  obtain ⟨hy, qy⟩ := mem_filter.mp hy
  obtain ⟨G, hg, rfl⟩ := mem_image.mp hy
  obtain ⟨eg, pg⟩ := mem_filter.mp hg
  obtain ⟨vg, vp⟩ := mem_sdiff.mp vy
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨G, mem_filter.mpr
    ⟨eg, union_subset pg (qy.trans sdiff_subset)⟩, vg⟩,
    fun h => (mem_union.mp h).elim vp out⟩

/-- The incidence count only requires that V contain every edge. -/
theorem sum_linkDegree_on (u : Uniform E r) (i : ℕ) (V : Finset A)
    (sub : ∀ e ∈ E, e ⊆ V) :
    (∑ P ∈ powersetCard i V, linkDegree E P) = E.card * r.choose i := by
  have count (F : Finset A) (hf : F ∈ E) :
      ((powersetCard i V).filter (· ⊆ F)).card = r.choose i := by
    have eq : (powersetCard i V).filter (· ⊆ F) = powersetCard i F := by
      ext P
      rw [mem_filter, mem_powersetCard, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (sub F hf), h.2⟩, h.1⟩⟩
    rw [eq, card_powersetCard, u F hf]
  rw [← sum_const_nat count]
  simp only [linkDegree, card_filter]
  exact sum_comm

theorem ShortLinks.rounded_degree (cap : ShortLinks E (i+1) t) (u : Uniform E r)
    (gap : i+3 ≤ r) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V) (pv : P ⊆ V) (hp : P.card = i) :
    linkDegree E P ≤ rounded (V.card-i) (t+1) (r-i) := by
  have uniform : Uniform (linkFamily E P) (r-i) := by
    intro X hx
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hx
    obtain ⟨ef, pf⟩ := mem_filter.mp hf
    rw [card_sdiff_of_subset pf, u F ef, hp]
  have inside : ∀ X ∈ linkFamily E P, X ⊆ V \ P := by
    intro X hx
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hx
    exact sdiff_subset_sdiff (sub F (mem_filter.mp hf).1) (Subset.refl _)
  have bound := (cap.in_link hp).rank_one uniform (by omega) (V \ P) inside
  rwa [linkFamily_card, card_sdiff_of_subset pv, hp] at bound

/-- Count incidences between host edges and their i-subsets after bounding
each residual link by the rounded rank-one estimate. -/
theorem ShortLinks.rounded_on (cap : ShortLinks E (i+1) t) (u : Uniform E r)
    (gap : i+3 ≤ r) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V) :
    E.card * r.choose i ≤ V.card.choose i * rounded (V.card-i) (t+1) (r-i) := by
  rw [← sum_linkDegree_on u i V sub]
  refine (sum_le_card_nsmul _ _ _ fun P hp => cap.rounded_degree u gap V sub
    (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hp).2).trans ?_
  simp

theorem ShortLinks.rounded_bound [Fintype A] (cap : ShortLinks E (i+1) t)
    (u : Uniform E r) (gap : i+3 ≤ r) :
    E.card * r.choose i ≤ (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) := by
  simpa using cap.rounded_on u gap univ (fun _ _ => subset_univ _)

end Stars
