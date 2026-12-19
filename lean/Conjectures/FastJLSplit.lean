import Conjectures.FastJLWiring

/-! Greedy assignment of the selected wires to their incident gates. -/
namespace FastJL
open Finset Equiv
open scoped Classical
noncomputable section

variable {I J : Type} {g h : I → J} {s : Finset I} {r : ℕ}

def Split (g h : I → J) (s : Finset I) :=
  ∃ l t : Finset I, Disjoint l t ∧ l ∪ t = s ∧ Thin g l ∧ Thin h t

def Low (g : I → J) (s : Finset I) := ∃ i ∈ s, (fiber g s (g i)).card ≤ 8

theorem Split.symm (hs : Split g h s) : Split h g s := by
  obtain ⟨l,t,hd,he,hl,ht⟩ := hs
  exact ⟨t,l,hd.symm,(union_comm _ _).trans he,ht,hl⟩

theorem low_of_card (h₁ : s.card < 8*(s.image g).card) : Low g s := by
  by_contra! hn
  have hh (j : J) (hj : j ∈ s.image g) : 8 ≤ (fiber g s j).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact le_of_not_gt fun ht => hn ⟨i,hi,ht.le⟩
  have h₂ : s.card = ∑ j ∈ s.image g, (fiber g s j).card :=
    card_eq_sum_card_fiberwise fun _ hi => mem_image_of_mem _ hi
  have he := sum_le_sum hh
  rw [sum_const,smul_eq_mul,mul_comm] at he
  exact h₁.not_ge (he.trans_eq h₂.symm)

theorem Split.grow {i : I} (hi : i ∈ s) (hd : (fiber g s (g i)).card ≤ 8)
    (ht : Split g h (s.erase i)) : Split g h s := by
  obtain ⟨l,t,h₁,h₂,hl,hr⟩ := ht
  have h₃ : insert i l ∪ t = s := by rw [insert_union,h₂,insert_erase hi]
  have hn : i ∉ t := fun h => notMem_erase i s (h₂ ▸ mem_union_right l h)
  refine ⟨insert i l,t,disjoint_insert_left.mpr ⟨hn,h₁⟩,h₃,?_,hr⟩
  intro j
  by_cases hj : g i = j
  · subst j
    have ht' : insert i l ⊆ s := h₃ ▸ subset_union_left
    exact (card_le_card (filter_subset_filter _ ht')).trans hd
  refine (card_le_card ?_).trans (hl j)
  intro a ha
  obtain ⟨he,he'⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨(mem_insert.mp he).resolve_left (by rintro rfl; contradiction),he'⟩

theorem split_low (h₁ : ∀ t : Finset I, t.card ≤ r → t.Nonempty → Low g t ∨ Low h t)
    (hs : s.card ≤ r) : Split g h s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with rfl|hne
    · exact ⟨∅,∅,by simp,by simp,fun j => by simp [fiber],fun j => by simp [fiber]⟩
    have he (i : I) (hi : i ∈ s) : Split g h (s.erase i) :=
      ih _ (erase_ssubset hi) ((card_le_card (erase_subset _ _)).trans hs)
    rcases h₁ s hs hne with ⟨i,hi,hf⟩|⟨i,hi,hf⟩
    · exact Split.grow hi hf (he i hi)
    exact (Split.grow hi hf (he i hi).symm).symm

variable [Fintype I] [Fintype J]

theorem split_wires {e : Perm I} (he : ∀ u, 0 < u → u ≤ r → OpenGates g u e)
    (hs : s.card ≤ r) : Split g (g ∘ e) s := by
  refine split_low ?_ hs
  intro t ht ht'
  let a := t.image g
  let b := t.image (g ∘ e)
  let u := max a.card b.card
  have h₁ : 0 < u := lt_of_lt_of_le (card_pos.mpr (ht'.image g)) (le_max_left _ _)
  have h₂ : u ≤ r := max_le (card_image_le.trans ht) (card_image_le.trans ht)
  have h₃ : u ≤ (univ : Finset J).card :=
    max_le (card_le_card (subset_univ _)) (card_le_card (subset_univ _))
  obtain ⟨v,hv,hv',hvc⟩ := exists_subsuperset_card_eq (subset_univ a) (le_max_left _ _) h₃
  obtain ⟨w,hw,hw',hwc⟩ := exists_subsuperset_card_eq (subset_univ b) (le_max_right _ _) h₃
  have hm := he u h₁ h₂ v (mem_powersetCard.mpr ⟨hv',hvc⟩) w
    (mem_powersetCard.mpr ⟨hw',hwc⟩)
  have hi : t ⊆ (slots g v).filter (fun i => e i ∈ slots g w) := by
    intro i hii
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv (mem_image_of_mem _ hii)⟩,
      mem_filter.mpr ⟨mem_univ _,hw (mem_image_of_mem (g ∘ e) hii)⟩⟩
  have hn := (card_le_card hi).trans_lt hm
  rcases le_total a.card b.card with h|h
  · rw [show u = b.card from max_eq_right h] at hn
    exact Or.inr (low_of_card hn)
  rw [show u = a.card from max_eq_left h] at hn
  exact Or.inl (low_of_card hn)

end
end FastJL
