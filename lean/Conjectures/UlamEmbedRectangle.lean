import Conjectures.UlamEmbedIncident
import Conjectures.UlamEmbedLow

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Embed
variable [Fintype V] [DecidableEq V] {R Q : System V} {N t L z W b a A : ℝ}

theorem rectangle (s : Scale V N t L z W b)
    (r : Pairs R) (size : a*Fintype.card V*t^2/z^2 ≤ R.card) (ab : b ≤ a/100) :
    (∃ S ⊆ R, N^1658 ≤ (S.card:ℝ) ∧ ∃ H : Finset V, N^980 ≤ (H.card:ℝ) ∧
      (H.card:ℝ) ≤ 2*N^980 ∧ ∀ e ∈ S, ∃ x ∈ H, x ∈ e) ∨
    (∃ S ⊆ R, (∀ x, (degree S x:ℝ) ≤ N^690) ∧
      ∃ U : Finset V, N^970 ≤ (U.card:ℝ) ∧ ∀ x∈U, b*t^2/z^2 ≤ degree S x) := by
  let T := univ.filter fun x => N^690 ≤ (degree R x:ℝ)
  obtain ⟨l,h,w⟩ := incident_pad s
  rcases le_total ⌈N^980⌉₊ T.card with many|few
  · obtain ⟨H,sub,c⟩ := exists_subset_card_eq many
    rw [← c] at l h
    have big := heavy_many s r l (fun x hx => (mem_filter.mp (sub hx)).2)
    exact Or.inl ⟨meetRows R H,filter_subset _ _,big,H,l,h,fun _ e => (mem_filter.mp e).2⟩
  obtain ⟨H,sub,_,c⟩ := exists_subsuperset_card_eq (subset_univ T) few (by rwa [card_univ])
  rw [← c] at l h
  rcases le_total (N^1658) ((meetRows R H).card:ℝ) with big|light
  · exact Or.inl ⟨meetRows R H,filter_subset _ _,big,H,l,h,fun _ e => (mem_filter.mp e).2⟩
  let S := R \ meetRows R H
  have loss : (R.card:ℝ) ≤ S.card + N^1658 := by
    have c : S.card + (meetRows R H).card = R.card := card_sdiff_add_card_eq_card
      (filter_subset _ _)
    exact le_trans (by exact_mod_cast c.ge) (add_le_add le_rfl light)
  have cap (x : V) : (degree S x:ℝ) ≤ N^690 := by
    by_cases m : N^690 ≤ (degree R x:ℝ)
    · have hx := sub (mem_filter.mpr ⟨mem_univ _,m⟩)
      have e : S.filter (fun u => x ∈ u) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨s,xm⟩ := mem_filter.mp ha
        obtain ⟨ra,not⟩ := mem_sdiff.mp s
        exact not (mem_filter.mpr ⟨ra,x,hx,xm⟩)
      rw [degree,e,card_empty,Nat.cast_zero]
      positivity
    exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset)))
      (le_of_not_ge m)
  exact Or.inr ⟨S,sdiff_subset,cap,low_survive s (r.mono sdiff_subset)
    (residual_scale s size ab loss) cap⟩

end Embed

end
end Ulam
