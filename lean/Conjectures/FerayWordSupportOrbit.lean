import Conjectures.FerayWordSupportBounds

/-! Average over the orbit of the marked set rather than over ordered
labelings. This retains the full binomial factor in the dimension bound. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


theorem marks_transitive (A B : Finset (Fin n)) (h : A.card = B.card) :
    ∃ g : S n, A.image g = B := by
  have he : (B : Set (Fin n)).ncard = (A : Set (Fin n)).ncard := by simpa using h.symm
  obtain ⟨g,hg⟩ := (subsetOrbit_iff_ncard_eq _ _).mpr he
  refine ⟨g, Finset.coe_injective ?_⟩
  rw [Finset.coe_image]
  exact hg

private theorem permute_mark_sets (r : ℕ) (g : S n) (F : Finset (Fin n) → ℝ) :
    (∑ B ∈ Finset.univ.powersetCard r, F (B.image g)) =
      ∑ B ∈ Finset.univ.powersetCard r, F B := by
  refine Finset.sum_bij' (fun B _ => B.image g) (fun B _ => B.image (fun x => g⁻¹ x)) ?_ ?_ ?_ ?_ ?_
  · intro B h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ g.injective).trans (Finset.mem_powersetCard.mp h).2⟩
  · intro B h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ g⁻¹.injective).trans (Finset.mem_powersetCard.mp h).2⟩
  · intro B _
    simp [Finset.image_image, Function.comp_def]
  · intro B _
    simp [Finset.image_image, Function.comp_def]
  · intros; rfl

theorem marked_image_average (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    (n.choose A.card : ℝ) * ∑ g : S n, F (A.image g) =
      (Fintype.card (S n) : ℝ) * ∑ B ∈ Finset.univ.powersetCard A.card, F B := by
  have he (B : Finset (Fin n)) (h : B ∈ Finset.univ.powersetCard A.card) :
      (∑ g : S n, F (A.image g)) = ∑ g : S n, F (B.image g) := by
    obtain ⟨t,ht⟩ := marks_transitive B A (Finset.mem_powersetCard.mp h).2
    apply Fintype.sum_equiv (Equiv.mulRight t)
    intro g
    rw [← ht, Finset.image_image]
    rfl
  calc
    _ = ∑ _ ∈ Finset.univ.powersetCard A.card (α := Fin n), ∑ g : S n, F (A.image g) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ = ∑ B ∈ Finset.univ.powersetCard A.card, ∑ g : S n, F (B.image g) :=
      Finset.sum_congr rfl he
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [permute_mark_sets, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem leaving_image (A : Finset (Fin n)) (g : S n) :
    (A.image g \ A).card = (leavingMarks A g).card := by
  have he : (leavingMarks A g).image g = A.image g \ A := by
    apply Finset.ext
    intro y
    simp only [leavingMarks, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨⟨x,hx,rfl⟩,h⟩
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      exact ⟨x,⟨hx,h⟩,rfl⟩
  rw [← he, Finset.card_image_of_injective _ g.injective]


private theorem exchanged_sets_bound (A : Finset (Fin n)) (m : ℕ) :
    ((Finset.univ.powersetCard A.card).filter (fun B : Finset (Fin n) => (B \ A).card = m)).card
      ≤ A.card.choose m * (n-A.card).choose m := by
  let s := (Finset.univ.powersetCard A.card).filter (fun B : Finset (Fin n) => (B \ A).card = m)
  let t := (A.powersetCard m).product (Aᶜ.powersetCard m)
  let f := fun B : Finset (Fin n) => (A \ B, B \ A)
  have hf : Set.MapsTo f (s : Set _) (t : Set _) := by
    intro B hB
    obtain ⟨hb,hm⟩ := Finset.mem_filter.mp hB
    apply Finset.mem_product.mpr
    have hcard := (Finset.mem_powersetCard.mp hb).2
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,
      (Finset.card_sdiff_comm hcard.symm).trans hm⟩,
      Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2, hm⟩⟩
  have hinj : Function.Injective f := by
    intro B C h
    have h₁ : A \ B = A \ C := congrArg Prod.fst h
    have h₂ : B \ A = C \ A := congrArg Prod.snd h
    apply Finset.ext
    intro x
    by_cases hx : x ∈ A
    · have he : x ∈ A \ B ↔ x ∈ A \ C := by rw [h₁]
      exact not_iff_not.mp (by simpa only [Finset.mem_sdiff, hx, true_and] using he)
    · have he : x ∈ B \ A ↔ x ∈ C \ A := by rw [h₂]
      simpa [hx] using he
  have ht := Finset.card_le_card_of_injOn f hf hinj.injOn
  have hc : t.card = A.card.choose m * (n-A.card).choose m := by
    exact (Finset.card_product _ _).trans (by
      rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl,
        Fintype.card_fin])
  exact ht.trans_eq hc


theorem overlap_weight_sum (A : Finset (Fin n)) (ha : 2 * A.card ≤ n) :
    (n.choose A.card : ℝ) * ∑ g : S n, (overlapWeight A g)^2 ≤
      (Fintype.card (S n) : ℝ) * (A.card + 1 : ℝ) := by
  let N := n - A.card
  let s := Finset.univ.powersetCard A.card (α := Fin n)
  let k := fun B : Finset (Fin n) => (B \ A).card
  let F := fun B : Finset (Fin n) => ((N.choose (k B) : ℝ)⁻¹)^2
  have he (g : S n) : (overlapWeight A g)^2 = F (A.image g) := by
    simp only [F, k, overlapWeight, N, leaving_image]
  simp_rw [he]
  rw [marked_image_average]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hmem (B : Finset (Fin n)) (hB : B ∈ s) : k B ∈ Finset.range (A.card + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.mem_powersetCard.mp hB).2
  rw [← Finset.sum_fiberwise_of_maps_to hmem F]
  calc
    _ ≤ ∑ _ ∈ Finset.range (A.card + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmn : m ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hm)).trans (by
        unfold N; omega)
      have hp : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos hmn
      let sf := s.filter fun B => k B = m
      have hc : sf.card ≤ (N.choose m)^2 := by
        rw [sq]
        exact (exchanged_sets_bound A m).trans (Nat.mul_le_mul_right _
          (Nat.choose_le_choose m (by unfold N; omega)))
      calc
        _ = ∑ _ ∈ sf, ((N.choose m : ℝ)⁻¹)^2 := by
          apply Finset.sum_congr rfl
          intro B hB
          unfold F
          rw [(Finset.mem_filter.mp hB).2]
        _ = (sf.card : ℝ) / (N.choose m : ℝ)^2 := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
    _ = _ := by simp


/-- The dimension is bounded from below by the number of supports
divided by the number of possible overlap sizes. -/
theorem support_dimension_bound (i : IrredChar (S n)) (hs : 2 * supportSize i ≤ n) :
    n.choose (supportSize i) ≤ (supportSize i + 1) * Module.finrank ℂ i.rep := by
  obtain ⟨A,hA,h,_⟩ := support_bounds i
  rw [← hA] at hs ⊢
  have ht := (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (α := ℝ) (n.choose A.card))).trans (overlap_weight_sum A hs)
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have hd : 0 < (Module.finrank ℂ i.rep : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm (n.choose A.card : ℝ),
    mul_assoc] at ht
  have he := le_of_mul_le_mul_left ht (by positivity : (0 : ℝ) < Fintype.card (S n))
  exact_mod_cast he


end
end FerayConjugatePowerWord.Mixture
