import Conjectures.Erdos176Tail
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
Neither the alphabet nor the family of admissible words needs to be
finite. First restrict a finite family to the letters it actually uses,
then pass to the limit along the filter of finite subfamilies.
-/

namespace E176.Local
open Finset Filter Real
open scoped Classical
noncomputable section

variable {α ι : Type} (L : ι → ℕ) (w : (i : ι) → Fin (L i) → α)

theorem restricted (hl : ∀ i, 0 < L i) (hs : ∀ i, Sparse (w i)) {η : ℝ} (he : 0 < η)
    (through : ∀ x : α, ∀ K : Finset ι, (∀ i ∈ K, ∃ j, w i j = x) →
      ∑ i ∈ K, fee η (L i) ≤ 1 - 1 / exp (η^2/8)) (U : Finset ι) :
    ∃ σ, ∀ i ∈ U, |disc (w i) σ| < η*L i := by
  let T := U.biUnion fun i => univ.image (w i)
  have ht (i : U) (j : Fin (L i.val)) : w i.val j ∈ T :=
    mem_biUnion.mpr ⟨_,i.property,mem_image_of_mem _ (mem_univ _)⟩
  let v := fun i : U => fun j : Fin (L i.val) => (⟨w i.val j,ht i j⟩ : T)
  have sparse (i : U) : Sparse (v i) :=
    fun j k l hj hk e e' => hs i.val j k l hj hk (congrArg Subtype.val e) (congrArg Subtype.val e')
  have size (x : T) (K : Finset U) (h : ∀ i ∈ K, ∃ j, v i j = x) :
      ∑ i ∈ K, fee η (L i.val) ≤ 1 - 1 / exp (η^2/8) := by
    have hmem (j : ι) (hj : j ∈ K.image Subtype.val) : ∃ k, w j k = x.val := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨k,e⟩ := h i hi
      exact ⟨k,congrArg Subtype.val e⟩
    have hb := through x.val _ hmem
    rw [sum_image (fun _ _ _ _ h => Subtype.ext h)] at hb
    exact hb
  obtain ⟨τ,hτ⟩ := finite (fun i : U => L i.val) v (fun i => hl i.val) sparse he size
  let σ := fun x => if h : x ∈ T then τ ⟨x,h⟩ else false
  refine ⟨σ,fun i hi => ?_⟩
  let j : U := ⟨i,hi⟩
  have e : disc (w i) σ = disc (v j) τ := by
    refine sum_congr rfl fun k _ => ?_
    have h : w i k ∈ T := ht j k
    simp only [σ,dite_eq_left h]
    rfl
  rw [e]
  exact hτ j

theorem all_words (hl : ∀ i, 0 < L i) (hs : ∀ i, Sparse (w i)) {η : ℝ} (he : 0 < η)
    (through : ∀ x : α, ∀ K : Finset ι, (∀ i ∈ K, ∃ j, w i j = x) →
      ∑ i ∈ K, fee η (L i) ≤ 1 - 1 / exp (η^2/8)) :
    ∃ σ, ∀ i, |disc (w i) σ| < η*L i := by
  choose τ hτ using restricted L w hl hs he through
  let u := Ultrafilter.of (atTop : Filter (Finset ι))
  let σ := fun x => decide (∀ᶠ U in u, τ U x = true)
  have stable (x : α) : ∀ᶠ U in u, τ U x = σ x := by
    by_cases h : ∀ᶠ U in u, τ U x = true
    · simpa only [σ,decide_eq_true h] using h
    have hn : ∀ᶠ U in u, ¬ τ U x = true := Ultrafilter.eventually_not.mpr h
    exact hn.mono fun U hU => by simp [σ,h,hU]
  refine ⟨σ,fun i => ?_⟩
  have same : ∀ᶠ U in u, ∀ j ∈ (univ : Finset (Fin (L i))), τ U (w i j) = σ (w i j) :=
    (eventually_all_finset _).2 fun _ _ => stable _
  have large : ∀ᶠ U : Finset ι in u, ({i} : Finset ι) ⊆ U :=
    (eventually_ge_atTop ({i} : Finset ι)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨U,hsame,hi⟩ := (same.and large).exists
  have e : disc (w i) (τ U) = disc (w i) σ :=
    sum_congr rfl (fun j hj => congrArg E176.sign (hsame j hj))
  rw [← e]
  exact hτ _ i (hi (mem_singleton_self i))

end
end E176.Local
