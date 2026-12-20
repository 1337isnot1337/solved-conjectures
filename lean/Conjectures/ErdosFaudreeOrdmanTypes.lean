import Conjectures.ErdosFaudreeOrdmanLabels
import Conjectures.ErdosFaudreeOrdmanCliqueRatio

/-! Group vertices by membership in a minimum clique cover. Keep only
types which occur, including the empty type when there are isolated
vertices. These empirical masses are positive and sum to one. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

variable {n : ℕ} {I : Type}

def population (f : Fin n → I) (i : I) : ℕ := (univ.filter fun v => f v = i).card

theorem mass [Fintype I] (f : Fin n → I) (surj : Function.Surjective f) (hn : 0 < n) :
    (∀ i, 0 < (population f i : ℝ) / n) ∧ ∑ i, (population f i : ℝ) / n = 1 := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro i
    obtain ⟨v,hv⟩ := surj i
    have size : 0 < population f i := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    exact div_pos (by exact_mod_cast size) pos
  have total : ∑ i, (population f i : ℝ) = n := by
    simp only [population,← sum_boole]
    rw [sum_comm]
    simp
  rw [← sum_div,total,div_self pos.ne']

theorem types (G : SimpleGraph (Fin n)) :
    ∃ (I C : Type) (_ : Fintype I) (_ : Fintype C) (S : C → Finset I) (f : Fin n → I),
      Fintype.card C = cc G ∧ Fintype.card I ≤ 2 ^ cc G ∧ Function.Surjective f ∧
      ∀ u v, u ≠ v → (G.Adj u v ↔ meet S (f u) (f v)) := by
  obtain ⟨F,cover,size⟩ := cc_spec G
  let mask (v : Fin n) : Finset (↥F) := univ.filter fun K => v ∈ K.val
  let used := univ.image mask
  let f (v : Fin n) : ↥used := ⟨mask v,mem_image_of_mem mask (mem_univ v)⟩
  let S (K : ↥F) : Finset (↥used) := univ.filter fun i => K ∈ i.val
  refine ⟨↥used,↥F,inferInstance,inferInstance,S,f,?_,?_,?_,?_⟩
  · exact (Fintype.card_coe _).trans size
  · have b := card_le_univ used
    simpa only [Fintype.card_coe,Fintype.card_finset,size] using b
  · intro i
    obtain ⟨v,_,e⟩ := mem_image.mp i.property
    exact ⟨v,Subtype.ext e⟩
  intro u v ne
  have iff' (a : Fin n) (K : ↥F) : f a ∈ S K ↔ a ∈ K.val := by simp [S,f,mask]
  constructor
  · intro adj
    obtain ⟨K,hK,h₁,h₂⟩ := cover.2 u v adj
    exact ⟨⟨K,hK⟩,(iff' _ _).mpr h₁,(iff' _ _).mpr h₂⟩
  rintro ⟨K,m,l⟩
  exact cover.1 K K.property ((iff' _ _).mp m) ((iff' _ _).mp l) ne

theorem graph_nine (G : SimpleGraph (Fin n)) (hn : 0 < n) (hq : 9 ≤ cc G) :
    ∃ (I C : Type) (_ : Fintype I) (_ : Fintype C) (S : C → Finset I) (f : Fin n → I)
      (A : Type) (_ : Fintype A) (p : A → Profile S) (b : A → ℝ),
      Fintype.card C = cc G ∧ Fintype.card I ≤ 2 ^ cc G ∧ Function.Surjective f ∧
      (∀ u v, u ≠ v → (G.Adj u v ↔ meet S (f u) (f v))) ∧
      (∀ a, 0 < b a ∧ 2 ≤ Fintype.card (p a).V) ∧
      (∑ a, b a) < (cc G:ℝ) / 56 ∧
      ∀ i j, (∑ a, b a * ((p a).pairs i j).card) =
        if meet S i j then ((population f i:ℝ) / n) * ((population f j:ℝ) / n) else 0 := by
  obtain ⟨I,C,fi,fc,S,f,size,cap,surj,adj⟩ := types G
  obtain ⟨pos,sum⟩ := mass f surj hn
  obtain ⟨A,fa,p,b,good,bd,exact'⟩ := finite_nine S (hq.trans_eq size.symm) pos sum
  rw [size] at bd
  exact ⟨I,C,fi,fc,S,f,A,fa,p,b,size,cap,surj,adj,good,bd,exact'⟩

end
end ErdosFaudreeOrdmanRectangle.Profiles
