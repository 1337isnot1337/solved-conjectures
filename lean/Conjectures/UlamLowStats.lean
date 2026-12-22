import Conjectures.UlamLowBasic
import Conjectures.UlamCodegree

/-! Injectivity of the edge map on partite triples transfers all vertex and pair caps to the chosen roles. -/

namespace Ulam.Low
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Many UnavoidablePartite UnavoidableBranching
variable {n m k : ℕ} {i j : Fin k} {A : System (Fin n)}
  {S : Side n} {x y z : Fin n} {u v w : ℝ}


theorem has_label {V : Type} {f : Fin 3 → V} {v : V} (r : Fin 3) (h : f r = v) :
    v ∈ edge f := mem_image.mpr ⟨r,mem_univ _,h⟩

theorem vertex_bound (part : Partite S) (into : ∀ f ∈ S, edge f ∈ A)
    (r : Fin 3) (pos : 0 ≤ u)
    (cap : ∀ f ∈ S, (Ulam.degree A (f r):ℝ) ≤ u) (x : Fin n) :
    (((S.filter fun f => f r = x).card:ℝ)) ≤ u := by
  let D := S.filter fun f => f r = x
  rcases eq_empty_or_nonempty D with empty | ⟨f,hf⟩
  · change ((D.card):ℝ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact pos
  obtain ⟨fs,fx⟩ := mem_filter.mp hf
  have size : D.card ≤ Ulam.degree A x := by
    refine card_le_card_of_injOn edge ?_ ((Pairs.edge_inj part).mono (filter_subset _ _))
    intro g hg
    obtain ⟨gs,gx⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨into g gs,has_label r gx⟩
  exact (Nat.cast_le.mpr size).trans (by rw [← fx]; exact cap _ fs)

theorem pair_bound (part : Partite S) (into : ∀ f ∈ S, edge f ∈ A)
    (pos : 0 ≤ u) (cap : ∀ f ∈ S, (codegree A {f 0,f 2}:ℝ) ≤ u) (x z : Fin n) :
    ((S.filter fun f => f 0 = x ∧ f 2 = z).card:ℝ) ≤ u := by
  let D := S.filter fun f => f 0 = x ∧ f 2 = z
  rcases eq_empty_or_nonempty D with empty | ⟨f,hf⟩
  · change (D.card:ℝ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact pos
  obtain ⟨fs,fx,fz⟩ := mem_filter.mp hf
  have size : D.card ≤ codegree A {x,z} := by
    refine card_le_card_of_injOn edge ?_ ((Pairs.edge_inj part).mono (filter_subset _ _))
    intro g hg
    obtain ⟨gs,gx,gz⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨into g gs,insert_subset
      (has_label 0 gx) (singleton_subset_iff.mpr (has_label 2 gz))⟩
  exact (Nat.cast_le.mpr size).trans (by rw [← fx,← fz]; exact cap _ fs)

theorem vertex_max (tr : Triple A) (x : Fin n) :
    (Ulam.degree A x:ℝ) ≤ (n:ℝ)^2 := by
  have sub : link A x ⊆ powersetCard 2 univ :=
    fun _ he => mem_powersetCard.mpr ⟨subset_univ _,tr.pair he⟩
  rw [degree_link]
  have c := card_le_card sub
  rw [card_powersetCard,card_univ,Fintype.card_fin] at c
  exact_mod_cast c.trans (Nat.choose_le_pow _ _)

theorem pair_max (tr : Triple A) (part : Partite S) (f) (hf : f ∈ S) :
    (codegree A {f 0,f 2}:ℝ) ≤ n := by
  have ne : f 0 ≠ f 2 := fun h =>
    (show (0:Fin 3) ≠ 2 by decide) (part f hf f hf 0 2 h)
  rw [tr.codegree_eq (card_pair ne)]
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)

end
end Ulam.Low
