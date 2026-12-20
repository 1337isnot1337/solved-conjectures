import Conjectures.UlamOddRule

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

namespace Rule
abbrev ListAt (r n : ℕ) := Fin r → Finset (Fin n) → Finset (Fin n)

def Obeys (f : Rule r) (C : ListAt r n) (g : Fin r → Fin n) : Prop :=
  ∀ T x, f T = some x → g x ∈ C x (T.image g)

def family (f : Rule r) (C : ListAt r n) : System (Fin n) :=
  (univ.filter (Obeys f C)).image fun g => univ.image g

def Fixed (D : Finset (Fin r)) (W : Finset (Fin r → Fin n)) :=
  ∀ g ∈ W, ∀ u ∈ W, ∀ i ∈ D, g i = u i

variable {f : Rule r} {C : ListAt r n} {S D : Finset (Fin r)} {K : Fin r → ℕ}

theorem options (gen : cl f S = univ)
    (free : ∀ x ∈ S, n ≤ K x) (cost : ∀ x T, (C x T).card ≤ K x)
    {W : Finset (Fin r → Fin n)} (ob : ∀ g ∈ W, Obeys f C g)
    (fix : Fixed D W) (ne : D ≠ univ) (nw : W.Nonempty) :
    ∃ x ∉ D, ∃ L : Finset (Fin n), L.card ≤ K x ∧ ∀ g ∈ W, g x ∈ L := by
  by_cases sub : S ⊆ D
  · have all : cl f D = univ := Subset.antisymm (subset_univ _) (gen ▸ mono f sub)
    obtain ⟨T,t,x,out,step⟩ := step all ne
    obtain ⟨u,hu⟩ := nw
    refine ⟨x,out,C x (T.image u),cost _ _,?_⟩
    intro g hg
    rw [show T.image u = T.image g from image_congr fun i hi => fix u hu g hg i (t hi)]
    exact ob _ hg _ _ step
  obtain ⟨x,i,o⟩ := not_subset.mp sub
  exact ⟨x,o,univ,by rw [card_univ,Fintype.card_fin]; exact free x i,fun _ _ => mem_univ _⟩

theorem words (gen : cl f S = univ)
    (free : ∀ x ∈ S, n ≤ K x) (cost : ∀ x T, (C x T).card ≤ K x)
    {W : Finset (Fin r → Fin n)} {D : Finset (Fin r)}
    (ob : ∀ g ∈ W, Obeys f C g) (fix : Fixed D W) :
    W.card ≤ ∏ x ∈ univ \ D, K x := by
  rcases W.eq_empty_or_nonempty with e|nw
  · simp [e]
  by_cases full : D = univ
  · subst D
    simp only [Finset.sdiff_self,prod_empty]
    exact card_le_one.mpr fun g hg u hu => funext fun i => fix g hg u hu i (mem_univ _)
  obtain ⟨x,out,L,len,get⟩ := options gen free cost ob fix full nw
  have xD : x ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _,out⟩
  have del : (univ \ D).erase x = univ \ insert x D := by ext; simp
  rw [← mul_prod_erase _ K xD,del,card_eq_sum_card_fiberwise (s := W)
    (t := L) (f := fun g => g x) (fun g hg => get _ hg)]
  calc
    _ ≤ ∑ _ ∈ L, ∏ y ∈ univ \ insert x D, K y := by
      apply sum_le_sum
      intro v _
      refine words gen free cost (fun _ hg => ob _ (mem_filter.mp hg).1) ?_
      intro g hg u hu i hi
      obtain ⟨a,b⟩ := mem_filter.mp hg
      obtain ⟨c,d⟩ := mem_filter.mp hu
      rcases mem_insert.mp hi with rfl|inn
      · exact b.trans d.symm
      exact fix _ a _ c _ inn
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ len
termination_by (univ \ D).card
decreasing_by rw [← del]; exact card_erase_lt_of_mem xD

end Rule

end
end Ulam.Odd
