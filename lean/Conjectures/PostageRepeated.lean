import Conjectures.PostageBounds

namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {V W : Type} [Fintype V] [Fintype W]

theorem fixed_collision (i j : Fin h) (hne : i ≠ j)
    (U : Finset (Fin h → V)) (hh : ∀ a ∈ U, a i = a j) :
    U.card ≤ Fintype.card V ^ (h-1) := by
  classical
  let T := univ.erase i
  let res : (Fin h → V) → (↥T → V) := fun f t => f t
  have hin : Set.InjOn res U := by
    intro f hf g hg he
    have hz (l : Fin h) (hl : l ≠ i) : f l = g l :=
      congrFun he (⟨l,mem_erase.mpr ⟨hl,mem_univ _⟩⟩ : T)
    funext l
    by_cases hl : l = i
    · rw [hl,hh f hf,hh g hg,hz j hne.symm]
    · exact hz l hl
  have hc := card_le_univ (U.image res)
  rw [card_image_of_injOn hin] at hc
  simpa [T,card_erase_of_mem] using hc

theorem collision_bound (h : ℕ) (V : Type) [Fintype V] [DecidableEq V] :
    (univ.filter (fun a : Fin h → V => ¬Function.Injective a)).card ≤
      h^2 * Fintype.card V ^ (h-1) := by
  let U (p : Fin h × Fin h) := univ.filter fun a : Fin h → V =>
    p.1 ≠ p.2 ∧ a p.1 = a p.2
  have hu (p : Fin h × Fin h) : (U p).card ≤ Fintype.card V ^ (h-1) := by
    by_cases he : p.1 = p.2
    · simp [U,he]
    exact fixed_collision _ _ he _ fun a ha => (mem_filter.mp ha).2.2
  have hs : (univ.filter (fun a : Fin h → V => ¬Function.Injective a)) ⊆ univ.biUnion U := by
    intro a ha
    have hn := (mem_filter.mp ha).2
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,he,hne⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hne,he⟩⟩
  calc
    _ ≤ ∑ _ : Fin h × Fin h, Fintype.card V ^ (h-1) :=
      ((card_le_card hs).trans card_biUnion_le).trans (sum_le_sum fun p _ => hu p)
    _ = _ := by simp [sq]

end
end Postage
