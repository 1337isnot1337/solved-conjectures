import Conjectures.FourierPairsGraph

/-! The six possible coincidences cost at most six copies of the triple count. -/

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

variable {G : Type} (L : Finset G) (w : G → G → ℝ)

def repeatAt (i : Fin 6) (v : G × G × G) : Quad G :=
  let (a,b,c) := v
  match i with
  | 0 => (a,a,b,c)
  | 1 => (a,b,a,c)
  | 2 => (a,b,c,a)
  | 3 => (a,b,b,c)
  | 4 => (a,b,c,b)
  | 5 => (a,b,c,c)

theorem repeated : (hit L w).card ≤ (ordered L w).card + 6*L.card^3 := by
  let U := L ×ˢ (L ×ˢ L)
  let F := fun i => U.image (repeatAt i)
  have cover : hit L w ⊆ ordered L w ∪ univ.biUnion F := by
    rintro ⟨a,b,c,d⟩ h
    by_cases e : separate (a,b,c,d)
    · exact mem_union_left _ (mem_filter.mpr ⟨h,e⟩)
    have m := (mem_filter.mp h).1
    simp only [grid,mem_product] at m
    obtain ⟨ha,hb,hc,hd⟩ := m
    apply mem_union_right
    apply mem_biUnion.mpr
    change ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) at e
    by_cases ab : a = b
    · subst b
      exact ⟨0,mem_univ _,mem_image.mpr ⟨(a,c,d),by simp [U,ha,hc,hd],rfl⟩⟩
    by_cases ac : a = c
    · subst c
      exact ⟨1,mem_univ _,mem_image.mpr ⟨(a,b,d),by simp [U,ha,hb,hd],rfl⟩⟩
    by_cases ad : a = d
    · subst d
      exact ⟨2,mem_univ _,mem_image.mpr ⟨(a,b,c),by simp [U,ha,hb,hc],rfl⟩⟩
    by_cases bc : b = c
    · subst c
      exact ⟨3,mem_univ _,mem_image.mpr ⟨(a,b,d),by simp [U,ha,hb,hd],rfl⟩⟩
    by_cases bd : b = d
    · subst d
      exact ⟨4,mem_univ _,mem_image.mpr ⟨(a,b,c),by simp [U,ha,hb,hc],rfl⟩⟩
    have cd : c = d := Classical.byContradiction fun n => e ⟨ab,ac,ad,bc,bd,n⟩
    subst d
    exact ⟨5,mem_univ _,mem_image.mpr ⟨(a,b,c),by simp [U,ha,hb,hc],rfl⟩⟩
  refine ((card_le_card cover).trans (card_union_le _ _)).trans (Nat.add_le_add_left ?_ _)
  apply card_biUnion_le.trans
  refine (sum_le_sum (g := fun _ => U.card) (fun i _ => card_image_le)).trans_eq ?_
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,U,card_product]
  ring

end
end FourierDim
