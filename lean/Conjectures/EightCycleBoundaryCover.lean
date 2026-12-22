import Conjectures.EightCycleBoundaryCard

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

def touched (S : A → B → Prop) (Y : Finset B) :=
  univ.filter fun x => ∃ b ∈ Y, S x b

omit [Fintype B] in
theorem mem_touched : x ∈ touched S Y ↔ ∃ b ∈ Y, S x b := by simp [touched]

theorem touched_few (hitBound : Hits R t E F)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (g : Closed S)
    (small : (active (flip S)).card ≤ E*t^64)
    (size : Y.card ≤ t^60) : (touched S Y).card ≤ F*t^64 := by
  refine (card_le_card ?_).trans (hitBound _ _ small size)
  intro x hx
  obtain ⟨b,hy,hb⟩ := mem_touched.mp hx
  obtain ⟨c,ne,hc⟩ := g.row hb
  exact mem_filter.mpr ⟨mem_univ _,b,hy,c,right_live hc,ne.symm,sub hb,sub hc⟩

omit [Fintype B] in
theorem cover_small (S : A → B → Prop) {k m : ℕ} (hp : 0 < k)
    (few : ∀ Y : Finset B, Y.card ≤ k → (touched S Y).card ≤ m)
    (V : Finset B) :
    (touched S V).card*k ≤ (V.card+k)*m := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases le_or_gt V.card k with le|lt
    · exact (Nat.mul_le_mul (few _ le) (show k ≤ V.card+k by omega)).trans_eq (Nat.mul_comm _ _)
    obtain ⟨Y,sub,size⟩ := le_card_iff_exists_subset_card.mp lt.le
    have diff := card_sdiff_of_subset sub
    have strict : V \ Y ⊂ V :=
      ⟨sdiff_subset,by
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Y.card by omega)
        exact fun h => (mem_sdiff.mp (h (sub hb))).2 hb⟩
    have bound := ih _ strict
    rw [show (V \ Y).card+k = V.card by omega] at bound
    have cover : touched S V ⊆ touched S Y ∪ touched S (V \ Y) := by
      intro x hx
      obtain ⟨b,hb,e⟩ := mem_touched.mp hx
      by_cases hy : b ∈ Y
      · exact mem_union_left _ (mem_touched.mpr ⟨b,hy,e⟩)
      exact mem_union_right _ (mem_touched.mpr ⟨b,mem_sdiff.mpr ⟨hb,hy⟩,e⟩)
    have le := (card_le_card cover).trans
      ((card_union_le _ _).trans (Nat.add_le_add (few _ size.le) le_rfl))
    refine (Nat.mul_le_mul_right k le).trans ?_
    rw [add_mul,add_mul,Nat.mul_comm m,add_comm]
    exact Nat.add_le_add bound le_rfl

end
end EightCycle.Boundary
