import Conjectures.EightCycleBoundaryLocal

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

def via (S : A → B → Prop) (t : ℕ) (x : A) :=
  (high S t x).offDiag.biUnion fun p => univ.filter (middle S p.1 p.2)

theorem via_count (m : Middles R t K) (sub : ∀ ⦃x b⦄, S x b → R x b)
    (hx : x ∈ light S t) : (via S t x).card ≤ 128^4*(K*t^64) := by
  have size : (high S t x).offDiag.card ≤ 128^4 := by
    rw [offDiag_card]
    exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul (high_count hx) (high_count hx)).trans_eq
      (by decide))
  refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ size)
  intro p hp
  apply le_trans _ (m _ _ (mem_offDiag.mp hp).2.2)
  apply card_le_card
  exact fun z hz => mem_filter.mpr ⟨mem_univ _,middle_sub sub (mem_filter.mp hz).2⟩

theorem middle_dichotomy (hx : x ∈ light S t) (hy : y ∈ light S t)
    (p : middle S x y z) (off : y ∉ low S t x) : z ∈ high S t x := by
  obtain ⟨_,_,b,c,_,a,d,f,g⟩ := p
  have near₁ := light_near hx a d
  have near₂ : y ∈ near S t z := near_iff.mpr ⟨c,f,light_edge hy g,g⟩
  apply mem_inter.mpr
  exact ⟨near₁,by
    by_contra notHeavy
    exact off (mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨near₁,notHeavy⟩,near₂⟩)⟩

theorem light_cover (g : Coherent S) (hx : x ∈ light S t) :
    light S t ⊆ near S t x ∪ low S t x ∪ via S t x := by
  intro y hy
  by_cases close : y ∈ near S t x
  · exact mem_union_left _ (mem_union_left _ close)
  by_cases thru : y ∈ low S t x
  · exact mem_union_left _ (mem_union_right _ thru)
  have live := (mem_sdiff.mp hx).1
  have ne : x ≠ y := by
    intro e
    obtain ⟨b,p⟩ := active_iff.mp live
    exact close (light_near hx p (e ▸ p))
  have separate : ¬∃ b, S x b ∧ S y b := by
    rintro ⟨_,p,q⟩
    exact close (light_near hx p q)
  obtain ⟨z,w,neq,p,q,_,r⟩ := g _ live _ (mem_sdiff.mp hy).1 ne separate
  have zh := middle_dichotomy hx hy p thru
  have wh := middle_dichotomy hx hy q thru
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨(z,w),mem_offDiag.mpr ⟨zh,wh,neq⟩,mem_filter.mpr ⟨mem_univ _,r⟩⟩)

end
end EightCycle.Boundary
