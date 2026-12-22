import Conjectures.UlamOddHighSingleton

/-! The 2d+1 positions split into at least d equal classes, forcing class size one. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {d : ℕ} {X : Finset ℕ}
  {cl : Finset P → Finset P} {S T I J : Finset P} {x y : P}

theorem Basis.one (h : Basis d X cl S) (hd : 2 ≤ d) (size : Fintype.card P = 2*d+1) :
    1 ∈ X := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by rw [h.card]; omega)
  let f (y : P) := cl {y}
  let C := univ.image f
  have parts : (↑C : Set (Finset P)).PairwiseDisjoint id := by
    intro U hu W hw ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hw
    exact disjoint_left.mpr fun z hz hu => ne ((h.equal hd hz).symm.trans (h.equal hd hu))
  have all : C.biUnion id = univ := by
    refine Subset.antisymm (subset_univ _) fun y hy => ?_
    exact mem_biUnion.mpr ⟨f y,mem_image_of_mem f hy,h.extend _ (mem_singleton_self _)⟩
  have count : C.card * (f x).card = 2*d+1 := by
    calc
      _ = ∑ _ ∈ C, (f x).card := by simp
      _ = ∑ t ∈ C, (id t).card := by
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨y,_,rfl⟩ := mem_image.mp ht
        exact h.same hd x y
      _ = _ := by rw [← card_biUnion parts,all,card_univ,size]
  have inj : Set.InjOn f ↑S := by
    intro y hy z hz eq
    by_contra ne
    have hit : y ∈ f z := eq ▸ (show y ∈ f y from h.extend _ (mem_singleton_self _))
    have sub := h.mono (show {z} ⊆ S.erase y from
      singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm ne,hz⟩))
    exact h.indep hy (sub hit)
  have lo := card_le_card (image_mono (f:=f) (subset_univ S))
  rw [card_image_of_injOn inj,h.card] at lo
  change d ≤ C.card at lo
  have small : (f x).card ≤ 2 := by
    by_contra! b
    have huge := Nat.mul_le_mul lo (show 3 ≤ (f x).card from b)
    omega
  have card : (cl {x}).card = 1 := by
    change (f x).card = 1
    have p := card_pos.mpr (show (f x).Nonempty from ⟨x,h.extend _ (mem_singleton_self _)⟩)
    by_contra n
    rw [show (f x).card = 2 by omega] at count
    omega
  exact card ▸ (h.single hd x).1

end
end Ulam.Odd.High
