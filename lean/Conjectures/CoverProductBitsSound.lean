import Conjectures.CoverProductBitsSize
import Conjectures.CoverProductBitsMeet
import Conjectures.CoverProductBitsFree
import Conjectures.CoverProductDesign

namespace CoverProduct.Bits
open Finset
noncomputable section

variable {n k d x u v : ℕ} {A B : Finset ℕ}


def verify (n d u : ℕ) :=
  sized n (d+1) u && cover n d u && free n u && cross n u u

theorem sound (hc : verify n d u = true) : ∃ M, Design (range n) M d := by
  classical
  simp only [verify,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hs,he⟩,ho⟩,hi⟩ := hc
  let M := (range n).powerset.filter (has n u)
  have hm : ∀ T, T ∈ M ↔ T ⊆ range n ∧ has n u T := by simp [M]
  refine ⟨M,fun _ h => ((hm _).mp h).1,fun _ h => sized_sound hs ((hm _).mp h).2,
    fun X hX h => ?_,fun x hx => ?_,fun A B ha hb => ?_⟩
  · obtain ⟨B,hb,hb',hu⟩ := cover_sound he hX h
    exact ⟨B,(hm _).mpr ⟨hb,hb'⟩,hu⟩
  · obtain ⟨B,hb,hb',hu⟩ := free_sound ho hx
    exact ⟨B,(hm _).mpr ⟨hb,hb'⟩,hu⟩
  exact cross_sound hi ((hm _).mp ha).2 ((hm _).mp hb).2

end
end CoverProduct.Bits
