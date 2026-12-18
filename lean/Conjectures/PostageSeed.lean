import Conjectures.PostageRepeated

namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

/-- Choose one representation at each target. Only a controlled number
of targets need a repeated label in the chosen representation. -/
structure Seed (pos : Bool) (h n : ℕ) (A : Finset ℤ) where
  allowed : Allowed pos A
  edge : Fin n → Fin h → ↥A
  target : ∀ i : Fin n, ∑ j, (edge i j).val = (i.val:ℤ)

theorem seed_of_basis (hb : Basis pos A h n) :
    Nonempty (Seed pos h n (insert 0 A)) := by
  have he (i : Fin n) :
      ∃ f : Fin h → ↥(insert 0 A), ∑ j, (f j).val = (i.val:ℤ) := by
    obtain ⟨f,hf,hh⟩ := hb.2 i.val (by omega)
    exact ⟨fun j => ⟨f j,hf j⟩,hh⟩
  choose f hf using he
  exact ⟨⟨hb.1.zero,f,hf⟩⟩

variable (s : Seed pos h n A)

theorem Seed.inj : Function.Injective s.edge := by
  intro i j he
  have hm := s.target i
  rw [he,s.target] at hm
  exact Fin.ext (Int.ofNat_inj.mp hm.symm)

def Seed.bad := univ.filter fun i => ¬ Function.Injective (s.edge i)

theorem Seed.bad_card : s.bad.card ≤ h^2 * A.card ^ (h-1) := by
  have hs : s.bad.image s.edge ⊆
      univ.filter (fun a : Fin h → ↥A => ¬Function.Injective a) := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have he := (card_le_card hs).trans (collision_bound h ↥A)
  rwa [card_image_of_injective _ s.inj,Fintype.card_coe] at he

theorem Seed.distinct {i : Fin n} (hi : i ∉ s.bad) : Function.Injective (s.edge i) :=
  of_not_not (fun hn => hi (mem_filter.mpr ⟨mem_univ _,hn⟩))

end
end Postage
