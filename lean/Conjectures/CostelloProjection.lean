import Conjectures.CostelloInterval
/-! Projection bounds with one nonzero pivot. The coefficients outside the pivot may vanish. -/

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

theorem recover {x y : (I → Fin n)} (hx : x ∈ solutions a n) (hy : y ∈ solutions a n)
    (m : I) (hm : a m ≠ 0) (h : ∀ i, i ≠ m → x i = y i) : x = y := by
  have he : OddEquation.value a x = OddEquation.value a y := (in_solutions.mp hx).trans (in_solutions.mp hy).symm
  unfold OddEquation.value at he
  rw [← add_sum_erase _ _ (mem_univ m),← add_sum_erase _ (fun i => a i * ((y i).val+1:ℤ))
    (mem_univ m)] at he
  have hh : (∑ i ∈ univ.erase m, a i * ((x i).val+1:ℤ)) =
      ∑ i ∈ univ.erase m, a i * ((y i).val+1:ℤ) :=
    sum_congr rfl fun i hi => by rw [h i (mem_erase.mp hi).1]
  rw [hh] at he
  have hu := mul_left_cancel₀ (hm) (add_right_cancel he)
  funext i
  rcases eq_or_ne i m with rfl|hi
  · apply Fin.ext;omega
  · exact h i hi

theorem projection {s : Finset (I → Fin n)} (hs : s ⊆ solutions a n)
    (m i : I) (hm : a m ≠ 0) (hi : i ≠ m)
    (det : ∀ x ∈ s, ∀ y ∈ s, (∀ j, j ≠ i → j ≠ m → x j = y j) → x i = y i) :
    s.card ≤ n^(Fintype.card I - 1-1) := by
  let F := (univ.erase m).erase i
  have hf : F.card = Fintype.card I - 1 - 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hi,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ]
  let π : s → (F → Fin n) := fun x j => x.val j.val
  have hp : Function.Injective π := by
    intro x y hxy
    have hk (j : I) (hj : j ≠ i) (hl : j ≠ m) : x.val j = y.val j :=
      congrFun hxy ⟨j,mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hl,mem_univ _⟩⟩⟩
    apply Subtype.ext
    apply recover (hs x.property) (hs y.property) m hm
    intro j hj
    rcases eq_or_ne j i with h|h
    · rw [h];exact det _ x.property _ y.property hk
    · exact hk j h hj
  have hu := Fintype.card_le_of_injective π hp
  rwa [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hf] at hu

end
end Costello
