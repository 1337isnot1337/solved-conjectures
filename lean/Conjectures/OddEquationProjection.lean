import Conjectures.OddEquationCounts

namespace OddEquation.Law
open Finset
noncomputable section

variable (e : Law) {n : ℕ}

abbrev Tuple (n : ℕ) := e.I → Fin n

def sols (n : ℕ) := univ.filter fun x : e.Tuple n => value e.a x = 0

@[simp] theorem mem_sols {x : e.Tuple n} : x ∈ e.sols n ↔ value e.a x = 0 := by
  simp [sols]

theorem recover {x y : e.Tuple n} (hx : x ∈ e.sols n) (hy : y ∈ e.sols n)
    (m : e.I) (h : ∀ i, i ≠ m → x i = y i) : x = y := by
  have he : value e.a x = value e.a y := (e.mem_sols.mp hx).trans (e.mem_sols.mp hy).symm
  unfold value at he
  rw [← add_sum_erase _ _ (mem_univ m),← add_sum_erase _ (fun i => e.a i * ((y i).val+1:ℤ))
    (mem_univ m)] at he
  have hh : (∑ i ∈ univ.erase m, e.a i * ((x i).val+1:ℤ)) =
      ∑ i ∈ univ.erase m, e.a i * ((y i).val+1:ℤ) :=
    sum_congr rfl fun i hi => by rw [h i (mem_erase.mp hi).1]
  rw [hh] at he
  have hu := mul_left_cancel₀ (e.nz m) (add_right_cancel he)
  funext i
  rcases eq_or_ne i m with rfl|hi
  · apply Fin.ext;omega
  · exact h i hi

theorem projection {s : Finset (e.Tuple n)} (hs : s ⊆ e.sols n)
    (m i : e.I) (hi : i ≠ m)
    (det : ∀ x ∈ s, ∀ y ∈ s, (∀ j, j ≠ i → j ≠ m → x j = y j) → x i = y i) :
    s.card ≤ n^(e.d-1) := by
  let F := (univ.erase m).erase i
  have hf : F.card = e.d - 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hi,mem_univ _⟩),e.erase_card]
  let π : s → (F → Fin n) := fun x j => x.val j.val
  have hp : Function.Injective π := by
    intro x y hxy
    have hk (j : e.I) (hj : j ≠ i) (hl : j ≠ m) : x.val j = y.val j :=
      congrFun hxy ⟨j,mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hl,mem_univ _⟩⟩⟩
    apply Subtype.ext
    apply e.recover (hs x.property) (hs y.property) m
    intro j hj
    rcases eq_or_ne j i with h|h
    · rw [h];exact det _ x.property _ y.property hk
    · exact hk j h hj
  have hu := Fintype.card_le_of_injective π hp
  rwa [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hf] at hu

end
end OddEquation.Law
