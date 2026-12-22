import Conjectures.Erdos1032TableFiber

namespace Erdos1032.Table
open Finset Function
open scoped Classical
noncomputable section

variable {S : Type} {f : (S → Fin 3) → Fin 3}
variable [Fintype S]

theorem singleton_wins (p : Proper f) (n : Normal f) : ∃ i, Wins f {i} := by
  obtain ⟨A,a,minimal⟩ := winner p n
  obtain ⟨x,m,_⟩ := not_disjoint_iff.mp (a.meet p a)
  let v (y : S) : Fin 3 := if y = x then 0 else if y ∈ A then 1 else 2
  have h := fiber_wins p n v
  obtain ⟨y,hy,my⟩ := not_disjoint_iff.mp (h.meet p a)
  have e : v y = f v := mem_fiber.mp hy
  have ne : f v ≠ 2 := by
    rw [← e]
    by_cases q : y = x <;> simp [v,q,my]
  have sub : fiber f v ⊆ A := by
    intro z mz
    by_contra out
    have neq : z ≠ x := fun eq => out (eq.symm ▸ m)
    exact ne ((mem_fiber.mp mz).symm.trans (by simp [v,neq,out]))
  have eq := eq_of_subset_of_card_le sub (minimal _ h)
  have zero : f v = 0 :=
    (mem_fiber.mp (show x ∈ fiber f v by rw [eq]; exact m)).symm.trans (by simp [v])
  have b : fiber f v = {x} := by
    ext z
    by_cases q : z = x <;> by_cases mz : z ∈ A <;> simp [mem_fiber,zero,v,q,mz]
  exact ⟨x,b ▸ h⟩

theorem point [Nonempty S] (f : (S → Fin 3) → Fin 3)
    (proper : ∀ p q, (∀ i, p i ≠ q i) → f p ≠ f q)
    (norm : ∀ a, f (fun _ => a) = a) : ∃ i, ∀ p, f p = p i := by
  obtain ⟨i,h⟩ := singleton_wins proper norm
  refine ⟨i,fun p => ?_⟩
  obtain ⟨j,hj,m⟩ := not_disjoint_iff.mp (h.meet proper (fiber_wins proper norm p))
  rw [mem_singleton.mp hj] at m
  exact (mem_fiber.mp m).symm

end
end Erdos1032.Table
