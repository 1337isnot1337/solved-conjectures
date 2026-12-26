import WildThreeDefs

/-! Counting coloured incidences within a vertex set. -/

namespace WildThree.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)

omit [DecidableEq V] [Fintype C] in
/-- At a fixed vertex, distinct colours have distinct mates. -/
theorem colour_mate_inj (x : V) : Function.Injective (fun c => F.mate c x) := by
  intro c d h
  exact (F.mate_colour c x).symm.trans ((congrArg (F.colour x) h).trans (F.mate_colour d x))

/-- Each ordered pair of distinct vertices contributes to one matching. -/
theorem mass (U : Finset V) :
    ∑ c, (F.ends U c).card = U.card * (U.card - 1) := by
  unfold ends
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_const_nat fun x hx => ?_
  rw [← card_filter, ← card_erase_of_mem hx]
  refine card_bij (fun c _ => F.mate c x) ?_ ?_ ?_
  · exact fun c h => mem_erase.mpr ⟨F.ne c x, (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ he => F.colour_mate_inj x he
  intro y hy
  obtain ⟨hne, hy⟩ := mem_erase.mp hy
  have he := (F.edge (F.colour x y) x y hne.symm).mp rfl
  exact ⟨F.colour x y, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hy⟩, he⟩

/-- In the absence of triples, each missing colour removes two incidences
from the one-edge baseline, and each doubled colour restores two. -/
theorem relation {U : Finset V} (h : F.NoTriple U) :
    U.card * (U.card-1) + 2*(F.missing U).card =
      2*Fintype.card C + 2*(F.doubles U).card := by
  have count (c : C) :
      (F.ends U c).card + 2 * (if (F.ends U c).card = 0 then 1 else 0) =
      2 + 2 * (if (F.ends U c).card = 4 then 1 else 0) := by
    rcases h c with hc | hc | hc <;> rw [hc] <;> decide
  have heq := sum_congr (s₁ := univ) rfl (fun c _ => count c)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter,
    F.mass, sum_const_nat (m := 2) (fun _ _ => rfl), card_univ, mul_comm (Fintype.card C)] at heq
  exact heq

end WildThree.Factorization
