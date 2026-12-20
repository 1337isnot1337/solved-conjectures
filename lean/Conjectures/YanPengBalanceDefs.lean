import Conjectures.YanPengCoreDefs

/-! Complete multipartite graphs on a specified finite set of vertices.
No finiteness or coloring assumptions are needed outside that set. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {r q : ℕ}

def part (c : V → Fin q) (U : Finset V) (i : Fin q) := U.filter fun x => c x = i

def Balanced (c : V → Fin q) (U : Finset V) :=
  ∀ i j, (part c U i).card ≤ (part c U j).card + 1

theorem sum_parts (c : V → Fin q) (U : Finset V) :
    ∑ i, (part c U i).card = U.card := by
  simpa [part] using sum_card_fiberwise_eq_card_filter U univ c

def completeParts (r : ℕ) (c : V → Fin q) (U : Finset V) : Graph V :=
  (powersetCard r U).filter fun e => Set.InjOn c ↑e

variable {c : V → Fin q} {U e : Finset V} {G : Graph V}

theorem mem_completeParts :
    e ∈ completeParts r c U ↔ e ⊆ U ∧ e.card = r ∧ Set.InjOn c ↑e := by
  simp only [completeParts,mem_filter,mem_powersetCard,and_assoc]

theorem completeParts_uniform (r : ℕ) (c : V → Fin q) (U : Finset V) :
    IsUniform r (completeParts r c U) :=
  fun _ h => (mem_completeParts.mp h).2.1

theorem completeParts_on (r : ℕ) (c : V → Fin q) (U : Finset V) :
    On (completeParts r c U) U :=
  fun _ h => (mem_completeParts.mp h).1

theorem completeParts_crossing (r : ℕ) (c : V → Fin q) (U : Finset V) :
    Crossing c (completeParts r c U) :=
  fun _ h => (mem_completeParts.mp h).2.2

theorem sub_completeParts (u : IsUniform r G) (onU : On G U) (cro : Crossing c G) :
    G ⊆ completeParts r c U :=
  fun e h => mem_completeParts.mpr ⟨onU e h,u e h,cro e h⟩

end
end YanPengSparsePerfection.Turan
