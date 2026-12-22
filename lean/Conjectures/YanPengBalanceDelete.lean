import Conjectures.YanPengBalanceEdges
import Conjectures.YanPengBalanceBound
import Conjectures.YanPengCoreDelete

namespace YanPengSparsePerfection.Turan
open Finset

variable {t q r : ℕ} {F : Graph (Fin t)} {ζ : ℝ}

/-- The high minimum degree case required for the deletion argument. -/
def ForcesPartite (F : Graph (Fin t)) (r q N : ℕ) (ζ : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {U : Finset V},
    N ≤ U.card → IsUniform r G → On G U → Free F G →
    MinDegree G U (((r:ℝ)*level r q - ζ)*(U.card:ℝ)^(r-1)) → Partite q G

def BalancedDegree (r q N : ℕ) (ζ : ℝ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {U : Finset V} {c : V → Fin q},
    N ≤ U.card → Balanced c U →
    MinDegree (completeParts r c U) U (((r:ℝ)*level r q - ζ/2)*(U.card:ℝ)^(r-1))

variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {U : Finset V}
  {c : V → Fin q} {N : ℕ}

/-- Deleting a low-degree vertex pays for the deletion of a vertex
from a largest class of the balanced comparison graph. -/
theorem peel (hr : 3 ≤ r) (hq : r ≤ q) (high : ForcesPartite F r q N ζ)
    (big : BalancedDegree r q N ζ) (hn : N ≤ U.card)
    (hu : IsUniform r G) (onU : On G U) (hf : Free F G)
    (hc : Balanced c U) (bad : ¬Partite q G) :
    ∃ x ∈ U, ∃ d : V → Fin q, Balanced d (U.erase x) ∧
      (G.card : ℝ) + ζ/2*(U.card:ℝ)^(r-1) +
        (completeParts r d (U.erase x)).card <
      ((restrict G (U.erase x)).card:ℝ) + (completeParts r c U).card := by
  have low : ¬ MinDegree G U (((r:ℝ)*level r q - ζ)*(U.card:ℝ)^(r-1)) :=
    fun h => bad (high hn hu onU hf h)
  unfold MinDegree at low
  push Not at low
  obtain ⟨x,hx,hlt⟩ := low
  obtain ⟨y,hy,hcy⟩ := hc.erase_max ⟨x,hx⟩
  obtain ⟨d,hd⟩ := exists_balanced (by omega : 0 < q) (U.erase x)
  have same := hd.same hcy (by rw [card_erase_of_mem hx,card_erase_of_mem hy]) r
  refine ⟨x,hx,d,hd,?_⟩
  rw [restrict_erase_count onU x,completeParts_erase_count r c U y,same,
    Nat.cast_add,Nat.cast_add]
  linarith only [hlt,big hn hc y hy]

end YanPengSparsePerfection.Turan
