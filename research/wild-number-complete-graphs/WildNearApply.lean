import WildNearBound
import WildSupportApply

/-!
# A larger support for a prescribed root

The new square and tight-pair bounds are unconditional. As in
WildSupportApply, the transfer to graph values assumes Estimate.
-/

namespace WildExchange.Double.Density.Support
open Finset WildFour WildFour.Factorization.Rooted.Design

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (F : Factorization V C) (P : Layout V)

theorem near_margin (h : Estimate F P) {q : ℕ}
    (margin : q + 10000*(blocks F (P none)).card ≤ 3100172 + 450*hist F (P none) 2) :
    Many F P q := by
  have nv : Fintype.card V = 34 := by
    rw [← Fintype.card_congr P]
    simp [Port,Block]
  have t := Tight.Near.tight_bound F nv
  exact via_pairs F P h (by omega)

theorem support310 (h : Estimate F P) (small : (blocks F (P none)).card ≤ 310) :
    75124955464023 ≤ wins F P ∧ 170738535146 ≤ starts F P := by
  obtain ⟨x,y⟩ := near_margin F P h (q := 172) (by omega)
  omega

theorem support309 (h : Estimate F P) (small : (blocks F (P none)).card ≤ 309) :
    4442854924302548 ≤ wins F P ∧ 10097397555234 ≤ starts F P := by
  obtain ⟨x,y⟩ := near_margin F P h (q := 10172) (by omega)
  omega

theorem sharp310 (h : Estimate F P) (small : (blocks F (P none)).card ≤ 310)
    {U : Type*} [Fintype U] [DecidableEq U] (e : Option U ≃ V) (nu : Fintype.card U = 33)
    (root : P none = e none) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (e (some x)) (e (some y))) 22 ∧
    ∃ Q, distance_two F P Q ∧ guarded F Q univ := by
  have w := (support310 F P h small).1
  exact at_both_orders F P e nu root (by omega)

end WildExchange.Double.Density.Support
