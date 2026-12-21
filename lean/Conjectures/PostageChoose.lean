import Conjectures.PostageMass
import Conjectures.PostageVariance

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def missing (s : ℕ) (ω : G.Ω) := hits (fun i => G.Y ω i < s^h)

variable [Fintype T]

theorem deficit (hm : (Q+1)*s^h ≤ Q*G.P.K) :
    (∑ ω, (G.missing s ω).card)*G.P.K^2 +
      ((Q+1)^2*(2*G.P.K))*(∑ ω, ∑ i, G.Y ω i) ≤
      (Q+1)^2*((∑ ω, ∑ i, G.Y ω i^2) + Fintype.card G.Ω*(G.U*G.P.K^2)) := by
  have hv := sum_le_sum (s:=univ) (fun ω _ => short_count hm (G.Y ω))
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,Fintype.card_fin] at hv
  exact hv

theorem select (hh : 0 < h) (hn : 0 < n) (ht : G.Tight)
    (h1 : G.RoomOne) (h2 : G.RoomTwo) (hm : (Q+1)*s^h ≤ Q*G.P.K) :
    ∃ ω, (G.missing s ω).card ≤ (2*G.P.d+h+8)*(Q+1)^2*G.b^h := by
  have hi : Nonempty G.Ω := ⟨0⟩
  exact pick_small _ (aggregate G.P.posK (G.tight_U ht)
    (G.first hh hn ht h1 h2) (G.second hh) (G.deficit hm))

end
end Postage.Place.Stage
