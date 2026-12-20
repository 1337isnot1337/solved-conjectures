import Conjectures.PathPairBinomial

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve
open Filter Real PCF
variable {n M k r h a J : ℕ} {X : Type}

variable [Fintype V] [NeZero M]

theorem funnel (r : ℕ) (U : Finset V) (T : Finset (Fin M)) :
    prob (fun L : V → Fin r → Fin M => ∀ v ∈ U, ∀ i, L v i ∈ T) =
      (((T.card:ℝ)/M)^r)^U.card := by
  have b : prob (fun i => i ∈ T) = (T.card:ℝ)/M := by
    have aux : prob (fun i => i ∈ T) = avg (fun i => if i ∈ T then (1:ℝ) else 0) := by
      unfold prob
      congr 1
      funext i
      by_cases h : i ∈ T <;> simp [h]
    rw [aux]
    rw [avg_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_fin,inv_mul_eq_div]
    simp
  have e : prob (fun w : Fin r → Fin M => ∀ i, w i ∈ T) = ((T.card:ℝ)/M)^r := by
    simpa only [mem_univ,true_implies,prod_const,card_univ,Fintype.card_fin,b] using
      prob_all (univ : Finset (Fin r)) (fun _ x => x ∈ T)
  rw [prob_all U (fun _ (w : Fin r → Fin M) => ∀ i : Fin r, w i ∈ T)]
  simp only [e,prod_const]

def trapped (a : ℕ) (L : V → Fin r → Fin M) :=
  ∃ U ∈ powersetCard a univ, ∃ T ∈ powersetCard a univ, ∀ v ∈ U, ∀ i, L v i ∈ T

theorem trap_cost (ha : 0 < a) (half : 2*a ≤ M) (wide : 72*Fintype.card V ≤ h*M) :
    prob (fun L : V → Fin (h+2) → Fin M => trapped a L) ≤ ((1:ℝ)/8)^a := by
  let E (U : Finset V) (T : Finset (Fin M)) (L : V → Fin (h+2) → Fin M) :=
    ∀ v ∈ U, ∀ i, L v i ∈ T
  let R := powersetCard a (univ : Finset V)
  let S := powersetCard a (univ : Finset (Fin M))
  refine (prob_exists R (fun U L => ∃ T ∈ S, E U T L)).trans ?_
  refine le_trans (sum_le_sum (fun U _ => prob_exists S (E U))) ?_
  have e (U) (p : U ∈ R) (T) (q : T ∈ S) :
      prob (E U T) = (((a:ℝ)/M)^(h+2))^a := by
    unfold E
    rw [funnel,(mem_powersetCard.mp p).2,(mem_powersetCard.mp q).2]
  rw [sum_congr rfl (fun U p => sum_congr rfl (e U p))]
  simp only [sum_const,nsmul_eq_mul,S,R,card_powersetCard,card_univ,Fintype.card_fin]
  exact danger ha half wide

end Reserve

end
end PathPair
