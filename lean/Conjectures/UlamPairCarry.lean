import Conjectures.UlamPairSource
import Conjectures.UlamLinkPiece

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

variable [Fintype V]

theorem Rich.matches (rich : Rich A Q T h) (size : (r-1)*2*T.card < Q.card) (pr : 0 < r) :
    ∃ F ⊆ Q, Matching F ∧ r ≤ F.card := by
  obtain ⟨F,sub,d,mx⟩ := maximum_matching Q
  have u : Duo.Pairs Q := fun e he => (rich e he).1
  have cap (v : V) : degree Q v ≤ T.card := by
    rw [degree_link]
    have l : link Q v ⊆ powersetCard 1 T := by
      intro e he
      have ht := (rich _ (mem_link.mp he).2).2.1
      exact mem_powersetCard.mpr ⟨(subset_insert _ _).trans ht,u.single he⟩
    simpa [card_powersetCard] using card_le_card l
  refine ⟨F,sub,d,?_⟩
  by_contra! no
  exact (not_le.mpr size) ((u.size cap sub d mx).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))

theorem match_lift (rich : Rich A Q T h) (size : (r-1)*2*T.card < Q.card)
    (pr : 0 < r) (room : r*s ≤ h) (fan : Fan B R g s)
    (mat : Matching R) (length : r ≤ R.card) (clean : (↑R : Set _).PairwiseDisjoint g) :
    Hit A B ((r:ℝ)*s) := by
  obtain ⟨F,sub,d,b⟩ := rich.matches size pr
  obtain ⟨G,sub',p,into,n⟩ := hit_match (by decide : 0 < 2)
    (fun e he => (rich e (sub he)).1) (fun e he => (fan e he).1) sub
    (Subset.rfl : R ⊆ R) d mat b length
  obtain ⟨K,kg,card⟩ := exists_subset_card_eq (show r ≤ G.card by exact_mod_cast n)
  rw [← card]
  refine lift rich fan (kg.trans sub') (by rwa [card]) (fun e he => into e (kg he)) ?_
  intro e he f hf ne
  exact clean (into e (kg he)) (into f (kg hf)) ((map_injective p.toEmbedding).ne ne)

end Pairs

end
end Ulam
