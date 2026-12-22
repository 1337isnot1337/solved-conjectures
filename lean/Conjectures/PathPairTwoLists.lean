import Conjectures.PathPairSelection
import Conjectures.PathPairPortCap
import Conjectures.PathPairPricesEnd

/-! A fixed choice of both access lists is valid for every future
matching. The total number of terminals touched by an overloaded
port is small even when the matching is chosen after the lists. -/

namespace PathPair.Price
open Finset Real PCF
open scoped Classical
noncomputable section

variable {V X Y I : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype I]
  [Nonempty V] [Nonempty X] [Nonempty Y] [DecidableEq V] [DecidableEq X]
  [DecidableEq Y] [DecidableEq I] {r M D : ℕ} {δ : ℝ}

theorem lists (R : X → Y → Finset I) (C : I → ℕ) (t : ℝ)
    (s : Enough δ r M D (Fintype.card V) (Fintype.card I)
      (Fintype.card X) (Fintype.card Y)) :
    ∃ L : V → Fin r → X, ∃ K : V → Fin r → Y,
      Good R C M t δ L K ∧
      ((excluded L D).card:ℝ) ≤ δ*Fintype.card V ∧
      ((excluded K D).card:ℝ) ≤ δ*Fintype.card V := by
  let Ω := (V → Fin r → X) × (V → Fin r → Y)
  let B (w : Ω) := ¬Good R C M t δ w.1 w.2
  let f (w : Ω) := ((excluded w.1 D).card:ℝ) + (excluded w.2 D).card
  let u := δ*Fintype.card V
  have hδ := s.pos
  have hu : 0 < u := by unfold u; positivity
  have bound : avg f ≤ u/4 := by
    rw [show f = (fun w : Ω => ((excluded w.1 D).card:ℝ) + (excluded w.2 D).card) from rfl,
      avg_prod]
    simp only [avg_add,avg_const]
    have hx := (port_avg s.meanX).trans s.trimX
    have hy := (port_avg s.meanY).trans s.trimY
    unfold u
    linarith only [hx,hy]
  let E (w : Ω) := u < f w
  have hE : prob E ≤ 1/4 := by
    have lower := prob_markov f (by intro w; unfold f; positivity) E
      (b:=u) (fun _ h => le_of_lt h)
    exact le_of_mul_le_mul_left ((lower.trans bound).trans_eq (by ring)) hu
  have hB : prob B ≤ 1/4 := prob_bad_prices R C t s
  have good : ∃ w : Ω, ¬(B w ∨ E w) := by
    by_contra! h
    have one : prob (fun w => B w ∨ E w) = 1 := by simp [prob,h,avg_const]
    linarith only [one,prob_or B E,hB,hE]
  obtain ⟨w,hw⟩ := good
  have a : f w ≤ u := le_of_not_gt fun h => hw (Or.inr h)
  exact ⟨w.1,w.2,of_not_not (fun h => hw (Or.inl h)),
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans a,
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans a⟩

end
end PathPair.Price
