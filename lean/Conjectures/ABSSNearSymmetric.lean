import Conjectures.ABSSNearBall

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Board

open CliqueFreePacking

private theorem prob_member {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (E : Finset Ω) :
    Sampling.prob p E = chance p (fun x => x ∈ E) := by
  unfold chance Sampling.prob
  congr 1
  ext
  simp

/-- Group events depend only on proposals in a radius-three neighborhood.
Events at distance greater than six from A use no proposal read by A. -/
theorem local_lemma {T : Type} [Fintype T] {p : V → T → ℝ} {B d Q r : ℝ}
    (sh : Shape G B d Q) (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (good : V → (V → T) → Prop)
    (loc : ∀ A, G.Reads 3 A (good A))
    (rare : ∀ A, chance (law p) (fun ω => ¬good A ω) ≤ r)
    (budget : 4*((1+2*B*d)^6+1)*r ≤ 1) :
    ∃ ω, ∀ A, good A ω := by
  let D := ⌊(1+2*B*d)^6⌋₊
  have deg (A) : (G.ball 6 A).card ≤ D := Nat.le_floor (ball_card sh 6 A)
  refine Sampling.symmetric (ok:=good) (law_nonneg hp) (law_sum hs) (G.ball 6) D deg ?_ ?_
  · intro A U _ dis
    simp only [prob_member,mem_inter,Sampling.bad,mem_filter,mem_univ,true_and,Sampling.mem_avoid]
    refine law_independent hs (univ.filter fun z => G.reach 3 A (G.g z)) _ _ ?_ ?_
    · intro x y eq
      exact not_congr (loc A x y (fun z hz => eq z (mem_filter.mpr ⟨mem_univ _,hz⟩)))
    intro x y eq
    refine forall_congr' fun C => forall_congr' fun hc => loc C x y fun z hz => eq z ?_
    intro h
    exact disjoint_left.mp dis hc (mem_ball.mpr
      (reach_trans (mem_filter.mp h).2 (reach_symm hz)))
  · intro A
    simp only [prob_member,Sampling.bad,mem_filter,mem_univ,true_and]
    have d0 : 0 ≤ (1+2*B*d)^6 := by
      rw [show 6 = 3*2 by rfl,pow_mul]
      exact sq_nonneg _
    have upper : (D:ℝ) ≤ (1+2*B*d)^6 := Nat.floor_le d0
    refine le_trans ?_ budget
    exact mul_le_mul (by gcongr) (rare A) (chance_nonneg (law_nonneg hp) _) (by positivity)

end Board

end
end ABSS
