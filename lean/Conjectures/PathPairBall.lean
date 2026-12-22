import Conjectures.PathPairDefs

/-! A counting ball of radius s consists of the endpoints of all walks
of at most s steps from the center. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} {d s : ℕ}

def ball (G : SimpleGraph V) (s : ℕ) (x : V) :=
  univ.filter fun y => ∃ p : G.Walk x y, p.length ≤ s

theorem mem_ball : y ∈ ball G s x ↔ ∃ p : G.Walk x y, p.length ≤ s := by
  simp [ball]

theorem ball_swap (h : y ∈ ball G s x) : x ∈ ball G s y := by
  obtain ⟨p,len⟩ := mem_ball.mp h
  exact mem_ball.mpr ⟨p.reverse,by rwa [Walk.length_reverse]⟩

private theorem step (s : ℕ) (x : V) :
    ball G (s+1) x ⊆ insert x ((G.neighborFinset x).biUnion (ball G s)) := by
  intro y hy
  obtain ⟨p,hp⟩ := mem_ball.mp hy
  cases p with
  | nil => exact mem_insert_self _ _
  | @cons x z y adj p =>
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,(G.mem_neighborFinset _ _).mpr adj,
      mem_ball.mpr ⟨p,Nat.le_of_succ_le_succ hp⟩⟩)

theorem ball_bound (hd : 2 ≤ d) (cap : G.maxDegree ≤ d) (s : ℕ) (x : V) :
    (ball G s x).card + 1 ≤ 2*d^s := by
  induction s generalizing x with
  | zero =>
    have incl : ball G 0 x ⊆ {x} := by
      intro y hy
      obtain ⟨p,hp⟩ := mem_ball.mp hy
      cases p <;> simp_all
    simpa using Nat.add_le_add_right (card_le_card incl) 1
  | succ s ih =>
    have bound : ∀ y : V, (ball G s y).card ≤ 2*d^s-1 := fun y => by
      have := ih y
      omega
    have count : ((G.neighborFinset x).biUnion (ball G s)).card ≤ d*(2*d^s-1) := by
      refine card_biUnion_le.trans ((sum_le_sum (fun y _ => bound y)).trans ?_)
      rw [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ ((G.degree_le_maxDegree x).trans cap)
    have small := (card_le_card (step (G:=G) s x)).trans (card_insert_le _ _)
    have eq : d*(2*d^s-1)+d = 2*d^(s+1) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by have := ih x; omega),pow_succ]
      ring
    omega

end
end PathPair
