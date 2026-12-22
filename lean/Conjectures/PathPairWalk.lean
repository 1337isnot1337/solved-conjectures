import Conjectures.PathPairEmbed

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} {b d n Q m : ℕ} {N : ℕ → W → W}

theorem chain_walk {G : SimpleGraph W} (p : ℕ → W)
    (h : ∀ j < n, G.Adj (p j) (p (j+1))) :
    ∃ u : G.Walk (p 0) (p n), ∀ e ∈ u.edges, ∃ j < n, e = s(p j,p (j+1)) := by
  induction n with
  | zero => exact ⟨.nil,by simp⟩
  | succ n ih =>
    obtain ⟨u,r⟩ := ih (fun j hj => h j (by omega))
    refine ⟨u.append (h n (by omega)).toWalk,?_⟩
    intro e he
    rw [Walk.edges_append,Adj.edges_toWalk,List.mem_append,List.mem_singleton] at he
    rcases he with a|a
    · obtain ⟨j,hj,c⟩ := r e a
      exact ⟨j,by omega,c⟩
    exact ⟨n,by omega,a⟩

theorem chain_routes {G : SimpleGraph W} (p : ℕ → I → W) (l : W → ℕ)
    (hl : ∀ j ≤ n, ∀ i, l (p j i) = j)
    (ha : ∀ j < n, ∀ i, G.Adj (p j i) (p (j+1) i))
    (hi : ∀ j < n, Injective (fun i => (p j i,p (j+1) i))) :
    Routes G (p 0) (p n) := by
  choose u hu using (fun i => chain_walk (fun j => p j i) (fun j hj => ha j hj i))
  refine Routes.of_walks u ?_
  intro i k ne e a b
  obtain ⟨j,hj,rfl⟩ := hu i e a
  obtain ⟨m,hm,r⟩ := hu k _ b
  rcases Sym2.eq_iff.mp r with ⟨x,y⟩|⟨x,y⟩
  · have eq : j = m := (hl _ hj.le i).symm.trans ((congrArg l x).trans (hl _ hm.le k))
    subst m
    exact ne (hi j hj (Prod.ext x y))
  · have c : j = m+1 := (hl _ hj.le i).symm.trans ((congrArg l x).trans (hl _ hm k))
    have r : j+1 = m := (hl _ hj i).symm.trans ((congrArg l y).trans (hl _ hm.le k))
    omega
end
end PathPair
