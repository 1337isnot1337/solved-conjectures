import Conjectures.Erdos1032JoinNeighbors

/-! The new bridge restores the degree of the unmerged endpoint. A second neighbor in the other factor restores the degree at the shared vertex. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {V W D : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph D}
  {x y a b : V} {u v : W}

namespace Glue

variable [Fintype V] [Fintype W] [Fintype D] (s : Glue D x u)

theorem left_degree (e : G.Adj x y) (w : H.Adj u v) (two : 2 ≤ H.degree u) (a : V) :
    G.degree a ≤ (s.joined G H y v).degree (s.L a) := by
  by_cases p : a = x
  · subst a
    obtain ⟨z,adj,diff⟩ := extra_neighbor H u v two
    apply transfer_degree s.L (fun _ _ keep => s.left keep) _ (s.R z)
      (fun b eq => adj.ne (s.only b z eq).2.symm)
    intro _ _
    rw [s.bond]
    refine s.right ⟨adj,?_⟩
    rintro (⟨_,a⟩|⟨a,_⟩)
    · exact diff a
    exact w.ne a
  apply transfer_degree s.L (fun _ _ keep => s.left keep) _ (s.R v)
    (fun b eq => w.ne (s.only b v eq).2.symm)
  rintro _ (⟨q,_⟩|⟨q,_⟩)
  · exact False.elim (p q)
  rw [q]
  exact s.bridge e.ne

theorem degree {m : ℕ} (large : 4 ≤ m) (e : G.Adj x y) (w : H.Adj u v)
    (l : ∀ a, m ≤ 2*G.degree a) (r : ∀ b, m ≤ 2*H.degree b) (p : D) :
    m ≤ 2*(s.joined G H y v).degree p := by
  rcases s.all p with ⟨a,rfl⟩|⟨b,rfl⟩
  · have two := r u
    exact (l a).trans (Nat.mul_le_mul_left _ (s.left_degree e w (by omega) a))
  have two := l x
  have h := s.flip.left_degree w e (by omega) b
  rw [s.reversed] at h
  exact (r b).trans (Nat.mul_le_mul_left _ h)

end Glue

end
end Erdos1032.Join
