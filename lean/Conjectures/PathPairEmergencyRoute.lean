import Conjectures.PathPairReserveGraph
import Conjectures.PathPairIngress

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W X : Type} {G H : SimpleGraph V} {x y a c : I → V} {r J : ℕ}

namespace Reserve

theorem assembled_routes (f : Fin 7 × W ↪ V) {G : SimpleGraph W}
    {p u : X → W} {A : V → Finset X} {s t : I → X}
    (inj : Injective (Sum.elim x y)) (left : ∀ i, s i ∈ A (x i)) (right : ∀ i, t i ∈ A (y i))
    (paths : Routes G (p ∘ s) (u ∘ t)) :
    Routes (assembled f G p u A) x y := by
  choose j hj h' using (fun i => common (label f (x i)) (label f (y i)))
  let a (i : I) := bank f p (j i) (s i)
  let c (i : I) := bank f u (j i) (t i)
  have rt : Routes ((copies G).map f) a c := (copy_routes j paths).embed f
  have l (i : I) : allow (label f (x i)) (label f (a i)) := by
    unfold a
    rw [bank_key]
    exact hj i
  have r (i : I) : allow (label f (y i)) (label f (c i)) := by
    unfold c
    rw [bank_key]
    exact h' i
  exact attach rt inj (label f) (fun _ _ h => label_adj h) l r
    (fun i => Or.inl (wired (bank_key f p) (hj i) (left i)))
    (fun i => Or.inr (wired (bank_key f u) (h' i) (right i)))

end Reserve
end
end PathPair
