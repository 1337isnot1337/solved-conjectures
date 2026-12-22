import Conjectures.PathPairLabel
import Conjectures.PathPairAccess
import Conjectures.PathPairWire

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W X : Type} {G H : SimpleGraph V} {x y a c : I → V} {r J : ℕ}

namespace Reserve

def bank (f : Fin 7 × W ↪ V) (p : X → W) (i : Fin 7) (x : X) : V := f (i,p x)

theorem bank_inj (f : Fin 7 × W ↪ V) {p : X → W} (hp : Injective p) (i : Fin 7) :
    Injective (bank f p i) :=
  fun _ _ h => hp (Prod.mk.inj (f.injective h)).2

theorem bank_key (f : Fin 7 × W ↪ V) (p : X → W) (i : Fin 7) (x : X) :
    label f (bank f p i x) = i := label_apply f _

def assembled (f : Fin 7 × W ↪ V) (G : SimpleGraph W) (p u : X → W) (A : V → Finset X) :=
  (copies G).map f ⊔ (wire (label f) A (bank f p) ⊔ wire (label f) A (bank f u))

theorem assembled_degree [Fintype V] [Fintype W]
    (f : Fin 7 × W ↪ V) (G : SimpleGraph W) {p u : X → W}
    (hp : Injective p) (hu : Injective u) {A : V → Finset X}
    (small : ∀ v, (A v).card ≤ r) (bound : ∀ x, (univ.filter fun v => x ∈ A v).card ≤ J) :
    (assembled f G p u A).maxDegree ≤ G.maxDegree + 14*(r+J) := by
  let E := (copies G).map f
  let T := wire (label f) A (bank f p)
  let B := wire (label f) A (bank f u)
  have e : E.maxDegree ≤ G.maxDegree := (max_map (copies G) f).trans (copies_degree G)
  have t : T.maxDegree ≤ 7*(r+J) := wire_degree _ (bank_inj f hp) small bound
  have b : B.maxDegree ≤ 7*(r+J) := wire_degree _ (bank_inj f hu) small bound
  have j : (T ⊔ B).maxDegree ≤ 14*(r+J) := (deg_union T B).trans (by omega)
  exact Main.join_bound (assembled f G p u A) E (T ⊔ B) rfl e j

end Reserve
end
end PathPair
