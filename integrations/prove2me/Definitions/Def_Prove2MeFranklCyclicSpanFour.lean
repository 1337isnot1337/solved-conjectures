import Mathlib

namespace Prove2MeFranklCyclicSpanFour

def Generated {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Finset (Finset V) :=
  F.powerset.image (fun T => T.biUnion id)

def frequency {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (x : V) : ℕ :=
  ((Generated F).filter (fun T => x ∈ T)).card

def SpanFour {n : ℕ} (B : Finset (Fin n)) : Prop :=
  ∃ a : Fin n, ∀ x ∈ B, ∃ j : Fin 4, x.val=(a.val+j.val)%n

end Prove2MeFranklCyclicSpanFour
