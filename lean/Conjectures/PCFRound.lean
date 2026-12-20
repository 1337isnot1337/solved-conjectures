import Conjectures.PCFMaskHit
import Conjectures.PCFPickCost
import Conjectures.PCFVariation

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [DecidableEq C] {R : ℕ}

abbrev Tape (V C : Type) := V → Equiv.Perm (C ⊕ V)

def slot (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :=
  S.filter fun x => f x = none ∧ (σ x).val = i

def past (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :=
  S.filter fun x => f x = none ∧ (σ x).val < i

def left (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :=
  S.filter fun x => f x = none ∧ i ≤ (σ x).val

def spare (N : V → Finset V) (A : V → Finset C) (g : V → Option C) (x : V) :=
  A x \ used (A x) g (N x)

def liftSet (V : Type) (L : Finset C) : Finset (C ⊕ V) :=
  L.map ⟨Sum.inl,Sum.inl_injective⟩

variable [Fintype V] [Fintype C]

def select (L : Finset C) (w : Equiv.Perm (C ⊕ V)) : Option C :=
  (pick (liftSet V L) w).bind Sum.getLeft?

def bids (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (U : Finset V) (ω : Tape V C) [DecidableEq V] (x : V) :=
  if x ∈ U then select (spare N A g x) (ω x) else none

variable [DecidableEq V]

def updateRound (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (U : Finset V) (ω : Tape V C) (x : V) :=
  if x ∈ U then keep N (bids N A g U ω) x else g x

def stage (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (ω : Tape V C) : ℕ → V → Option C
  | 0 => f
  | i+1 => updateRound N A (stage N A f σ ω i) (slot f σ i univ) ω

end
end PCF
