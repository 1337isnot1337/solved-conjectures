import WildFourRainbow
import WildFourMass

/-!
# Rooted repetitions and links on ordinary vertices

An occurrence of a triple is a matching pairing its four points with
the root included. The support links ignore multiplicities.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V]

def cliques (A : Finset V) (N : V → Finset V) (k : ℕ) : Finset (Finset V) :=
  (A.powersetCard k).filter fun B => ∀ u ∈ B, ∀ v ∈ B, u ≠ v → v ∈ N u

variable [Fintype V] [Fintype C] (F : Factorization V C) (z : V)

def pool (z : V) : Finset V := univ.erase z

def wt (T : Finset V) : ℕ := (F.doubles (insert z T)).card

def faces (Q : Finset V) : Finset (Finset V) :=
  (Q.powersetCard 3).filter fun T => 0 < wt F z T

def occ (Q : Finset V) : ℕ := ∑ T ∈ Q.powersetCard 3, wt F z T

def repeatAt (T : Finset V) : ℕ := wt F z T - 1

def reps : ℕ := ∑ T ∈ (pool z).powersetCard 3, repeatAt F z T

def nb (x y : V) : Finset V :=
  ((pool z).erase x).filter fun a => a ≠ y ∧ 0 < wt F z {x,y,a}

def centres (G : Finset V) : Finset V :=
  G.filter fun x => G.erase x ∈ cliques ((pool z).erase x) (nb F z x) 4

def triangles : ℕ :=
  ∑ x ∈ pool z, (cliques ((pool z).erase x) (nb F z x) 3).card

def fours : ℕ :=
  ∑ x ∈ pool z, (cliques ((pool z).erase x) (nb F z x) 4).card

def count (k : ℕ) : ℕ :=
  (((pool z).powersetCard 4).filter fun Q => (faces F z Q).card = k).card

def clear (k : ℕ) : ℕ :=
  (((pool z).powersetCard 4).filter fun Q =>
    (faces F z Q).card = k ∧ (F.doubles Q).card = 0).card

def heavy : ℕ :=
  ∑ G ∈ (pool z).powersetCard 5, if 2 ≤ (centres F z G).card then (centres F z G).card else 0

end WildFour.Factorization.Rooted
