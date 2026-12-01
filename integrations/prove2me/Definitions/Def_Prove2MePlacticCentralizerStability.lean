import Mathlib

namespace Prove2MePlacticCentralizerStability

inductive Knuth : List ℕ → List ℕ → Prop where
  | first (a b : List ℕ) (x y z : ℕ) (hxy : x ≤ y) (hyz : y < z) :
      Knuth (a ++ [x,z,y] ++ b) (a ++ [z,x,y] ++ b)
  | second (a b : List ℕ) (x y z : ℕ) (hxy : x < y) (hyz : y ≤ z) :
      Knuth (a ++ [y,x,z] ++ b) (a ++ [y,z,x] ++ b)

def Commutes (u v : List ℕ) : Prop :=
  Relation.EqvGen Knuth (u ++ v) (v ++ u)

def power (u : List ℕ) (k : ℕ) : List ℕ := (List.replicate k u).flatten

def cutoff (u : List ℕ) : ℕ :=
  let m := u.foldl max 0
  m*(m+1)/2+2

end Prove2MePlacticCentralizerStability
