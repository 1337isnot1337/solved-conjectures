import Mathlib

namespace Prove2MePlacticCentralizerMode

inductive Knuth : List ℕ → List ℕ → Prop where
  | first (a b : List ℕ) (x y z : ℕ) (hxy : x ≤ y) (hyz : y < z) :
      Knuth (a ++ [x,z,y] ++ b) (a ++ [z,x,y] ++ b)
  | second (a b : List ℕ) (x y z : ℕ) (hxy : x < y) (hyz : y ≤ z) :
      Knuth (a ++ [y,x,z] ++ b) (a ++ [y,z,x] ++ b)

def CentralizesOne (w : List ℕ) : Prop :=
  Relation.EqvGen Knuth (w ++ [1]) ([1] ++ w)

noncomputable def packedCount (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Fin n → Fin k =>
    Function.Surjective f ∧ CentralizesOne (List.ofFn (fun i => (f i).val+1)))).card

noncomputable def row (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => (packedCount n (k+1) : ℤ) - row n k

end Prove2MePlacticCentralizerMode
