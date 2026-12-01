import Mathlib

namespace Prove2MePatternRankUnimodality

def IsPermutation (p : List ℕ) : Prop := p.Perm (List.range p.length)

def Pattern (p q : List ℕ) : Prop :=
  ∃ f : Fin p.length → Fin q.length, StrictMono f ∧
    ∀ i j, p.get i < p.get j ↔ q.get (f i) < q.get (f j)

def directSum (p q : List ℕ) : List ℕ := p ++ q.map (p.length + ·)

def layered (v : List ℕ) : List ℕ :=
  v.foldl (fun p n => directSum p (List.range n).reverse) []

def pointed (v : List ℕ) : List ℕ :=
  let p := layered v
  p.length :: p

def lowerEndpoint : List ℕ :=
  (List.replicate 1627 (pointed (List.replicate 33 2))).foldl directSum
    (pointed ((List.replicate 8 [1,1,1,2]).flatten ++ [1]))

def upperEndpoint : List ℕ :=
  (List.replicate 1628 (pointed (List.replicate 33 2))).foldl directSum
    (pointed ((List.replicate 8 [1,1,1,2]).flatten ++ [1]))

noncomputable def rankCount (p q : List ℕ) (r : ℕ) : ℕ :=
  Nat.card {v : List ℕ // IsPermutation v ∧ v.length = p.length + r ∧ Pattern p v ∧ Pattern v q}

end Prove2MePatternRankUnimodality
