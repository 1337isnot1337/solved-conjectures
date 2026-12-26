import Mathlib

open scoped Classical

namespace Prove2MeJandhyalaFanGain

abbrev Coloring (n k : ℕ) := Fin n → Fin n → Option (Fin k)

variable {n k : ℕ}

noncomputable def edgeCount (P : Fin n → Fin n → Prop) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ P e.1 e.2).card

def IsPacking (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k))
    (j : Coloring n k) : Prop :=
  (∀ x y, j x y = j y x) ∧
  (∀ x y c, j x y = some c → H.Adj x y ∧ c ∈ L x ∧ c ∈ L y) ∧
  (∀ x y z c, j x y = some c → j x z = some c → y = z)

noncomputable def packingSize (j : Coloring n k) : ℕ :=
  edgeCount (fun x y => j x y ≠ none)

def IsMaximumPacking (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k))
    (j : Coloring n k) : Prop :=
  IsPacking H L j ∧ ∀ j' : Coloring n k, IsPacking H L j' → packingSize j' ≤ packingSize j

def missing (L : Fin n → Finset (Fin k)) (j : Coloring n k) (x : Fin n) (c : Fin k) : Prop :=
  c ∈ L x ∧ ∀ y, j x y ≠ some c

def inFan (L : Fin n → Finset (Fin k)) (j : Coloring n k) (x : Fin n) (c : Fin k) : Prop :=
  ∃ a : Fin k, missing L j x a ∧
    Relation.ReflTransGen (fun b d => ∃ y : Fin n, missing L j y b ∧ j x y = some d) a c

def sharedMissing (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k))
    (j : Coloring n k) (x y : Fin n) : Prop :=
  H.Adj x y ∧ ∃ c : Fin k, missing L j x c ∧ missing L j y c

noncomputable def d (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k))
    (j : Coloring n k) (x : Fin n) : ℕ :=
  (Finset.univ.filter (sharedMissing H L j x)).card

def conflict (H : SimpleGraph (Fin n)) (L : Fin n → Finset (Fin k))
    (j : Coloring n k) (x y : Fin n) : Prop :=
  H.Adj x y ∧ 0 < d H L j x ∧ 0 < d H L j y ∧
  (∃ c : Fin k, inFan L j x c ∧ inFan L j y c) ∧
  (∃ i : Fin k, j x y = some i ∧ ¬ inFan L j x i ∧ ¬ inFan L j y i)

end Prove2MeJandhyalaFanGain
