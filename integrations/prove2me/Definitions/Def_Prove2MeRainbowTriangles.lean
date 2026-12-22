import Mathlib

namespace Prove2MeRainbowTriangles

abbrev V (d : ℕ) := Fin (6*d+1)

def balanced (d : ℕ) (c : V d → V d → Fin 6) : Prop :=
  (∀ i j, c i j = c j i) ∧
  ∀ i a, (Finset.univ.filter fun j => i ≠ j ∧ c i j = a).card = d

def palette {d : ℕ} (c : V d → V d → Fin 6) (i j k : V d) : Finset (Fin 6) :=
  {c i j, c j k, c k i}

end Prove2MeRainbowTriangles
