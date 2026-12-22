import Mathlib

namespace Prove2MeChromaticExtrema

open scoped Classical

noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card

def turan (r n : ℕ) : ℕ :=
  n.choose 2 - ((n % r) * (n / r + 1).choose 2 +
    (r - n % r) * (n / r).choose 2)

def eligible {n : ℕ} (r k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.CliqueFree (r+1) ∧ ¬ G.Colorable (r+k-1)

def eig {n : ℕ} (G : SimpleGraph (Fin n)) (x : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧
    ∀ i, (∑ j, if G.Adj i j then v j else 0) = x * v i

def correction (r k : ℕ) : ℕ := max (4*k-2*r) (16*k-10*r)

end Prove2MeChromaticExtrema
