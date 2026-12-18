import Conjectures.RohrbachLimit
import Conjectures.RohrbachPlacement

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- A finite relaxation with real, nonnegative weights. -/
def Recovery (C : ℝ) : Prop :=
  ∀ {n Q k : ℕ} {w : ℕ → ℝ}, 0 < n → 0 < Q → threshold 2 Q ≤ k →
    Weights n w → total n w < k → C ≤ (1+8/(Q:ℝ))^2 * ((k:ℝ)^2/n)

theorem Limit.recovery (h : Limit C) (hd : Dirichlet) (hl : Lifts 2) : Recovery C := by
  intro n Q k w hn hQ hk p hw
  have hu := (max_le_iff.mp hk).1
  have hx := p.place hd hn hQ hk hw
  exact h.via hn hQ ((hx.near hl).boost (by decide) hQ (by omega))

end
end Rohrbach
