import Conjectures.SumCurveSharp
import Conjectures.PostageDirichlet

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
/-- Convergence for arbitrary integer cardinalities at a fixed positive
asymptotic density, with the finite-grid variational formula. -/
theorem pikhurko_discrete {k : ℕ → ℕ} (h : Density k c) :
    Tendsto (fun n => ratio n (k n)) atTop (𝓝 (curve c)) :=
  h.sumset_limit Postage.primes_in_progressions

/-- The sharp coefficient from finite probability vectors. The realizing
sequence is defined for every positive integer and has a genuine limit. -/
theorem sharp_discrete :
    (∀ U, QuasiSidon U → limsup (freq (sizes U)) atTop ≤ threshold) ∧
      ∃ U, QuasiSidon U ∧ Tendsto (freq (sizes U)) atTop (𝓝 threshold) := by
  obtain ⟨U,h,hf⟩ := construct Postage.primes_in_progressions
  exact ⟨fun _ => QuasiSidon.upper,U,h,hf.tends⟩

end
end SumCurve
