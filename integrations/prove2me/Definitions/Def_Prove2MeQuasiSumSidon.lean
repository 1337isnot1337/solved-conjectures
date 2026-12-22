import Mathlib

namespace Prove2MeQuasiSumSidon

def prefixSums (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  ((Finset.range N) ×ˢ (Finset.range N)).image fun p => a p.1 + a p.2

end Prove2MeQuasiSumSidon
