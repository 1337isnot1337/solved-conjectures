import Conjectures.GilbreathPrimeWindowSieve.Consequences
import Conjectures.GilbreathPrimeWindowSieve.Lacunary
import Conjectures.GilbreathPrimeWindowSieve.Witness

/-!
# Gilbreath's conjecture: interior prime windows

Formalization of `results/gilbreath-prime-window-sieve` (README and PROOF). Indexing is
`nthPrime i = Nat.nth Nat.Prime i` (so `nthPrime 0 = 2`); the written condition `i ≥ 2` is
`i ≥ 1` here. `arr r i` is the normalized odd-prime-gap array `a_i^{(r)}`.

Main results (in the submodules):

* `sieve_bound` (Sieve): the upper bound at distinct right endpoints, assuming the cited
  Selberg upper-bound sieve for prime tuples (`SelbergPrimeTupleUpperBound`);
* `block_fraction_bound`, `two_valued_fraction_bound`, `typical_entry_large` (Consequences):
  its consequences for small and two-valued row blocks, under the same hypothesis;
* `lacunary_windows` (Lacunary): arbitrarily large exact lacunary windows, assuming
  Theorem 1 of Banks–Freiberg–Turnage-Butterbaugh (`BFTConsecutivePrimesInTuples`);
* `readme_witness` (Witness): unconditional, kernel-checked finite witness of the README,
  969 consecutive primes from `1693182318736717` to `1693182318771707` with entry `4` at
  depth `968` of their absolute-difference triangle.

Nothing here concerns the left diagonal (Gilbreath's conjecture itself), and Delaveau's
reported verification below `10^16` is not formalized.
-/

namespace GilbreathPrimeWindowSieve

/-- **No uniform smallness at a fixed depth.** Assuming Theorem 1 of
Banks–Freiberg–Turnage-Butterbaugh, for every depth `r ≥ 1`, modulus `q ≥ 1` and bound `A`,
infinitely many starts `i ≥ 1` have a depth-`r` entry that is at least `A` and divisible
by `q`. -/
theorem infinite_large_divisible_entries (hBFT : BFTConsecutivePrimesInTuples) (r q : ℕ)
    (A : ℤ) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    {i : ℕ | 1 ≤ i ∧ A ≤ arr r i ∧ (q : ℤ) ∣ arr r i}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨i, hN, hi, hA, hd, -⟩ :=
    lacunary_windows hBFT (r + 1) q A (by omega) hq (N + 1)
  exact ⟨i, ⟨hi, hA r 0 (by omega), hd r 0 hr (by omega)⟩, by omega⟩

end GilbreathPrimeWindowSieve
