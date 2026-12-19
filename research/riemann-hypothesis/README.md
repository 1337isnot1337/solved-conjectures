# Riemann's Hypothesis

## Scope and status

The Riemann hypothesis asserts that every nontrivial zero (ho) of (zeta(s)) satisfies (Re(ho)=1/2). It is a named Millennium Prize problem and remains listed as active by the Clay Mathematics Institute ([official statement](https://www.claymath.org/millennium/riemann-hypothesis/)).

A November 2026 collection of papers and Lean code claims a proof, and a later arXiv manuscript gives a written reconstruction. These are recorded as unverified claims, not an accepted resolution: Clay's current status remains active, and no independent community validation or prize determination has occurred. A separate 2026 paper proving that more than two-thirds of zeros are simple and on the critical line is substantial progress, but is not RH.

## Prior art and established equivalents

The classical explicit-formula equivalence gives
[
pi(x)=operatorname{Li}(x)+O(sqrt{x}log x).
]
Thus RH is equivalent to a uniform square-root error bound, not merely to the prime number theorem. Li's criterion and Weil's positivity criterion provide other exact equivalent formulations.

The current primary-source screen checked the Clay statement, recent claimed-proof records, the (>2/3)-of-zeros result, and surveys of equivalent criteria. None supplies an independently accepted proof or counterexample.

## Exact unresolved gap

Known methods establish increasingly strong zero-free regions and show that a positive proportion of zeros lie on the critical line. The universal statement requires ruling out even one off-line nontrivial zero. In the prime-counting formulation, the gap is to improve unconditional error control to (O(sqrt{x}log x)) uniformly for all (x).

A valid argument must control the full explicit-formula contribution from every zero, including multiplicities and cancellations; finite zero tables or positive-proportion results are insufficient.

## Research checkpoint

The next non-numeric target is a source-audited proof of one exact equivalent criterion, preferably a uniform Weil/Li positivity statement with all limiting interchanges justified. The repository will distinguish theorem-level lemmas, conditional implications, and unverified proof claims.

**Conclusion:** Riemann's Hypothesis remains open in the official status record; current claimed resolutions are preserved as claims, not credited as proofs.
