# Review and sources for zero forcing in powers of grids

Gemini, Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3202)

## Exact target

[Aida Abiad, Mary Flagg, Sina Ghasemi Nezhad and Sjanne Zeijlemaker, *The Zero Forcing Number of Graph Powers*, Conjecture 12](https://arxiv.org/pdf/2610.03892v1#page=7), submitted on 2 October 2026. For $`b\ge1`$, $`k\ge1`$ and $`\ell\ge k+1`$ it states $`Z\big((P_b\mathbin{\square}P_\ell)^k\big)=bk`$. Proposition 11 of the paper proves the upper bound. The authors confirmed equality by computer for $`b\le3`$, $`k\le3`$ and $`\ell\le10`$. For $`k=1`$ they quote the classical value $`\min(b,\ell)`$, so the formula is meant for $`b\le\ell`$.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-power-zero-forcing/PROOF.md) proves the equality for all $`b\le\ell`$ and $`k\le\ell-1`$ and shows that it fails for all other admissible values. The value of the maximum nullity is not part of the conjecture.

## Who did what

Gemini found the proof, with the ellipse polynomial and the variation over matrices with fixed eigenvalues. Claude read that version in full and found no gap. Claude then rewrote it, replaced the asymptotic analysis of the Gram–Schmidt process by the implicit function theorem (Lemma 5), and wrote the exact checks.

## Proof review

An OpenAI Codex session that took no part in the work read the whole [proof page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-power-zero-forcing/PROOF.md) (SHA-256 `a07791423cc7f4b27feb2b883ca472873095c104f4b1deb6cfd9ee26406bc43c`) and passed it without changes. It checked these points.

- The odd residues modulo $`4\ell`$ give exactly $`k`$ distinct zeros in each row.
- The Gaussian binomial coefficients only involve exponents from 1 to $`k\lt\ell`$.
- The divided difference has exact degree $`k-p`$, including the case $`q=0`$.
- Every Jacobi matrix with the given spectrum occurs in the family, for every order of the eigenvalues in the limit.
- The perturbation with fixed spectrum has the stated leading term.
- One witness for each edge is enough, because the parameter domain is connected and the entries are analytic.
- The argument covers $`b=1`$, $`k=1`$ and $`k=\ell-1`$.

These are internal mathematical reviews by AI systems. The proof has not been refereed. It was later [formalized in Lean](FORMALIZATION.md).

## Computer checks

The proof uses no computation. [check_exact.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/grid-power-zero-forcing/check_exact.py) tests the statement in small cases with exact arithmetic.

- For all 112 triples with $`b\le\ell\le7`$ and $`k\lt\ell`$, it builds the matrix of the proof over a finite field. The entries vanish exactly at the pairs of distance more than $`k`$, and the nullity is $`bk`$.
- It excludes every smaller forcing set for $`(b,\ell,k)=(4,4,1)`$, $`(4,4,2)`$, $`(4,4,3)`$, $`(4,5,1)`$, $`(4,5,2)`$ and $`(5,3,2)`$. The grids with four rows lie outside the range computed in the source.

## Earlier work

- The [Omega Institute](https://github.com/the-omega-institute/trureturing/blob/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems/abiad-flagg-ghasemi-nezhad-zeijlemaker-2026-grid-power-zero-forcing.md) refuted the literal statement at $`(b,\ell,k)=(3,2,1)`$ in Lean in October 2026 and wrote that this does not settle a corrected conjecture for $`b\le\ell`$. A [Lean4Human entry](https://github.com/lean4human/L4H-20261209-003359-DA54-AbiadFlaggGhasemiNezhadZeijlemakerGridPowerZeroForcing) from 9 December 2026 reuses that refutation.
- Both parameters were known for $`b=1`$ and $`\ell\ge k+2`$ ([Proposition 7 of the source](https://arxiv.org/pdf/2610.03892v1#page=6)) and for $`k=1`$ ([AIM Minimum Rank – Special Graphs Work Group, 2008](https://doi.org/10.1016/j.laa.2007.10.009)). The inequality $`M\le Z`$ is from the same 2008 paper.

## Search for earlier resolutions

The author and the reviewer searched separately on 27 December 2026. Neither found an earlier proof for $`b\le\ell`$. Together they covered arXiv, all 2026 records on DataCite with zero forcing in the title, Hexagon, Palomar, the Omega tracker, Lean4Human, Formal Conjectures, open-math-agents, OpenAI’s manuscript index, the Justin Sun Prize pull requests, MathDB, Formalpedia, GitHub, web searches, and both branches, issues and pull requests of this repository. arXiv lists only version 1 of the source.

**Limits.** Semantic Scholar and OpenAlex did not return their lists of citing works. A bounded search cannot prove that no other solution exists.
