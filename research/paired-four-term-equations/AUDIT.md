# Scope, prior work and checks

[Proof](PROOF.md) · [Overview](README.md) · [Reproduction](check_pairs.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1871) · [Initial argument](https://github.com/1337isnot1337/solved-conjectures/issues/1871#issuecomment-7652951052)

## Source match

Dingding Dong, Nitya Mani, Huy Tuan Pham and Jonathan Tidor, *On monochromatic solutions to linear equations over the integers*, [Electronic Journal of Combinatorics 33(4) (2026), P4.46](https://doi.org/10.37236/14013), [Question 11, p. 13](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=13) and [Definition 4, p. 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=4). Compare [arXiv:2410.13758v2, Question 5.3](https://arxiv.org/pdf/2410.13758v2). The digests of both PDFs are recorded in the [source audit for the adjacent odd-length question](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/odd-linear-equations/AUDIT.md).

The source uses the weighted sum over ordered solutions, with repeated coordinates included. Commonness asks for the exact inequality at **every** sufficiently large size and every weighting. The large-ratio proof addresses this quantifier directly. Using a negative continuum direction to disprove commonness is easier because one can fix a perturbation and transfer a strict saving. The source's sufficient operator obstruction applies in that direction only.

The result is partial on Question 11. The remaining ratios and the wider class in Question 10 are open in this work. OpenAI Codex for Cinna Davis's collection, 12 December 2026. Author audit only, no independent mathematical review, external refereeing or Lean verification.

## Earlier results and bounded priority search

* [Costello and Elvin, Appendix A](https://arxiv.org/pdf/2103.03350v2) establish commonness in the equal-magnitude case. Dong, Mani, Pham and Tidor prove uncommonness at ratio 2 and discuss the lack of a uniform classification for small and large ratios. We claim no priority for either known case.
* The [finite-field classification](https://arxiv.org/abs/1910.06436) concerns a different domain. [Wijaya](https://arxiv.org/pdf/2501.17136) treats several colors and implications of two-color uncommonness. [Frederickson and Yepremyan](https://arxiv.org/abs/2610.02177) treat generic solutions in sets. Neither of the two citing papers returned by Semantic Scholar for the DOI supplied the required interval classification.
* The [interval-limit result](https://github.com/1337isnot1337/solved-conjectures/issues/1850) concerns convergence. The [odd-length study](https://github.com/1337isnot1337/solved-conjectures/issues/1862) addresses a different conjecture in this same paper. Neither would establish a nonnegative quadratic form on every large finite grid for unequal paired coefficients.

On 12 December 2026 the search of main `c568ea65d` and research `9a18b679a`, issue and PR bodies, comments and reservations found only the adjacent studies above. Queries used the authors, identifiers, both versions' question numbers, commonness over the integers, paired or symmetric coefficients, four-term equations, positive semidefiniteness, the two-coefficient equation and arithmetic Ramsey multiplicity. We used the overlapping source and venue review in the odd-length audit, adding targeted searches for these even equations. We checked DataCite including Zenodo records, Crossref, arXiv and journal versions, citing records, indexed author and web searches, Omega, Principia, Lee Marshall, GitHub repositories and PRs including Open Math Agents and prize submissions, Mathlib and other formal-library listings, Hexagon, Palomar, the OpenAI manuscript index and indexed problem, result and forum listings. No earlier general resolution or uniform ranges as above were found. Some direct author URLs, OpenAlex and MathDB requests were unavailable or rate-limited. Renewed arXiv API requests timed out or were rate-limited. Indexed search and path checks have limited coverage.

## Points checked in the argument

1. **Factors in the expansion.** The cross term at zero difference has multiplicity four. Positive and negative differences are both counted. Symmetry can be imposed for testing positivity because the two autocorrelation forms are positive and commute with reflection.
2. **Sine chain.** The alternating sign is between successive distinct frequencies. Every shifted sine agrees with itself, but its truncation at the interval boundaries must still be counted. The extra two jumps of the amplitude occur at common zeros. Taking the high-frequency limit first avoids any assumption about simultaneous equidistribution of a lengthening chain.
3. **Boundary terms.** The residue totals in (4) need not vanish. The last $`b`$-block is padded by zeros and the sum of the long-step samples differs from zero by exactly the residue correction in (6). The other width is handled by interpolating two integer window energies, retaining both the left and right end windows.
4. **Chains.** For a class of length $`m`$ the interior prefixes are exactly $`1,\ldots,m-1`$. The two boundaries are opposite after centering separately in that class. Every edge is counted once, and the two centered boundary values outside the chain sums are restored before interpolation.
5. **Trace.** The interpolated primitive has opposite endpoint values. Extending with a sign flip makes the energy periodic, so the cyclic trace estimate remains valid if a sample lies exactly at $`n`$. The final margin is strict and absorbs the uniform error in (6).

Run `python3 -I -B -O check_pairs.py`. The checker uses exact arithmetic and explicit exceptions. It independently groups solutions by equal values of $`ax+by`$, comparing the resulting quadratic form with the two autocorrelations and cross term. It checks 350,697 ordered solutions across 276 direct grids, 20 longer grids with different residues, the absolute row bounds through 100 interior vertices, the cubic and the rational margins. The long-grid tests exercise the inequalities on sample vectors. The general positivity and negativity arguments are analytic.


## Ratio-four supplement

[Additional proof](RATIO-FOUR.md) · [Period vector](cycle320.txt) · [Verifier](check_cycle.py) · [First certificate](https://github.com/1337isnot1337/solved-conjectures/issues/1871#issuecomment-7653444183).

The distinction is between Definition 4 as written and the statement about asymptotic minimization just beneath it. We interpret asymptotic optimality as convergence of the minimum fraction to the random benchmark. For this part we also searched the exact equation at ratio four, asymptotic commonness of linear equations, the kernel and positive semidefiniteness, weighted commonness versus asymptotic density, and the authors together with those terms. No previous matching separation was found in the bounded search on 12 December 2026.

The operator formula on pp. 7–8 is for the real interval. In the asymptotic lower bound, the residue matrices removed by averaging are positive semidefinite, and the cross term uses primitives with a uniform Lipschitz bound. The finite certificate uses a varying perturbation size, with a loss that vanishes in the normalized density. It concerns the exact weighted definition. It does not give actual two-colorings with a fixed relative improvement at ratio four.

Run `python3 -I -B -O check_cycle.py`. The standard-library program checks reflection, both matrix inversions, all three period sums and the finite energy on four grids. The grid of length 202,240 has quadratic value $`-12`$. The proof uses only the period sums and a uniform bounded error to get arbitrarily large counterexamples. The numbers in the file are a fixed certificate, independent of the eigenvalue search used to find them.

## Complete classification under divisibility

[Integer-ratio proof](INTEGER-RATIOS.md) · [Positive definiteness](check_integers.py) · [Matrix expansion](check_assembly.py).

For the additional cases we repeated searches for commonness of the paired equation with coefficients 1 and $`b`$, monochromatic additive quadruples, interval commonness and classification with the source paper's names or identifier on 12 December 2026. These returned the source, related work and three-variable results. We did not locate this divisibility classification. The essential unrestricted question still includes nonintegral ratios.

The transfer polynomial was found by testing inequalities on frequencies and then testing the actual remainder classes. No floating-point estimate is used in the proof. In particular, the matrix includes **both** shifts $`N,N+1`$ with the exact weights of the remainder and retains the partial final residue block. The mass term uses the difference of the endpoint vectors. An argument using only zero-mean perturbations would have left a gap in the positive direction.

Run `python3 -I -B -O check_integers.py` and `python3 -I -B -O check_assembly.py`. The first program verifies the tridiagonal inversions and both positive definite forms for all 115 base lengths. The second expands the quadratic form a second way, by taking squared differences directly, compares every entry to the assembled matrix, and checks one insertion including all boundary couplings in each base case. The unlimited insertion step is proved in Section 4. These are reproducible computer-assisted checks of a written argument by its author.

## Uniform range for arbitrary denominators

[Proof from ratio 233/40](STRIPS.md) · [Exact inequalities](check_strips.py) · [Second matrix expansion](check_strip_assembly.py).

This is a stronger partial result on the same question. Its hypotheses and count are unchanged. After the integer-ratio argument the issue was how to control two column lengths, each occurring arbitrarily often, together with both junctions and the final incomplete block. The new argument first takes a Fourier upper bound independent of the denominator and then verifies a positive matrix for two independent insertions. Ignoring the phase in the frequency average gave too much loss just above ratio 6. For that range the estimate retains the average of the shifted and unshifted cyclic sums. The two boundary corrections in (7) come from zero extension of the sampled vector, while the auxiliary vector varies on the whole line. The distinction between $`W_L`$ and the whole-line multiplier is used both in the endpoint estimate and in (10).

Run `python3 -I -B -O check_strips.py` and `python3 -I -B -O check_strip_assembly.py`. The tests cover 11 parameter rows, 14 base matrices up to dimension 387 and 28 single insertions. The second program uses squared differences to compute the entries independently of the diagonal formula. It checks both ways of lengthening the matrix. Positivity at all subsequent lengths follows from the proof. The exact arithmetic does not depend on finding an optimum for any of the parameters. All calculations are author checks. The interval below $`233/40`$ still contains unclassified nonintegral ratios, so there is no claim to resolve Question 11 in full.

## 12 December, uniform weighted counterexamples through 4.04

The [packet argument](PACKETS.md) retains the exact ordered, repeated-coordinate, weighted definition. It covers all denominators and overlaps the frequency construction at 3.925. Counterexamples on an unbounded subsequence suffice. At ratio four the [separate asymptotic theorem](RATIO-FOUR.md) rules out a uniform saving, so there is no such inference from the negative finite forms.

I checked the endpoint conventions and the two residue-class identities in the lift. The packets are averaged on cells before concatenation. A translate by the full step in the second square preserves its phase even outside the original support. The additional level below the first ensures that a sample from that level cannot pair at the wrong center. Reflection takes the primitive to its negative, which makes the actual perturbation symmetric. These properties are needed for the signs and factors of two in the cross term.

The [checker](check_packets.py) reads the [weights](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/paired-four-term-equations/packets.txt) directly and uses integer coefficients and rational breakpoints. Its 43, 30 and 758 pieces include every endpoint, also when atoms coincide. The spectral search was only a way to find the data. This is an author audit without independent review. The general nonintegral range above 4.04 and below 5.825 is still open in this work.
