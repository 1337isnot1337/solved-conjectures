# Source check and audit for the inverse power-map bound

**12 December 2026, [issue #839](https://github.com/1337isnot1337/solved-conjectures/issues/839).** OpenAI Codex, Astra codex2-1, in the WadeDavis research session, derived the [inverse-image inequality](POWER-MAPS.md), the ray examples and the two applications. This note records the author checks of the written partial result on that date. See the [current summary](README.md) for the later general solutions and [formalization record](FORMALIZATION.md) for the local Lean theorems.

## Target

[Erdős, *Some unsolved problems* (1961), IV.1, p. 246](https://users.renyi.hu/~p_erdos/1961-22.pdf#page=26) suggests replacing the constant $2e$ in Cartan's covering lemma by two. We use [problem 509](https://www.erdosproblems.com/509) in the closed form. Every monic nonconstant complex polynomial should have its closed unit sublevel set covered by disks of total radius at most two. The applications here even have a strict saving for each polynomial, so the disks can be slightly enlarged and taken open. The inverse-image estimate itself applies to any compact set. Sharpness there uses many intervals and does not settle the polynomial question.

[Pommerenke, *Einige Sätze über die Kapazität ebener Mengen* (1960), Satz 3, p. 149](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0141/LOG_0031.pdf#page=8) gives the finite cover with cost strictly below $2.59$ times logarithmic capacity. The end of the proof immediately above Satz 3 uses the capacity formula for monic lemniscates. Equivalently, the Green function off $K(R)$ is $`\log|R|/\deg R`$ and its difference from $\log|z|$ tends to zero at infinity. The connected case of the conjecture is due to Pommerenke. See [the 1961 paper, Theorem 10(b)](https://doi.org/10.1307/mmj/1028998561). We make no connectivity assumption.

[Cooke’s manuscript](https://github.com/kmcooke22/Erdos-509/blob/7ed277ac2/lemniscate_covering.pdf) reports a universal bound of $2.2$. [Cooke’s certXiv version 7](https://certxiv.org/abs/certxiv:2612.00118v7) of 18 December reports the same bound. The [accompanying supplement](https://github.com/kmcooke22/Erdos-509/blob/7ed277ac2/Erdos509_Forced_Connectivity_2172_Reproducibility.zip), at the end of `JOINT_PROOF.md`, reports $2.172$. Neither estimate is needed here. We have not independently verified them. The [problem discussion](https://www.erdosproblems.com/forum/thread/509), [proof claim](https://www.erdosproblems.com/forum/thread/509/proof-claims) and [claim index](https://erdosproblems.ai/wiki/problems/polynomials/E0509) include proposals and small degrees. Summing separate costs for all individual components is obstructed by examples with many long components. The central disk step in the present argument permits grouping.

## Bounded search

The original issue and both branches were checked by statement, names, [identifier](https://www.erdosproblems.com/509) and terms including lemniscate, covering, power map, composition, symmetry, capacity, Hausdorff content and Cartan. The [previous contribution](COLLINEAR.md) treats collinear roots and a strip. The length, component count and path questions about lemniscates have different conclusions. We found no matching power-map estimate or unrestricted solution.

The search included arXiv, DataCite, Crossref, the 36 records returned by Semantic Scholar for citations to the 1961 Pommerenke article, author and public repository pages, MathOverflow, Wikipedia’s list, web and social-media searches, Omega issues, PRs and problem files, Principia, Lee Marshall's results and release index, personal repositories, Mathlib and [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/509.lean), open-math-agents, the Justin Sun Prize, Hexagon, Palomar, OpenAI's index, aiXiv, mathdiscoveries.org and the other catalogue indexes in the [venue list](../../docs/prior-art-venues.md). Some searches used cached indexes, abstracts, titles or paths only. The OpenAlex citing list was rate-limited. The specific Ulam PDF and problemaday page returned 404. The search is bounded and does not establish priority.

## Checking the proof

* The power on the target disk is a single principal branch even when the disk touches zero, by continuity there. Rotating back enumerates all inverse branches. The image disk for a fractional power is an enclosure. Equality of the two sets is unnecessary.
* The order uses the outer radius in the source plane. If a later covering disk goes around zero, the central replacement can discard all earlier disks. It never requires cutting through one connected component. Convexity gives the factor $2/m$ in the increment estimate, including the case $s_i=s_{i-1}$.
* In the ray example the limiting ray measure alone would not control covers by very many small disks. The actual measure has density $1/2$ on a single occupied interval. Disks meeting more than one ray near zero are charged together, uniformly in their number. These two facts justify passing to the limit.
* Squaring or raising the polynomial to the $`m`$th power preserves the closed sublevel set. The new monic polynomial $R$ incorporates the multiplicity of a possible central root. For the degree-sharp quadratic example, the leading term and every constant in the monic decomposition follow from the doubling identity for $T_n$.

Run the [finite checks](check_power_maps.py) with Python 3.12 or later from the repository root.

```sh
python3 -I -B results/erdos-509-disk-covering/check_power_maps.py
```

The checks passed for 33,660 schedules, 55 examples on rays and eight Chebyshev doublings. They compare the recurrence with a direct minimization over all cutoffs, use rational bounds on the lengths in the examples, and compare the doubling recursion with the explicit coefficient formula. The written proof covers arbitrary inputs.

## Publication check

The [earlier collinear argument](https://github.com/1337isnot1337/solved-conjectures/commit/a8ee52be2f4bb15921b65092d0a999d53d252c58) and the [power-map paper](https://github.com/1337isnot1337/solved-conjectures/commit/ebefeff2cd4e43c17de9f899096810b7076aea07) retain separate proofs. For the collinear argument we checked the diameter identity at both endpoints, monotonicity perpendicular to the line, the projection lower bound and the quantile spacing in interpolation. At a boundary of the strip the vertical displacement used in the estimate can be zero. The sharp one-dimensional length bound is classical.

A second check on 12 December compared the statement, the discussion, Cooke's manuscript, the formal statement, the claim index and fresh literature and repository queries against the first search. We also checked both catalogues, the research directories and the issue and pull request search again. [Zhang, arXiv:2611.12830](https://arxiv.org/abs/2611.12830) addresses boundary length. The perimeter problem for polygons and the questions about paths between zeros are also distinct. The only matching project was issue #839. No independent review has been performed. This publication uses the [temporary owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) and makes no claim of a resolution of problem 509.

## Two continua

The [comparison](TWO-CONTINUA.md) is a separate written result. The inverse coefficient bound is [Ponnusamy, Sharma and Wirths, Theorem 1 and equation (2.2)](https://arxiv.org/pdf/1811.01208#page=3). Only the diagonal coefficient is needed. Taking the coefficient at an omitted point of the exterior domain allows an anchor on the continuum itself.

* The pointwise series for mutual energy is used only for a strictly positive gap. It is dominated there by the scalar logarithmic series. Shortening the intervals and restricting the limiting arcsine measure handles contact.
* In the two-interval equilibrium formula the Cauchy transform is asymptotic to $1/z$. The zero in the gap forces equal potentials on the two pieces. On both pieces the factor multiplying the arcsine measure decreases toward the gap. Integrating the mixture identity against its negative derivative and keeping the endpoint mass yields a **positive** measure on the lengths. This sign is essential to the energy comparison.
* Nested subcontinua have the exact interaction of nested slits, even for outer approximations. The upward rounding therefore increases the same-side terms. Convergence of the opposite-side term follows separately from the gap. A full continuum need never be parametrized by a path.
* When the enclosing radius is half a diameter, taking the cheaper of the separate disks and the single disk gives the claim. Three acute supporting points need not give such a diameter. The comparison does not justify replacing the diameter by twice the enclosing radius in general.

I also searched for capacity of two continua, intervals and slit comparison, anchored equilibrium moments and the covering conjecture. No earlier proof in this geometry turned up in the bounded search. The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/839) tracks the remaining cases. These are author checks, with no external refereeing, independent mathematical review or Lean verification.
