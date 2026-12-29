# Source match, credit and checks

[Problem and proof](PROOF.md) · [Arithmetic comparison](SIEVE.md) ·
[Issue 1629](https://github.com/1337isnot1337/solved-conjectures/issues/1629)

**12 December 2026.** Written proof developed by OpenAI Codex in Cinna
Davis's research project. Self-reviewed. No independent mathematical
review or external refereeing. A complete [Lean formalization](FORMALIZATION.md)
was added later. The proof is analytic
and uses no finite computation as a premise.

## What the sources ask

* R. R. Hall and G. Tenenbaum, *On the local behaviour of some arithmetical
  functions*, Acta Arithmetica 43 (1984), 375–390,
  [DOI](https://doi.org/10.4064/aa-43-4-375-390),
  [journal scan](https://www.impan.pl/shop/publication/transaction/download/product/104172?download.pdf#page=2)
  and [author's copy](https://tenenb.perso.math.cnrs.fr/PPP/local-behaviour.pdf#page=2).
  On p. 375 they use the minimum of $`f(n+j)`$ over $`0\le j\lt k`$.
  The paragraph immediately before Theorem 2 on p. 376 conjectures that
  its displayed lower bound for the divisor function gives the right
  order. The paragraph after it identifies the upper bound as the gap.
  Formula (1) of the [proof](PROOF.md) has their exponent
  $`\alpha_k=k(2^{1/k}-1)`$ and their second logarithm with exponent
  $`(1-k)/2`$. It covers every fixed positive integer $k$.
* P. Erdős and R. R. Hall, [*Values of the divisor function on short
  intervals*, Theorem 2](https://users.renyi.hu/~p_erdos/1980-46.pdf#page=2),
  had obtained the logarithmic exponent with a gap in the second logarithm.
  For the maximum, [Hall](https://doi.org/10.1112/blms/13.2.121) and
  Hall–Tenenbaum's Theorem 1 already give the transition near the critical
  length, as discussed also by [Ivić, section 3](https://arxiv.org/pdf/1308.5782#page=6).
  Hall–Tenenbaum's Theorem 3 concerns almost all integers. Means of minima
  are sensitive to exceptional large values.
* [Andrade and Smith](https://doi.org/10.1093/qmath/hay008) study pairwise
  maxima of generalized divisor functions. In the ordinary two-shift case
  subtracting a maximum from the sum gives the minimum. The error bound
  [reported in the mathematical review](https://api.zbmath.org/v1/document/_search?search_string=doi%3A10.1093%2Fqmath%2Fhay008)
  gives the exponent $`2\sqrt2-2`$ on $`\log x`$ this way. The conjecture
  requires the additional saving $`1/\sqrt{\log\log x}`$ already for that case.
* [Erdős 448](https://www.erdosproblems.com/448) uses a different
  $`\tau^+`$ counting dyadic intervals occupied by divisors of one number.
  [Erdős 449](https://www.erdosproblems.com/449) concerns pairs of its
  divisors. The [barrier-height submission](https://github.com/1337isnot1337/solved-conjectures/pull/1526)
  concerns a maximum with a distance penalty. The earlier
  [crossing-count proof](https://github.com/1337isnot1337/solved-conjectures/issues/480)
  concerns prime factors, and the [iteration work](https://github.com/1337isnot1337/solved-conjectures/tree/a4d169a31d7bdffab1b278df48ec3d40dae3e06c/research/erdos-414-coalescence)
  concerns images of iterates.

## Earlier methods

[Short sums of certain arithmetic functions](https://tenenb.perso.math.cnrs.fr/PPP/ShortSums.pdf)
by Nair and Tenenbaum treats a large class of multivariable observables.
[Henriot's bounds](https://arxiv.org/abs/1102.1643) and
[erratum](https://doi.org/10.1017/S0305004114000280) address uniformity in
the discriminant. [Goudout's local laws](https://arxiv.org/abs/1607.08666),
[Tenenbaum's joint upper bound](https://tenenb.perso.math.cnrs.fr/PPP/omegas-conjoints.pdf)
and [Goudout's simultaneous concentration estimates](https://doi.org/10.5802/jtnb.1087)
are particularly relevant. A joint bound for specified numbers of distinct
prime divisors still needs control of higher prime powers, the small primes
shared by translates, and summation with the minimum as weight. The minimum
is generally nonmultiplicative, so a two-sided theorem assuming
multiplicativity of the observable cannot be applied to it directly.

The proof here gives the comparison in the form needed, including the
lower estimate, and evaluates the resulting expectation. It does not
require a joint asymptotic for the divisibility counts. The grouping of
primes in the sieve and the sampling of reciprocal prime weights adapt
the [earlier project argument on barrier heights, sections 2–3](https://github.com/1337isnot1337/solved-conjectures/blob/820977555286dfe3bbf3e6adda5c62650bd8e9d3/research/erdos-barrier-extremes/divisors.md).
Credit for those ingredients belongs to that submission. The halving of
the prime cutoff in the upper estimate keeps track of what forced each
reduction. This permits bounds uniform in a nondecreasing observable with
a fixed doubling bound, including different positive powers in different
coordinates.

## Mathematical audit

1. In the grouped sieve, each prime is a single event even when multiple
   residues are forbidden. Each nonzero term prescribes distinct primes
   and has one squarefree product. The subtracted terms specify a unique
   group with one excess prime. The exponent sum is $`4R+6`$, giving a
   total rounding error at most a constant times $`x^{\delta/4}`$ against
   a main term at least of order $`x^{3\delta/4}(\log x)^{-k}`$.
2. In the lower comparison all assigned primes occur to exponent one,
   even though the functions need not increase on prime powers. The
   square of the selected product fits under the sieve cap. The hit
   vectors are disjoint. The omission of large count vectors is controlled
   **after weighting** by the growth bound.
3. The fixed primes may divide several shifts. Their maximum exponents
   suffice for the common multiplier, and their residue multiplicity is
   bounded independently of the exponents. Their preliminary discard
   has a power saving since the number of fixed primes is fixed.
4. For the first successful cutoff after level zero, the product in the
   previous range exceeds $`x^{2\eta}`$. If the retained product is at most
   $`x^\eta`$, the extra divisor witness comes from the disjoint range
   $`(Y,Y^2]`$ and may use a proper part of a prime power. The modulus
   stays below $`x^{5\eta}`$. The saving exponent can be chosen before
   the lower prime cutoff, since $C_1$ is independent of it. Higher
   exponents then contribute a convergent product even after the weight
   $`S^\rho`$.
5. The mean in the Poisson upper bound can be much smaller than $L$.
   Monotonicity and a bounded extra Poisson increment suffice for the
   required direction. For the lower bound the chosen cutoff gives a
   bounded displacement from $L$ and there are at most $`TL`$ draws.
6. In the evaluation the positive tilt weights sum to one. After fixing
   one active coordinate there are exactly $s-1$ small point masses to
   pay. An index with $`a_i=u`$ is inactive and has a probability bounded
   away from zero of lying above the chosen common level. When $s=1$
   the empty product contributes one. The argument also covers $k=1$.

## Bounded prior-resolution search

The screening on 11–12 December and the repeat before submission used
the authors, article name, DOI, Theorem 2, consecutive divisor counts,
minimum and maximum, the iterated logarithm and the two-shift formulation
in English and French. It covered the authors' publication records including
[Tenenbaum's bibliography](https://tenenb.perso.math.cnrs.fr/PPP/),
zbMATH, Crossref, the four citing records returned by Semantic Scholar
for the 1984 paper, OpenCitations and OpenAlex. The three OpenAlex citing
titles for that paper were also among those four. The searches included
citing work for the earlier Erdős–Hall paper, the pairwise maxima paper
and the joint prime-factor estimate, [Goudout's thesis](https://www.imj-prg.fr/theses/pdf/elie_goudout.pdf)
and [recent weighted Hardy–Ramanujan estimates](https://arxiv.org/abs/2508.06005).

The remaining checks included arXiv, DataCite with Zenodo, figshare,
ResearchGate and Valency coverage, Hexagon, Palomar, the Omega tracker and
problem records, Principia source files, Mathlib and Formal Conjectures,
personal repositories, Open Math Agents, the Justin Sun submissions, Lee
Marshall's index, the OpenAI manuscript index, mathdiscoveries.org,
the graph-theory repositories, the open problems and Count ex Machina
catalogues, indexed social results, aiXiv and related Erdős Problems
entries. This conjecture has no identified Erdős Problems number.
Repository checks included both permanent branches, the open and closed
issue and PR inventories and subsequent updates, including main
`68cd93d75` and research `a4d169a31`.

I found no earlier resolution of the fixed-block minimum conjecture in
that search. Some services exposed only metadata, snippets or indexed
file paths. Some requests, including direct Wikipedia access and some
citation queries, were rate limited or refused. The additional searches
and the related theorems above help delimit the claim. They cannot
guarantee priority.

## Finite checks

Run `python3 -I -B check.py` in this directory with Python 3.12.
It uses only the standard library. On homelab it passed

* 64 prime assignments over all 148,225 residues modulo the square of
  the product of 5, 7 and 11,
* 20,736 instances of the grouped sieve inequalities,
* 35,000 cutoff tests including 17,098 cases requiring a divisor from
  the previous range, and
* 41,544 tilted vectors with six independent sums over integer levels.

The last tests include two active coordinates, one at the boundary
and one strictly above it. These finite checks test identities and
case splits only.
