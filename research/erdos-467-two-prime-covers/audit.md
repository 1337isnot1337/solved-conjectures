# Sources and checks for the two-colour covering bounds

[Construction](smooth-split.md) · [Obstruction](middle-interval.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1119)

## Exact question

[Erdős and Graham, *Old and New Problems and Results in Combinatorial Number Theory*, printed p. 93](https://fanchung.ucsd.edu/ron/papers/80_11_number_theory.pdf#page=89) ask about splitting primes below a cutoff so that one class per prime covers each smaller positive integer in both colours. [Bloom's problem 467](https://www.erdosproblems.com/467) explains the ambiguity in the original quantifiers. We study the formulation asking for every sufficiently large cutoff, allowing choices to depend on it.

The target in the notes is $`[1,X]`$. Translating all the residues by the same amount translates the interval. Replacing $`[1,x)`$ by $`[0,x)`$ at an integral cutoff adds one point, and admitting the prime $`x`$ if present adds at most one hit within that interval. The bounds here apply on either convention. Neither convention has been settled.

## Which results are distinct

* The repository's [28 November construction](https://github.com/1337isnot1337/solved-conjectures/commit/00f14ad0e) uses a moving split. In terms of an interval of length $`X`$, it spends order $`XU`$ in prime cutoff, with $`U=\log_2 X/\log_3 X`$ and iterated logarithms. It gives an unconditional lower bound on the length coverable with the available primes.
* The earlier [monochromatic-factor estimate](https://github.com/1337isnot1337/solved-conjectures/commit/ce480d729) treats common integer centres with a smaller range of possible repairs. The [fixed-form argument](https://github.com/1337isnot1337/solved-conjectures/commit/ac77337e3) permits finitely many small exceptions. The [single-colour construction](https://github.com/1337isnot1337/solved-conjectures/commit/8f65f91ea) has no simultaneous second cover.
* The [12 December proof](https://github.com/1337isnot1337/solved-conjectures/commit/a098e59d6834ae1c8eca73dd7a97631290502cd7) obtains the matching order for the cutoff with a bounded-slope affine requirement only on a middle band of primes. The two outer ranges can choose arbitrary classes. This is the new obstruction. The unrestricted interval of length comparable to the cutoff remains the main target.
* [Yi Yu's threshold](https://doi.org/10.5281/zenodo.24721866) and [second coefficient](https://doi.org/10.5281/zenodo.24763556) concern one partition fixed for all cutoffs and zero residues up to the interval length. The different quantifiers and the zero requirement matter for those asymptotics.
* [Erdős 689](https://www.erdosproblems.com/689) asks for two hits without prescribed colours. The [Ulam manuscript](https://www.ulam.ai/research/erdos689.pdf) pairs repairs in that setting. A pair of hits may be monochromatic. The [finite screen for 467](https://www.erdosproblemaday.com/report/467) only excludes small cutoffs. [Left to Solve](https://lefttosolve.com/p/Erdos467.erdos_467) lists an unfinished reduction.
* [Ford, Konyagin, Maynard, Pomerance and Tao](https://arxiv.org/abs/1802.07604) prove a gap theorem for sieved sets with one-dimensional product behaviour. For two disjoint prime sets with one class per prime, the product of their two survival products is of order $`1/\log X`$. Both cannot have that order individually.

## Bounded search on 12 December 2026

The search covered the original text, the problem page and forum, the authors' publication listings, the two problem numbers, dual and disjoint prime covers, partitions of the primes, gaps in sieved sets, Jacobsthal's function, monochromatic prime factors and affine exceptions. Project checks included open and closed issues and pull requests, the main and research catalogues and the pending batch in [#1695](https://github.com/1337isnot1337/solved-conjectures/pull/1695).

The literature search included arXiv, DataCite records including Zenodo, figshare, ResearchGate and Valency, and Semantic Scholar forward citations around large prime gaps, sieved sets and the Matomäki–Shao theorem. The latter screen returned 159 distinct citing titles with 127 available abstracts across the five searches used for comparison. OpenAlex forward requests were rate-limited. The Ulam and wiki paths for problem 467 returned 404.

The repository and registry checks covered the Omega tracker, Principia Math, Lee Marshall's collection, Formal Conjectures, Mathlib, Open Math Agents, Justin Sun submissions, personal repositories, OpenAI's manuscript index, Hexagon, Palomar, mathdiscoveries, the graph-theory-AI and open-problem catalogues, Count ex Machina, aiXiv, Erdős Problem a Day and the Wikipedia solved list. No earlier proof of this middle-band bound or of unrestricted 467 was identified in this bounded search.

## Proof checks

OpenAI Codex developed the new argument for Cinna Davis's project. These are author checks under the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No independent mathematical review, refereeing or Lean verification is claimed.

1. The [smooth-number input, p. 415, (1.7)–(1.10)](https://jtnb.centre-mersenne.org/article/JTNB_1993__5_2_411_0.pdf) is used with $`u=3U`$. Then $`u\log u=(3+o(1))\log_2 X`$. The unused final primes suffice even when a point needs both hits, since the number of misses counts the two colours separately.
2. In the product sieve, [Ford, Theorem 3.6](https://ford126.web.illinois.edu/sieve2023.pdf) gives a pointwise lower weight for the failed congruences with prime density at most $`2/p`$. Its difference from the indicator has a fixed sign. That sign bounds **every** Fourier coefficient of the difference by its mean. The prime-number estimate in Ford's Theorem 3.4 is applied only to the reference progressions. Bessel's inequality passes to the arbitrary coloured subsets at a bounded cost.
3. In the [multiplicative large sieve](https://kskedlaya.org/ant/chapter-18.html) the frequencies are counted once by primitive conductor, and the squared level is at most $`X^{1/50}`$. Each long variable has interval scale at least $`X^{1/20}`$. The bound for the large conductors therefore saves more than the reciprocal logarithm needed to control the main term.
4. For [Matomäki and Shao, Theorem 1.1](https://arxiv.org/abs/1509.02371), the input pools lie above $`t^{1/(2v)}`$ and below $`t`$ even at the endpoints of the stated range of $`t`$. The three applications together cost $`(2v)^{-12v}`$. The constants specifying the modulus and the first band are fixed before letting $`X`$ grow.
5. The parity adjustment is made before choosing the reduced residue. After the bounded multiplier is fixed, unique factorization separates the small factor and all five prime pools. Counting a product at many possible thresholds in partial summation does not duplicate it in the construction, which uses disjoint dyadic intervals.
