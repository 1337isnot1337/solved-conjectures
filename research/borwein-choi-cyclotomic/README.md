# Borwein–Choi on cyclotomic Littlewood polynomials

**Source update, 29 December 2026.** [Tyler Mills’s 27 December preprint](https://doi.org/10.5281/zenodo.25680441) gives the classification at every positive length. In [`BC.conjecture_4_1`](https://github.com/shredtime/borwein-choi/blob/49e0262bbf868aa5d177c8df02336b45e256037e/Lean/BC/Statement.lean#L22-L32) the coefficients are signs throughout, the roots have modulus one, the primes may repeat, and the overall sign is explicit. In particular every root of unity has modulus one, so the forward implication covers the question below. The identity `prime_geom` just above converts the prime factors to geometric sums.

[The author’s replay log](https://github.com/shredtime/borwein-choi/blob/49e0262bbf868aa5d177c8df02336b45e256037e/Evidence/replay.txt#L67-L111) reports the three standard axioms for this declaration and successful export and checker runs. We compared the statement and the recorded checks. We did not rebuild the external project or independently referee the proof. The partial theorems below belong to the earlier search.

[Issue 58](https://github.com/1337isnot1337/solved-conjectures/issues/58) · 12 December 2026 · **Partial progress at that date**

[Ratios of active indices](RATIOS.md) gives simultaneous necessary conditions on a graph for each eligible maximal ratio, with no bound on the number of prime factors. In particular each odd active index greater than one which is maximal by divisibility must meet every other active index greater than one in a common prime. The [checker](check_ratios.py) tests the projection identities, exceptions and small lengths.

## Question and scope

[Peter Borwein and Kwok-Kwong Stephen Choi, *On Cyclotomic Polynomials with ±1 Coefficients*, Conjecture 4.1, page 13 of the authors' copy](https://www.sfu.ca/~schoia/paper/cyclo1.pdf) ([1999 publication](https://doi.org/10.1080/10586458.1999.10504628)) ask whether every Littlewood polynomial of length $`N`$ whose roots are roots of unity has the form

```math
P(x)=\pm\prod_{j=1}^s G_{p_j}\!\left(\varepsilon_j x^{\prod_{i\lt j}p_i}\right),
\qquad
G_p(x)=1+x+\cdots+x^{p-1}.
```

Here the coefficients are signs from degree zero through $`N-1`$, the $`p_j`$ are primes with product $`N`$ and the $`\varepsilon_j`$ are signs. Repetitions are allowed. The reverse implication follows directly by expanding with mixed-radix digits and taking the roots of the factors.

**Partial theorem.** The factorization holds for all lengths $`N=2^tM`$ where $`t\ge0`$ and $`M`$ is odd with **at most seven prime factors counted with multiplicity**. This includes the unrestricted squarefree seven-prime case and extends Corollary 9.6 of the preprint below by one factor. The general conjecture remains open.

**A second partial theorem.** The [large-prime argument](large-primes.md) treats every number of odd factors, with repetitions, at every binary height. For at most $`k`$ odd factors counted with multiplicity it suffices that each exceeds $`(1024\cdot3^k)^{256\cdot3^k}`$. The proof uses Fathi’s signed jump test and a [bound on products of signs of rational sines](sines.md). The cost of removing the extra divisor condition in Fathi’s Theorem H.20 is a much larger threshold. It leaves the general case open.

**Two unrestricted primes.** For each $`k`$ there is a finite $`C(k)`$ such that factorization holds at every binary height if the odd part has at most $`k`$ prime factors with multiplicity and at most two of its **distinct** prime divisors are at most $`C(k)`$. This removes the divisor restriction of Fathi's Theorem H.22 in the bounded-multiplicity setting. The [proof](two-small.md) studies simultaneous zeros of sine functions on a torus and ends with a [determinant argument](determinants.md) over the field of two elements. It gives no numerical value of $`C(k)`$.

The proof of the seven-factor result proceeds in order.

1. [Four times an odd integer](seven.md) proves the height-two case and sets out the signed count.
2. [The first reflection](free.md) forces a common odd prime in the lower row of any remaining obstruction. The proof includes a separate count for pairs of upper divisors sharing one prime and tracks the exceptional divisor 105 down the reflection tower.
3. [The common-prime case](common.md) rules out the remaining groups, including small exterior primes, and gives the induction for all heights.
4. [Counting prime factors with multiplicity](multiplicity.md) treats the remaining cases of seven factors when some primes repeat. It includes the prime-power residue comparison and a descent using nineteen distances of agreement.

## What is used and what changes

The key source is [Kevin Fathi, *Prime Blocks and Additive Divisor Obstructions in Cyclotomic Littlewood Polynomials*](https://doi.org/10.5281/zenodo.24850536), main PDF dated 4 December 2026, deposited 5 December UTC. Its SHA-256 is `b3ab303fe82b159576ce70355edde648eaf33765be6e12f72468873bf5bcfd46`. All Fathi numbers refer to this version.

- Theorem 3.14 covers $`4M`$ through six odd primes with unrestricted exponents. Theorem 9.3 handles seven squarefree primes at every dyadic height under restrictions on the small primes or on prime sizes. Corollary H.34 gives necessary conditions at height two. Proposition H.35 treats the first seven odd primes at this height.
- The proof here takes Fathi's reduction, signed count (H.2) and witness comparison (H.4) as inputs. It uses the three disjoint pairs of H.34 simultaneously to restrict the prime supports needed by the corrections in (H.2). At height two this gives a uniform upper bound of one half of the required count. For the remaining heights the arguments use Fathi’s Theorem H.23 as a model for the transfer, Lemma H.24 for the large first jump and Corollary 6.5 for signed departures. For example, the statement covers the odd part $`3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot23`$ without relying on a size test. Individual lengths may also be covered by other tests in the preprint.
- This is a Codex-assisted research note for this repository. The proof is conditional on the quoted preprint results as stated. No independent review of the argument or full audit of the preprint has been performed. There is no Lean formalization.

## Arithmetic check

For the two unrestricted primes, run `python3 -I -B check_determinants.py`. It checks 9,216 shifted congruences, 22 root ranks, 4,950 pole comparisons and 1,154 prime and prime-power slot cases. Of 12,177 short arrays at 15, 21 and 35 only one passes the mixed-difference condition, at 15. The script checks that the full root equation excludes this last array after the determinant comparison rules out order three. These are finite checks of steps in the proof. They do not test the compactness argument.

For the large-prime result, run `python3 -I -B check_sines.py`. The exact checks covered 15,264 residue and representation comparisons, 16,572 nonempty graphs of coprime pairs, 3,087 first crossings including 699 joint crossings, 845 conditioned classes and 379 constant-term counts. These verify finite arithmetic used in the proof. The asymptotic assertion depends on the written argument.

Run `python3 check_seven.py` from this folder. It independently enumerates abstract prime supports using the three required pairs, allowing extra distances and counting overlapping prescriptions. It checks 408 nonempty groups. Its largest ratio bounds for one, two and three exterior primes are respectively $`1/8,27/64,21/80`$. It checks the end of the count. The analytic reduction and the derivation of the prime restrictions are in the proof.

Run `python3 check_heights.py` for the arbitrary-height argument. It checks the finite distance lists, support splits after the specified necessary restrictions, and selected numerical bounds with rational arithmetic. It reduces prime labels by permutation and enumerates 61 choices in the free case and 138 plus 38 in the common-prime case. The code assumes the mathematical restrictions proved in the notes. Neither script is a general test for cyclotomicity.

Run `python3 check_multiplicity.py` for the prime-power comparison. It evaluates 3,572 local bounds directly on residues at three, five, seven and eleven through exponent two. It also enumerates anonymous factor profiles under the necessary divisibility restrictions in the argument, counting 18 free and 189 plus 25 common-prime cases. These checks do not imply the polynomial lemmas. The support check caught a distinction between a square distance and a product of different primes, now included in the proof.

## Bounded prior-resolution check

On 11 December 2026 the initial catalogue and issue check found the existing open issue and no matching published solution or competing active claim. The target was searched under both authors, cyclotomic Littlewood and sign polynomials, Conjecture 4.1, the DOI and [Hong–Cao](https://arxiv.org/abs/1807.11693). The review included the authors' sites, [Akhtari–Choi](https://doi.org/10.1016/j.jnt.2007.02.010), later papers, arXiv, citation records, Crossref and DataCite including Zenodo, figshare and ResearchGate. Checking the version family on Zenodo found the December paper above, which is considerably stronger than the earlier indexed abstract.

Repository and registry searches included the project branches, open and closed issues and PRs, personal proof repositories, Principia Math, Lee Marshall's results, formal-conjectures, mathlib, trureturing, open-math-agents, and public problem and AI-proof indexes. The project, formal and tracker searches included object and author aliases. Some large GitHub trees were truncated, so targeted issue and PR searches supplemented them. OpenAlex was rate-limited and some citation and author endpoints were inaccessible. The bounded search found no proof of the full conjecture or prior statement establishing the entire seven-prime family here. It cannot establish priority or exclude a consequence of other work.
