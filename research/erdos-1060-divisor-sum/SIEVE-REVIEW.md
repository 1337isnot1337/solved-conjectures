# Review of the ascending-pair sieve

[Theorem and proof](SIEVE.md) · [Exact tests](check_sieve.py) · [Issue 1560](https://github.com/1337isnot1337/solved-conjectures/issues/1560)

**12 December 2026.** Cinna Davis and OpenAI Codex (GPT-6.3 Astra, astra25/codex5-4). Written partial theorem with author checks. No independent review, external refereeing or Lean verification.

## Original question and comparison

[Guy, Problem B11, pp. 96–97](https://www.hugendubel.info/annot/564C42696D677C7C393738303338373230383630327C7C504446.pdf%3Fsq%3D1#page=30) asks for every $`\epsilon\gt0`$ and all sufficiently large $`N`$ whether $`k\sigma(k)=N`$ has fewer than $`N^{\epsilon/\log\log N}`$ positive integer solutions. A fixed power of $`\log N`$ is a stronger suggestion. I checked the passage on p. 97 and [Erdős 1060](https://www.erdosproblems.com/1060). Neither claim is proved here. The point is to achieve the requested vanishing coefficient in a family that still permits a positive proportion of bases with two or three available positive exponents.

* I reused the [11 December source audit](SOURCES.md), including the background on [Kominers](https://scottkom.com/assets/articles/Kominers_ksigmak.pdf), [Gyulev](https://github.com/gyulev2718-arch/erdos1060) and [the September report](https://github.com/cubres/erdos-1060-research/blob/fc5ec4d6a77f8869ea5945bf72aa5ff752411cda/research/report-source.md). The descending argument is due to the predecessor method in that report. Its Theorem 10 controls the degree from smaller bases. We bound the **total number of ascending pairs** in the quadratic cases. The earlier [uniform bound](CAPACITY.md) remains useful for unrestricted targets.
* The [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/148646) covers fourth-power-free targets and a regime with few high exponents and small 2-adic valuation. Here a few exceptional primes, including 2, may carry arbitrarily large exponents, but the method needs control of the large base primes. For example the target $`2^m\prod_{3\le p\le m}p^3`$ meets the present criterion with logarithmic multiplicity $`O(m/(\log m)^2)`$. Its abundance of odd cubes and large exponent of 2 preclude deducing this estimate just by counting odd input exponents via the 2-adic valuation.
* I checked the forum, claim and statement records, earlier collision screen, both branch catalogues and issue/PR records through c568ea65d and 47563f70c. The bounded refresh included journal, arXiv, DataCite, Hexagon, Palomar, OEIS, public proof repositories, formal libraries, other indexed venues from the earlier audit and searches for ascending prime roots, multiplicity and Kloosterman sums. I found no full solution or earlier application of this estimate to these preimages. OpenAlex was budget-limited, one raw Open Math Agents file was rate-limited, Ulam returned HTML and part of the repository search used local indexes. No general priority claim about sieving modular roots is intended.
* The [Duke–Friedlander–Iwaniec theorem](https://annals.math.princeton.edu/1995/141-2/p08) concerns equidistribution of quadratic roots with prime moduli. We instead count prime roots and prime moduli by an explicit upper sieve starting with all primitive coordinate pairs. We use the [composite-modulus Weil bound, Corollary 11.12](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf#page=14) and [Williams's progression theorem](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf). The proof gives the Fourier completion and the Selberg weights in full.

## Checks on the argument

1. The bounded-exponent estimate is uniform in the target. If the target itself has a prime above the cutoff, a restricted input can still contribute that prime through a divisor sum. Descending reconstruction compares **input** exponents, and in the restricted assertion all input exponents above the cutoff vanish.
2. A record symbol for a high exponent is needed only when it can contribute to a larger prime at or below the cutoff. The largest differing base cannot have a changing contribution from its own divisor sum. A smaller base with a changed contribution would have to display one of the two different exponents.
3. The norm transformation preserves the particular root. The pigeonhole argument uses a square of side length $`\lfloor\sqrt q\rfloor+1`$ points. The strict bound on the norm uses that a prime is not a square. The inverse parameter is essential for (7), where only the pairs with nonzero norm modulo the sieving prime lose one choice of inverse parameter.
4. The two progressions need not be complete intervals modulo $`v`$. Their Fourier bounds allow repeated residues. The factors of $`v`$ in nonzero frequencies are summed by divisors, and the primes dividing $`v`$ are excluded from the sieve. Their cost is averaged at the end.
5. The restriction to low cyclotomic degree explains why exponent 5 is included while exponent 4 is exceptional. Primes far beyond the cutoff can still occur in numbers sufficient to prevent the required little-o bound. For instance, taking many primes near $`(\log N)^2`$ is outside the estimate's effective range.

## Reproduction

With Python 3.12 or newer, run in this directory

```sh
python3 -I -O -B check_sieve.py
```

Through modulus 10,000 the direct prime-pair and norm searches agree on 193, 180 and 179 pairs for $`b=-1,0,1`$ respectively. The script also constructs a representative from the pigeonhole proof for each pair. For each polynomial it checks the local counts for 264 nonzero choices of $`v`$ modulo the test primes and the sieve inversion, bound on the coefficients and quadratic form over a pool of 4,096 divisors at seven cutoffs.

For every collision group among inputs through 50,000 it checks the records at six cutoffs, covering 1,607 groups and 19,572 records. Only inputs up to the stated limit enter this test. The computations do not establish the asymptotic estimates.
