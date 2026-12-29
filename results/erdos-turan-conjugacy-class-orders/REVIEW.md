# Review of the first missing prime power in a random conjugacy class

OpenAI Codex and Cinna Davis · 26 December 2026

## The source and the endpoint

P. Erdős and P. Turán, *On some problems of a statistical group theory, VI*, Journal of the Indian Mathematical Society **34** (1970), 175–192. The question is in the last paragraph of §1, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=2>.

The paper changes sample spaces on p. 175, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=1>. In the question each conjugacy class has mass $`1/p(n)`$. A uniform permutation would give each class mass proportional to its size. Equation (3.2), <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=5>, identifies the common element order with the least common multiple of the parts of a partition. The criterion that some part is a multiple of the divisor works for prime powers. It can fail for composite divisors with several prime factors, as $`6\mid\mathrm{lcm}(2,3)`$ illustrates.

The printed sign before $`2\pi/\sqrt6`$ on p. 176 includes equality. Compare (1.1) on the same page and (2.4) on <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=3>. For example, choose $`x`$ so that $`B_2(x)=2`$. Only the partition $`(2)`$ passes the printed condition. A strict cutoff would also admit $`(1,1)`$. The correct event for every $`n\ge2`$ is

```math
\frac{K(n,x)}{p(n)}=\Pr(N_-(x)=0)
=\Pr(\text{least missing prime power}\gt B_n(x)).
```

We use the notation of <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/PROOF.md>. If $`x_1\lt x_2`$, the lower band is $`(B_n(x_2),B_n(x_1)]`$. In the independent model a change of endpoint can affect only one prime power and costs at most $`D(tB_n(x))=O_x(n^{-1/2}L^3)`$. The proof keeps equality from the start.

## What the earlier estimates give

Erdős and Turán already computed a single missing probability in the transition range. For a prime power $`q`$ in their (4.1), the proportion of classes whose order is missing $`q`$ is asymptotic to

```math
\sqrt{2\sqrt6}\,\frac{n^{1/4}}{\sqrt q}\exp\!\left(-\frac{b\sqrt n}{q}\right).
```

See (7.5), <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=9>, and the sum over powers in §8, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=10>. This agrees with the leading term of $`D(tq)`$ from (3) of the proof. The approximation in Theorem A controls all exponents together.

Theorems I and II of VI use shifts $`x=\omega(n)`$ and $`x=-\omega(n)`$ with $`\omega(n)`$ tending to infinity arbitrarily slowly. Theorem I covers all prime powers. For Theorem II it suffices to find a missing prime. Their (9.1)–(9.5), <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=11>, already give the factor $`8\sqrt\pi`$. The mean number of missing primes between the two moving cutoffs is asymptotic to $`8\sqrt\pi\,e^{\omega(n)/2}`$. Their second-moment bound and Chebyshev's inequality finish the argument on p. 192, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=18>.

Substituting a fixed positive constant for $`\omega(n)`$ would leave a nonvanishing contribution from the lower endpoint of that band. Two moments alone do not determine the probability of zero. For example, perturbing the masses at $`0,1,2,3`$ of a Poisson law of positive mean by a small multiple of $`(-1,3,-3,1)`$ preserves total mass and both moments while changing the mass at zero.

In part V, (1.4), <https://users.renyi.hu/~p_erdos/1971-11.pdf#page=2>, Erdős and Turán locate the largest prime factor within a slowly diverging multiple of $`\sqrt n`$ of $`C_n(0)`$. Erdős and Szalay revisit the divisibility result of VI in (4.5), <https://users.renyi.hu/~p_erdos/1977-33.pdf#page=5>. A related Poisson law for primes missing from Euler's totient of a random integer appears in P. Pollack and C. Pomerance, *Phi, Primorials, and Poisson*, Theorem 1, <https://arxiv.org/pdf/2001.06727#page=2>. The random object and thresholds there are different.

**The upper marginal.** B. Pittel's Theorem 1 in *On a Likely Shape of the Random Ferrers Diagram*, <https://doi.org/10.1006/aama.1996.0523>, already gives a route to the upper limit alone. See the restatement by S. DeSalvo and I. Pak, Theorem 12.1, <https://www.math.ucla.edu/~pak/papers/GeometricLimitShapes.pdf#page=37>. Take $`k_n=\lceil\sqrt{n\log n}\rceil`$. This satisfies $`k_n/\sqrt n\to\infty`$ and $`k_n/(\sqrt n\log n)\to0`$, and lies below $`C=C_n(y)`$ eventually. All upper divisibility tests use only multiplicities at sizes at least $`k_n`$. Pittel allows their replacement in total variation by independent geometric variables up to $`n`$ with error tending to zero.

In that model the probability of any occupied multiple $`jp`$ with $`p\ge C`$ prime and $`j\ge2`$ is at most

```math
\sum_{p\ge C}\frac{e^{-2tp}}{1-e^{-tp}}
=O_y(t^{-1}n^{-1}L^2)=o(1).
```

Thus it suffices for the upper prime count to retain occupied sizes that are themselves prime. Their indicators are independent with probabilities $`e^{-tp}`$. For a higher power $`d\ge C`$ the probability that some occupied part is a multiple of $`d`$ is at most $`e^{-td}/(1-e^{-td})`$. Hence the same prime sum and count of higher powers as in §5 of the proof give the upper Poisson limit. This argument leaves out the smaller sizes needed for the joint law.

**Other comparisons.** Y. Yakubovich, Theorem 7.2, <https://arxiv.org/pdf/2303.14472#page=19>, transfers weak convergence for monotone partition statistics under scaling hypotheses. It requires an input limit in the unconditioned ensemble. C. D. Long, *Erdős–Turán Universality after One Shuffle*, Theorem 5.3, <https://hexagonmath.org/pdf/2612.00086v1#page=13>, compares order processes for shuffles and uniform permutations. Here the comparison is between a uniform conjugacy class and an integer with independent prime exponents.

## Checking the simultaneous approximation

The geometric model is classical. See B. Fristedt, *The structure of random partitions of large integers*, <https://doi.org/10.1090/S0002-9947-1993-1094553-1>. R. Arratia and S. Tavaré, Theorem 3, <https://arxiv.org/pdf/1308.3279#page=13>, reduce a total variation comparison to the weight in the observed coordinates. S. DeSalvo and G. Menz discuss this identity in (5), <https://arxiv.org/pdf/1610.07664#page=6>, and give a quantitative Arratia–Pittel–Tavaré principle in Theorem 2.3, especially part (2), <https://arxiv.org/pdf/1610.07664#page=10>. Section 2 of the proof derives the estimate needed here directly.

**Conditioning.** We check the lattice frequencies directly. For $`k\le2/t`$ we have $`t^2 w(k)\ge1/\sinh^2(1)`$, so even the variance part of the hypothesis implies $`o(1/t)`$ deletions in this range. The deletion count controls both frequency ranges. Near zero the interval $`[1/(40t),1/(20t)]`$ still has order $`1/t`$ sizes. Away from zero the geometric sum on $`[1/t,2/t]`$ has modulus at most $`\pi/(20t)`$, while the lost contribution to the cosine deficit is $`o(1/t)`$. This proves the needed decay throughout a full period. The absolute Fourier error $`O(t^2)`$ is $`O(\sqrt t)`$ relative to the central mass of $`S`$. For $`T`$ only an upper bound is needed. A uniform two-sided relative estimate would fail when the observed weight exceeds $`n`$.

**Recovering the exponents.** The truncation at $`R`$ is essential. With $`a=b\sqrt n/(2L)`$ we have $`a^2\lt n`$ but $`a^2/R\to\infty`$. Thus a part below the truncation cannot witness the first powers at least $`a`$ of two distinct primes. Lower powers are supplied separately with high probability. In the conditioned partition the two exceptional events cost $`O(n^{-3/4})`$ after division by $`\Pr(S=n)`$. In the independent copies an unrestricted union over copies would be useless. A size $`k\gt R`$ matters only in copies indexed by its prime divisors, giving the summable bound $`\sum_{k\gt R}k e^{-tk}`$.

## Checking the constants and independence

The transformation of $`D`$ takes the reciprocal of (2.2) in VI. Its exponential is $`\exp(-b^2/z+z/24)`$. The prime sum needs a remainder estimate because changing $`x`$ by one moves $`B_n(x)`$ by only order $`B_n(x)/L`$. D. R. Johnston and A. Yang, Corollary 1.3, (1.6), <https://arxiv.org/pdf/2204.01980#page=2>, give more than the $`O(u/\log^3 u)`$ remainder used here.

A second substitution checks the lower constant. Write $`B=B_n(x)`$, $`v=b^2/(tu)`$ and $`v_0=b^2/(tB)`$. Since $`u=b\sqrt n/v`$ and $`v_0\sim L/2`$, (3) of the proof gives

```math
\int_a^B \frac{D(tu)}{\log u}\,du
=\frac{2\sqrt{2\pi n}}{L}\left(1+O_x\!\left(\frac{\log L}{L}\right)\right)
\int_{v_0}^{2L}e^{-v}v^{-3/2}\,dv.
```

Integration by parts gives $`e^{-v_0}v_0^{-3/2}(1+O_x(1/L))`$ for the last integral. Now

```math
v_0=\frac L2-\frac{5\log L-x}{2}
+O_x\!\left(\frac{(\log L)^2}{L}\right).
```

The powers of $`L`$ cancel, leaving $`8\sqrt\pi\,e^{-x/2}`$ as the leading term. For the upper integral, $`e^{-tC_n(y)}=n^{-1/2}L e^{-y/2}`$ and the leading term is $`2e^{-tC_n(y)}/(tL)=(2/b)e^{-y/2}`$.

Successive powers of one prime are dependent. The union bound in §5 removes all powers with exponent at least two from the two tails before the Bernoulli variables are replaced by Poisson variables. Each remaining prime belongs to at most one of the disjoint intervals. Nested counts at the same end share contributions and are not asserted to be independent. Theorem A transfers the joint law once. Total variation by itself would give no control of arbitrary unbounded moments.

## Scope of the review

The literature search on 26 December 2026 covered the Erdős–Turán series and its references, later work on random partitions, and searches for the least missing prime power, divisibility of class orders and the least common multiple of the parts of a partition. It included zbMATH, arXiv, Crossref, the Erdős bibliography at <https://users.renyi.hu/~p_erdos/Erdos.html>, public problem collections, repository records and formal mathematics libraries. A zbMATH reference search for the series title and part number returned five records, <https://api.zbmath.org/v1/document/_structured_search?Reference%20text=%22statistical%20group%20theory%20VI%22&results_per_page=100>. A search using the title and page range also caught citations to the series as a whole, <https://api.zbmath.org/v1/document/_structured_search?Reference%20text=%22statistical%20group%20theory%22%20%22175%22%20%22192%22&results_per_page=100>. The search did not locate an earlier evaluation of the fixed-shift probability in VI. Coverage of papers citing VI was incomplete.

Separate OpenAI Codex reviews checked the conditioning estimate, the approximation of the full order, both Poisson parameters and the source convention. They identified the need to include equality at the lower cutoff. The proof uses that convention throughout. The source question concerns only the lower probability for fixed real $`x`$. Theorem A and the joint counts in Theorem B are additional results. These internal reviews do not constitute external refereeing. A [Lean formalization](FORMALIZATION.md) was added after them.
