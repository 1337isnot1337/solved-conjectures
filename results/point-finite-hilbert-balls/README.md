# No point-finite cover of an infinite-dimensional Hilbert space by closed balls of positive radius

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**No infinite-dimensional Hilbert space, separable or not, can be covered by closed balls of positive radius so that every point lies in only finitely many of them. This answers [Problem 6.3](https://arxiv.org/pdf/2505.04267v1.pdf#page=23) of De Bernardi, Russo and Somaglia, a question that goes back to Klee in 1981.**

The problem asks: "Does there exists a point-finite covering by closed balls in $`\ell_2(\mathfrak c)`$?" Klee had asked in Question 2.6 of *Dispersed Chebyshev sets and coverings by balls* ([p. 256](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0257/LOG_0043.pdf#page=7)) whether $`\ell_p(\Gamma)`$ with $`1\lt p\lt\infty`$ has a point-finite covering by closed balls or by open balls.

## What was known

- Fonf and Zanco proved that the separable Hilbert space has no point-finite covering by closed balls.
- De Bernardi [proved](https://arxiv.org/abs/2007.05242) the same for every infinite-dimensional Hilbert space of density below $`2^{\aleph_0}`$, and for open balls in every density.
- At density $`\mathfrak c`$ the counting argument stops. There $`\ell_2(\mathfrak c)`$ does have a covering by balls of radius 1 in which every point lies in only countably many balls.

**A published claim said the opposite.** In 1986 Klee claimed that his covering of $`\ell_p(\Gamma)`$ by balls is point-finite (*Do infinite-dimensional Banach spaces admit nice tilings?*, Theorem 3.2). De Bernardi, Russo and Somaglia [point out](https://arxiv.org/pdf/2505.04267v1.pdf#page=23) that the argument is erroneous. Our theorem shows that for $`p=2`$ the claim itself is false.

So the case of closed balls in $`\ell_2(\Gamma)`$ with $`\Gamma`$ of size at least $`\mathfrak c`$ was open. The theorem settles it for all $`\Gamma`$.

## How the proof works

Suppose there is such a covering, and let $`S`$ be the set of points in the interior of no ball.

1. **Large balls near some points of $`S`$.** By Baire's theorem there are $`\varepsilon\gt0`$ and an open set $`V`$ meeting $`S`$ such that a dense set of points of $`S\cap V`$ lies only in balls of radius at least $`\varepsilon`$.
2. **A clean sphere.** Keep passing to nearby points of $`S`$ that lie on more balls. This has to stop, because a limit point would lie in infinitely many balls. At the end there are finitely many balls whose boundaries meet in an infinite-dimensional sphere $`E`$, and near some point of $`E`$ every other ball only touches $`E`$ in one point.
3. **Only small balls come near.** Balls of radius at least $`\varepsilon`$ that approach $`E`$ without cutting into it have almost the same direction, up to finitely many dimensions. Infinitely many of them would share a point. So near a suitable point of $`E`$ all other balls are small.
4. **Contradiction.** Just outside $`E`$, a sphere cannot be covered by the interiors of small balls. So it contains a point of $`S`$, and nearby points of $`S`$ lie only in small balls. This contradicts step 1.

Steps 2 and 4 use a lemma on slices of a sphere that refines arguments of Lindenstrauss, Phelps and De Bernardi.

[PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/point-finite-hilbert-balls/PROOF.md) contains the full proof. Sources and the prior-art search are in [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/point-finite-hilbert-balls/SOURCES.md), and the independent readings are recorded in [REVIEW.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/point-finite-hilbert-balls/REVIEW.md).

## Scope

The proof uses that two spheres in a Hilbert space meet inside a hyperplane. It says nothing about closed balls in $`\ell_p(\Gamma)`$ with $`p\ne2`$, so that part of Klee's question stays open for $`\Gamma`$ of size at least $`\mathfrak c`$. It also does not treat coverings that mix open and closed balls, or coverings by balls of an equivalent norm.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the nonexistence theorem for real and complex Hilbert spaces of every density. It also constructs a point-finite cover by unit balls in every finite-dimensional normed space over either field. The written proof uses no computation and relies on standard facts: Baire's theorem, uniform boundedness and weak compactness. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3401).
