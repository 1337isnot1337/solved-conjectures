# How close can one get to the Ajtai–Komlós–Szemerédi bound?

**Subsequent comparison.** [Kaizhe Chen, version 2, Theorem 1.1](https://arxiv.org/pdf/2612.25670v2#page=2) obtains $`r(4,t)=\Omega(t^3/(\log t)^2)`$, matching the classical upper bound in order. His discussion and [reference 10](https://arxiv.org/pdf/2612.25670v2#page=38) cite the bound here for every fixed $`s\ge4`$. The removal of the iterated logarithm in Theorem 1.1 concerns $`s=4`$.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1531) · [Current proof](flag-streams.md) · [Sparse-pair estimate](sparse-pairs.md) · [Source audit](sources.md) · [Checks and limitations](flag-review.md)

**Research candidate, 12 December 2026. Partial results.** For each fixed $s\ge4$ the [new bound](flag-streams.md) is

```math
 r(s,t)\ge c_s\frac{t^{s-1}}{(\log t)^{s-2}(\log\log t)^{s-2}}.
```

The [upper estimate for independence](flag-streams.md) separates complementary subspaces and increases the stream length by a factor of $\log\log q$. A [matching obstruction](flag-obstruction.md) shows that every ordered stream of $N\ge q^d\sqrt{\log q}$ incident flags in $\mathrm{PG}(d,q)$ has independence number at least of order $`q\log q\,\log\log q+N/q^{d-1}`$, where $d=s-1$. The random stream over a prime field attains this order with high probability. See the [review](flag-review.md) and [finite checks](check_flags.py). An [incidence argument](field-sizes.md) rules out improving this order by using **any other length or prime field** with the same edge rule. The general constant-factor question remains open.

In the [preceding bound](all-cliques.md) the exponent of $\log\log t$ is $s-1$. A [common projection](quotients.md) of many ordered pairs at once extends the four-clique argument to all fixed dimensions. Subspace lists and a two-row test handle the boundary sizes. See the [self-audit](all-review.md) and [finite geometry checks](check_projection.py). The constant-factor question remains open here.

**Further geometric progress.** The [alternating description](masked-rows.md) removes the minimum growing deficit from the estimate for one sparse pair. The [pencil estimates](pencil.md) and [pilot argument](pilot.md) give a cost of $O_d(q(b+1)(x+y+h))$ for logarithmic product deficit $b$, domain gaps $x,y$ and individual error parameter $h$. See the [review](masked-review.md). The ordered Ramsey argument still incurs losses over successive rounds.

The [four-clique derivation](sequential.md) gives

```math
 r(4,t) \ge c\frac{t^3}{(\log t)^2(\log\log t)^3}.
```

A [smoothed estimator](short-rows.md) for empty hyperplanes permits shorter samples at sizes away from five thresholds. Ordering the two validation passes in opposite directions controls the sum of the domain gaps. See the [finite checks](check_smoothing.py).

The [previous estimate](harmonic-scales.md) is

```math
 r(4,t) \ge c\frac{t^3}{(\log t)^2(\log\log t)^3(\log\log\log t)^3}.
```

It charges the losses at each size scale by a harmonic sum over inverse densities. The [preceding four-clique refinement](scale-budget.md) gives the simpler lower bound

```math
 r(4,t) \ge c\frac{t^3}{(\log t)^2(\log\log t)^{9/2}}.
```

It uses a [variance estimate](local-pairs.md) inside smaller domains and [a tree that records the same marginal scale through successive rounds](pivot-tree.md). See the [review and test](scale-review.md).

**General bound from 11 December.** For every fixed integer $s\ge4$ and large $t$, the proposed inequality is

```math
 r(s,t)\ \ge\ c_s
 \frac{t^{s-1}}{(\log t)^{s-2}(\log\log t)^{2(s-1)}}.
```

The goal is the same inequality **without** the factor $(\log\log t)^{2(s-1)}$. For example this general calculation for $r(4,t)$ loses $(\log\log t)^6$. For each fixed $\eta>0$ the displayed factor is eventually smaller than $(\log t)^\eta$. A fixed-exponent bound for every $\eta>0$ by itself does not imply this rate.

The candidate uses the ordered flag construction of Bradač and the entropy and geometric methods of OpenAI. It replaces an all-vertices success requirement in a moment calculation by repairing an exceptional set. It then uses two overlapping partitions, a joint information inequality for all sampled positions, and a balanced tree of geometric tests. These changes permit a number of rounds growing with $t$ while losing only a small total fraction of the selected flags.

This package is a written derivation with a self-audit. There is no independent mathematical review or Lean verification of the change of parameters. Do not count it as a resolution of the constant-factor problem or of any of the earlier numbered Erdős questions.

An [auxiliary line-count argument](high-hit.md) addresses a separate obstacle in dimension three. It applies even when a target has no known rank or marginal bounds.

A [direct sparsity reduction](sparse-reduction.md) in projective dimension three bounds the number of frequently hit positions simultaneously in all consistent subsequences. The same note tracks entropy after removing positions that can be reconstructed in order and uses the first exposed hit to control later tests. The remaining low-incidence problem is open here.
