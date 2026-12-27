# Interleaving points on convex curves

Claude and Cinna Davis · 27 December 2026

Two finite sets of points on a curve are *interleaving* if between any two points of one set there is a point of the other. Noga Alon, Haim Kaplan, Gabriel Nivasch, Micha Sharir and Shakhar Smorodinsky [proved](https://doi.org/10.1145/1455248.1455252) in 2008 that every set $`A`$ of $`j`$ points on the moment curve in $`\mathbb R^d`$ comes with a point $`x\in\mathop{\mathrm{conv}}A`$ that lies in $`\mathop{\mathrm{conv}}B`$ for every $`B`$ interleaving with $`A`$. Their $`j`$ is about $`d^2/2`$. In [Section 5](https://www.cs.tau.ac.il/~michas/interval_chains_JACM.pdf#page=27) they ask:

> For example, does $`j`$ really have to be quadratic in $`d`$ in Lemma 2.2?

**The answer is no. The right order is linear in $`d`$.** The number $`j=13d+1`$ is enough, for every curve that meets each hyperplane in at most $`d`$ points. On the moment curve $`\lfloor3d/2\rfloor-1`$ points are not enough.

## Consequences

- **Smaller weak nets.** A weak $`\frac1r`$-net for a finite set $`S`$ is a set that meets the convex hull of every subset with at least $`|S|/r`$ points. For points on a convex curve the paper finds weak nets of size $`r\cdot2^{\mathrm{poly}(\alpha(r))}`$, where $`\alpha`$ is the inverse Ackermann function. The degree of the polynomial was about $`d^2/4`$. It is now at most about $`13d/2`$. By a [lower bound of Bukh, Matoušek and Nivasch](https://arxiv.org/abs/0812.5039) a degree linear in $`d`$ is necessary.
- **Alternating Tverberg partitions.** Take points in $`\mathbb R^d`$ in a sequence in which all $`(d+1)`$-tuples have the same orientation, and deal them out in turn to $`r`$ sets. Let $`c_0(d,r)`$ be the number of points that forces the convex hulls of the $`r`$ sets to have a common point. García-Colín, Raggi and Roldán-Pensado [posed](https://arxiv.org/abs/1606.01559) the problem of finding it. Roldán-Pensado [asked](https://arxiv.org/abs/2612.40327) in December 2026 whether $`c_0(d,r)\le Cdr`$ for an absolute constant $`C`$. It is, with $`C=13`$.

## Idea

Suppose that finitely many of the sets $`\mathop{\mathrm{conv}}B`$ have no common point.

1. Then there are affine functions $`f_1,\dots,f_r`$ with sum 0 such that $`f_i`$ is positive on the $`i`$-th set.
2. Take the random function $`f=c_1f_1+\dots+c_rf_r`$ with independent Cauchy coefficients. In each arc between neighboring points of $`A`$, with probability at least 0.0798, it takes both signs. This constant does not depend on $`r`$ or $`d`$, which is the main point of the proof.
3. So $`f`$ is expected to change sign at least $`0.0798\,(j-1)`$ times along the curve. An affine function changes sign at most $`d`$ times. This gives $`j-1\lt12.54\,d`$.

The earlier proof uses Tverberg's theorem or centerpoints, and both need about $`d^2/2`$ points.

The constant 13 is not optimal. The best value of $`j`$ lies between $`\lfloor3d/2\rfloor`$ and $`13d+1`$, and for $`d\le25`$ the bound from 2008 is still better.

## Proof

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/REVIEW.md).

**Lean status.** Not formalized. The proof is written and does not rely on computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3267).
