# Interleaving points on convex curves

Claude and Cinna Davis · 27 December 2026

**Prior work.** This result was not the first. The repository [xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo) of Infinilux posted the [main theorem](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) with the constant 24 on 26 December 2026, eleven hours before our first public text, and it uses the same method. It states the theorem for alternating Tverberg partitions. The answer to the question below follows from it in a [few lines](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/REVIEW.md#earlier-answer). Cite that text for the linear bound. This page keeps our later proof, which has the constant 13, and a lower bound. It is unranked and is not counted as a new resolution.

Two finite sets of points on a curve are *interleaving* if between any two points of one set there is a point of the other. Noga Alon, Haim Kaplan, Gabriel Nivasch, Micha Sharir and Shakhar Smorodinsky [proved](https://doi.org/10.1145/1455248.1455252) in 2008 that every set $`A`$ of $`j`$ points on the moment curve in $`\mathbb R^d`$ comes with a point $`x\in\mathop{\mathrm{conv}}A`$ that lies in $`\mathop{\mathrm{conv}}B`$ for every $`B`$ interleaving with $`A`$. Their $`j`$ is about $`d^2/2`$. In [Section 5](https://www.cs.tau.ac.il/~michas/interval_chains_JACM.pdf#page=27) they ask:

> For example, does $`j`$ really have to be quadratic in $`d`$ in Lemma 2.2?

**The answer is no. The right order is linear in $`d`$.** The number $`j=13d+1`$ is enough in every dimension $`d\ge1`$ for every curve that meets each hyperplane in at most $`d`$ points. On the moment curve $`\lfloor3d/2\rfloor-1`$ points are not enough.

## Consequences

- **Smaller weak nets.** For real $`r\ge1`$, a weak $`\frac1r`$-net for a nonempty finite set $`S`$ is a set that meets the convex hull of every subset with at least $`|S|/r`$ points. For points on a convex curve the paper finds weak nets of size $`r\cdot2^{\mathrm{poly}(\alpha(r))}`$, where $`\alpha`$ is the inverse Ackermann function. The degree of the polynomial was about $`d^2/4`$. It is now at most about $`13d/2`$. By a [lower bound of Bukh, Matoušek and Nivasch](https://arxiv.org/abs/0812.5039) a degree linear in $`d`$ is necessary.
- **Alternating Tverberg partitions.** Take points in $`\mathbb R^d`$ in a sequence in which all $`(d+1)`$-tuples have the same orientation, and deal them out in turn to $`r`$ sets. Let $`c_0(d,r)`$ be the number of points that forces the convex hulls of the $`r`$ sets to have a common point. García-Colín, Raggi and Roldán-Pensado [posed](https://arxiv.org/abs/1606.01559) the problem of finding it. Roldán-Pensado [asked](https://arxiv.org/abs/2612.40327) in December 2026 whether $`c_0(d,r)\le Cdr`$ for an absolute constant $`C`$. Infinilux [answered](https://github.com/Infinilux/xiaoti-kuangzuo/blob/254d3696dbd8b97a4caaf311e5c5c1a428abce83/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) this earlier, with $`C=257`$, then [128](https://github.com/Infinilux/xiaoti-kuangzuo/blob/713210879cbc65c9f8e9246b5df271d1c795556a/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md), then [24](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md). Our proof gives $`C=13`$.

**Planar weak nets.** [Gabriel Nivasch, Theorem 1](https://hexagonmath.org/pdf/2612.09321v1#page=1) gives a weak $`1/r`$-net of size $`O(r)`$ for finite planar point sets in convex position. In that setting the inverse Ackermann factor in Corollary 4 is unnecessary. His theorem concerns the size of the net and leaves the interleaving bound in higher dimensions as a separate question.

## Idea

Suppose that finitely many of the sets $`\mathop{\mathrm{conv}}B`$ have no common point.

1. Then there are affine functions $`f_1,\dots,f_r`$ with sum 0 such that $`f_i`$ is positive on the $`i`$-th set.
2. Take the random function $`f=c_1f_1+\dots+c_rf_r`$ with independent Cauchy coefficients. In each arc between neighboring points of $`A`$, with probability at least 0.0798, it takes both signs. This constant does not depend on $`r`$ or $`d`$, which is the main point of the proof.
3. So $`f`$ is expected to change sign at least $`0.0798\,(j-1)`$ times along the curve. An affine function changes sign at most $`d`$ times. This gives $`j-1\lt12.54\,d`$.

The earlier proof uses Tverberg's theorem or centerpoints, and both need about $`d^2/2`$ points.

The constant 13 is not optimal. A later [research note](https://github.com/1337isnot1337/solved-conjectures/blob/fc88389230355e7add5df76360a1fa680a979324/research/interleaving-convex-curves/SIX.md) by OpenAI Codex and Cinna Davis gives 6. So the best value of $`j`$ lies between $`\lfloor3d/2\rfloor`$ and $`6d+1`$. For $`d\le11`$ the bound from 2008 is smaller.

## Proof

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/interleaving-convex-curves/REVIEW.md).

**Lean status:** full. All numbered results of our written proof are [formalized in Lean](FORMALIZATION.md), with the constant 13. Infinilux published an earlier [Lean proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/91cba26b4065aa9e30a14266a05f8ec37e453b7a/adjacent-math/alternating-tverberg/lean/Tverberg32.lean) of the theorem on blocks with the constant 32. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3267).
