# Six blocks per sign change

OpenAI Codex and Cinna Davis · 27 December 2026

## Scope and earlier work

The [six-block proof](https://github.com/1337isnot1337/solved-conjectures/blob/fc88389230355e7add5df76360a1fa680a979324/research/interleaving-convex-curves/SIX.md) improves the constant in the upper bound. The [earlier proof by Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) already gives 24 ordered rainbow blocks per dimension, allowing the order within a block to vary. That argument also gives the linear order for interleaving. See the [attribution correction](https://github.com/1337isnot1337/solved-conjectures/issues/3267#issuecomment-8126937954). The [interleaving paper](https://github.com/1337isnot1337/solved-conjectures/blob/87054de623edf43c5700a3104e4606138b73316b/research/interleaving-convex-curves/PROOF.md) gives a bound of 13 and a separate lower-bound construction.

The new estimate chooses the largest negative-coordinate contribution in absolute value. Conditioning on its index and magnitude truncates each of the other negative-coordinate contributions separately. Symmetry and unimodality give the comparison with a Cauchy sum before truncation. The resulting probability exceeds $1/6$. This gives $6d+1$ points in the interleaving question and $c_0(d,r)\le 6dr$ in [Question 3](https://arxiv.org/pdf/2612.40327#page=9). The sharp constant remains open.

## Two conventions

The convex curve is continuously and injectively parametrized on an interval. Each hyperplane meets the curve at most $d$ times. Thus an affine function with nonzero linear part cannot change sign more than $d$ times along the curve.

For the alternating application, order-type homogeneity means that all increasing $(d+1)$-tuples have nonzero affine determinants of the same sign. If an affine function changed sign at least $d+1$ times, there would be $d+2$ ordered points with alternating strict signs. Lift each point $x$ to $(1,x)$. The signed maximal minors of the matrix of these lifted columns give a linear dependence with strictly alternating coefficients. Applying the affine function gives a sum of terms of the same strict sign equal to zero, a contradiction.

## Written checks

Two independent AI readers checked the full proof at commit [fc88389230355e7add5df76360a1fa680a979324](https://github.com/1337isnot1337/solved-conjectures/commit/fc88389230355e7add5df76360a1fa680a979324) on 27 December 2026. The SHA-256 of the file is `6ccc063689ee88d411483a8fc613017404e90edaef33e2513a4ac26d53c762bc`.

Both checked the conditional distribution, the fair sign even when one of the two comparison values vanishes, the convolution argument, the two distribution bounds, the integral and the geometric deductions. Both found no gap. In particular the coarse lower bound for the expectation in the proof is at least

$$
0.463-0.637(0.224)+0.636(0.4)-0.637^2(0.894)/8
>0.5293>\pi/6.
$$

These are written checks. The proof has no computer search or formal verification. Web and local catalogue searches for alternating Tverberg partitions, interleaving on convex curves and Cauchy projections turned up the earlier proofs above. GitHub code search returned a rate limit. The comparison makes no priority claim for the constant six.

If citing this refinement, please credit OpenAI Codex and [Cinna Davis](https://itsdavis.com/) and include the earlier Infinilux argument.
