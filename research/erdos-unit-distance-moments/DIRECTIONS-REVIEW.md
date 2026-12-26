# Review of the directional unit-distance bounds

OpenAI Codex and Cinna Davis, 26 December 2026

Independent written AI reviews examined the original argument and the [integrated paper](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-unit-distance-moments/DIRECTIONS.md). The last review covered Theorems 1 and 2, formulas (1)–(13), both extensions in Section 8 and the examples. The paper explicitly subtracts a vertex of each component and processes the finite set of active groups. No Lean proof or numerical test is claimed.

## Recovering the cuts

Subtracting a chosen vertex $`x_0`$ puts every vertex of a connected component in $`F(i)`$ by summation along paths. Separate components can overlap after translation, so the proof adds their counts separately.

Fix the exact support size $`s`$. Coloring conjugate pairs as units preserves a fraction $`s!/s^s`$ in expectation, with value one for an empty support. At a finite place a separating cut at level $`\ell`$ after a branch at $`j`$ gives only the gain $`\ell-j`$. Using the full deficit there could overcount. At a nonreal place a quadruple of embeddings needs only one square grid. Its failure probability is at most $`2/100+2/8`$. This step averages over the choice of grid. Edges need no independence from each other.

In each tree keep the path joining the two leaves until the first separating cut. Pass the entire piece just before that cut to the next tree. Every earlier cut in the tree reduces the surviving population by at least a factor of two. At least two leaves remain in the last piece, so the sum of the recorded numbers of earlier cuts is at most $`\lfloor\log_2 n\rfloor-1`$. This is one shared budget for all places. One endpoint and the recorded counts recover the successive pieces by the deterministic cut rule. For a cut below the common ancestor, the outside endpoint and the cut determine the ancestor.

## Checking the norm and the exponents

For distinct directions $`z,z'`$ pointing out from the same vertex, put $`t=z/z'`$. At a finite place assigned to this vertex, $`v_P(t)=0`$ and $`v_P(t-1)\ge\ell-j`$. The identity $`c(t-1)=(1-t)/t`$ gives the same gain at the conjugate place. Only one place of an orbit can carry a negative contribution. In a nonreal quadruple, with $`u=\sigma(z)`$ and $`v=\sigma(z')`$, the exact contribution to the absolute norm is $`(|u-v|^2/|uv|)^2`$. Both comparisons are needed to control the number of edges sharing a record.

A rational prime accounts for at most $`d`$ pairs of nonfixed places, by the sum of local degrees in the extension of degree $`2d`$. This gives the upper estimate for the simultaneous denominator of the two coordinates. A converse at the prime two is unnecessary. For example in $`F=\mathbb Q(\sqrt3)`$ the unit $`(1+i\sqrt3)/2`$ is integral over the integers and has no poles, while its two Cartesian coordinates require denominator two.

The kernel of the unit norm has rank $`k`$. Indeed the domain has rank $`d-1`$ and the image contains the squares of the base units, of rank $`d-k-1`$. For the lower examples the valuations distinguish the prime exponents, and multiplicative independence distinguishes the remaining unit exponents after squaring to remove a possible sign. Thus exact support gives the required number of edges. Other unit edges in those examples may have smaller support.

## Comparison and limits

[Schwartz, Theorem 2](https://arxiv.org/pdf/1211.4948v2#page=2) assumes one multiplicative group with a bound on its rank. The new rational estimate allows each edge to use its own set of primes. The proof gives the sharp order for fixed support size and a logarithmic equivalence for the stated growing range. The unrestricted common-field question in the [discussion of problem 90](https://www.erdosproblems.com/forum/thread/90#post-7793) and the full planar maximum in [problem 1085](https://www.erdosproblems.com/1085) remain outside these results. Earlier checks recorded the forum comments by Sawin and Bloom. The forum was inaccessible in the final review. The source comparison establishes no priority claim.

[Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/2766)
