# The largest family of congruent or similar triangles in even dimensions

OpenAI Codex and Cinna Davis · 26 December 2026

On $`12k+1`$ points in six dimensions, which triangle shape can occur most often? For all sufficiently large prime $`k`$ the only answer is equilateral. For all sufficiently large composite $`k`$ an isosceles triangle with unequal base and legs wins. If every copy must also have the same size, the equilateral triangle wins for both kinds of $`k`$.

Erdős and Purdy asked for both maxima in §4 of *Some extremal problems in geometry* (1971), p. 251, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their definitions in Part III are at <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2>. We optimize the point set and one triangle type, counting each unordered noncollinear triple once. The type can change with $`n`$. Similarity allows each triple its own scale. Congruence requires the same three lengths throughout.

## Exact counts

Fix $`d=2r\ge6`$. The following formulas hold for all sufficiently large $`n`$ depending on $`d`$. Write $`n=2rb+2c+e`$ with $`0\le c<r`$ and $`e\in\{0,1\}`$. Use $`r`$ circle sizes $`b_i`$, consisting of $`r-c-e`$ copies of $`2b`$, $`e`$ copies of $`2b+1`$ and $`c`$ copies of $`2b+2`$. Put

```math
\begin{aligned}
 E(x)&=4\lfloor x/12\rfloor+\max\{0,(x\bmod12)-8\},
 \\ R&=\sum_{i\lt j\lt l} b_i b_j b_l+
 \sum_i(b_i-\mathbf1_{4\nmid b_i})(n-b_i),
 \\ A&=R+\sum_i E(b_i).
\end{aligned}
```

Clemen, Dumitrescu and Liu proved the equilateral counts $`R`$ at one size and $`A`$ at arbitrary sizes. See Proposition 25 and Theorem 3 of <https://doi.org/10.1112/blms.70452>, <https://arxiv.org/pdf/2507.19841#page=16> and <https://arxiv.org/pdf/2507.19841#page=2>.

Allowing every triangle shape gives the following maxima.

* For congruence, $`C_{2r}(n)=R`$. Every maximizing family is equilateral.
* For similarity, $`S_{2r}(n)=A`$ and only equilateral triangles attain it, except in the six-dimensional cases below.

In dimension six write $`n=12k+\sigma j`$ with $`0\le j\le6`$, $`\sigma=\pm1`$. Either representation works at $`j=6`$. Precisely when $`k`$ is composite and $`j=1,2,3`$, put $`m=4k`$ and let $`p`$ be the least prime factor of $`k`$. Then

```math
 S_6(n)=m^3+(6+\sigma j)m^2+4\sigma j m+
 \mathbf1_{j=3}(4-2\sigma)-16p>A .
```

## Why the least prime factor appears

Every extremizer lies on circles with one common center in mutually perpendicular planes. Three unit circles give squared side lengths $`2,2,2`$ for all triples taking one site per circle. Changing the third radius to $`\sqrt t`$ gives $`2,1+t,1+t`$ throughout. The difference comes from triples using only one or two circles.

On a unit circle, a pair used with the third circle must be a quarter-turn apart. A pair used with the other unit circle must instead subtend $`\alpha`$ with $`\cos\alpha=(t-1)/(t+1)`$. To compete with the equilateral count, the two rotations must generate a finite group of order $`L>4`$ dividing $`4k`$. Internal triangles cost two endpoints in each of $`L`$ columns on each unit circle. This gives a loss of $`4L`$. The smallest admissible order is $`4p`$ in the winning cases.

There are $`\lfloor(2p/\pi)\arccos(-1/3)\rfloor-1`$ winning shapes in each exception, with one point set up to Euclidean similarity per shape. This number grows without bound along squares of primes.

The unrestricted question remains open. This result covers fixed even dimensions at least six and leaves odd dimensions and smaller even dimensions open. It gives no explicit threshold in $`n`$.

OpenAI Codex developed the proof and checked the geometric and arithmetic arguments in separate mathematical reviews.

* Proof and equality cases — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/PROOF.md>
* Source comparison and review — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/REVIEW.md>
**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both maxima, the optimal point sets, the exceptional cases in dimension six and the [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-triangle-shapes). No published theorem is assumed.

<details>
<summary>Citation</summary>

If you use this result, please credit OpenAI Codex and Cinna Davis, *The largest family of congruent or similar triangles in even dimensions* (2026). Cite <https://itsdavis.com/> and the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/PROOF.md>. Please cite Erdős and Purdy for the question, Clemen, Dumitrescu and Liu for the equilateral counts, and the original authors of other results you use. For author background, Cinna Davis's profiles are <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

For the Lean proof, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4027](https://github.com/1337isnot1337/solved-conjectures/pull/4027)).

</details>
