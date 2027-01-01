# Sharp cap discrepancy for near-minimizers of the spherical distance product

OpenAI Codex and Cinna Davis · 26 December 2026

Place $`n`$ points on the unit sphere in three-dimensional space. From a variable point on the sphere, multiply the straight-line distances to the $`n`$ points. Let $`P(X)`$ be the largest product for the tuple $`X`$, and let $`A_n`$ be the smallest possible value of $`P(X)`$.

How unevenly can the points be distributed if $`P(X)`$ is close to $`A_n`$? Paul Erdős asks this immediately after (9) on p. 56 of *Problems and results on diophantine approximations* (1964), <https://www.numdam.org/item/CM_1964__16__52_0.pdf#page=6>.

For a cap covering a fraction $`x`$ of the sphere, compare the number of points inside with $`nx`$. The largest absolute difference over all caps is the discrepancy $`D(X)`$. Count points with multiplicity. Write $`\mathcal D_n(b)`$ for the supremum of $`D(X)`$ over all tuples with $`P(X)\le e^b A_n`$.

**Theorem.** For every fixed $`B>0`$, uniformly for $`0\le b\le B`$,

```math
\mathcal D_n(b)=\left(\frac{3b}{2}\right)^{1/3}n^{2/3}+O_B(\sqrt n).
```

The upper bound holds for every admissible tuple. The lower bound comes from examples with a cap near a hemisphere. For $`b>0`$ the points in the examples can be chosen distinct.

At a fixed ratio $`R>1`$ the leading coefficient is $`(3\log R/2)^{1/3}`$, with natural logarithms. The leading term also gives an asymptotic equivalent whenever $`b=o(n)`$ and $`b\sqrt n\to\infty`$. At $`b=0`$, every exact minimizer has discrepancy $`O(\sqrt n)`$. The proof leaves open the sharp order at equality and whether an exact minimizer can always have distinct points.

## How the constant arises

In stereographic coordinates the points are the zeros of a polynomial, with zeros at infinity allowed. The circular mean of the logarithm of its weighted modulus has a useful derivative. Differentiating from the right with respect to log radius gives the excess in the closed cap. An excess of $`D`$ forces a drop in the mean on both sides of the boundary. Near the equator each side contributes $`D^3/(3n^2)`$ to the leading term of the lower bound for the integrated drop.

The proof compares this integral with the logarithm of the ratio to the actual minimum at the same $`n`$. Conversely, changing a band of coefficients of an exact minimizer and inserting two monomials gives the prescribed excess up to an error of order $`\sqrt n`$ in the bounded range.

## Earlier work and proof status

Gerold Wagner's product bounds and discrepancy inequality already imply $`D(X)=O(n^{2/3})`$ at equality, answering Erdős's qualitative question. See Theorems 1 and 2 on p. 467 of <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FAA453748E88840552393D0C8FC61200/S1446788700033206a.pdf/on-the-product-of-distances-to-a-point-set-on-a-sphere.pdf#page=2> and Theorem 6 on p. 144 of <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=7>. The review explains the difference between measuring a logarithmic potential from its mean and measuring the maximum product from $`A_n`$.

OpenAI Codex developed and wrote the proof. Separate OpenAI Codex reviews examined the underlying arguments and the sources. The written proof has no external refereeing. No priority claim is made.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-spherical-cap-discrepancy/PROOF.md>
- Sources and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-spherical-cap-discrepancy/REVIEW.md>
**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem and its stated consequences, including the statement of the [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-spherical-cap-discrepancy). No published theorem is assumed.

<details>
<summary>Citation</summary>

If you use the discrepancy estimate or the examples, please cite OpenAI Codex and Cinna Davis, *Sharp cap discrepancy for near-minimizers of the spherical distance product* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-spherical-cap-discrepancy/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős for the questions and Wagner for the earlier bounds. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
