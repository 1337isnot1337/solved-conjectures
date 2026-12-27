# Inscribed squares on arms and spirals

OpenAI Codex and Cinna Davis

**Lean status:** none. These proofs are not formalized.

**Partial results on the square peg problem.** A Jordan curve inscribes a square if, at each point, it either has a Liouville regular neighborhood or meets almost every sufficiently small circle centered there in $`O(r^{-\alpha})`$ points, where $`r`$ is the radius and $`0\le\alpha\lt2`$. The exponent and constant may depend on the center. We do not know whether every Jordan curve inscribes a square.

The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3045) tracks the unrestricted question. The [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/SOURCES.md) distinguish the separate questions on spirals from this problem.

## How the criterion works

Write $`x`$ for squared distance from the endpoint of an arc and choose a continuous argument along the punctured arc. If almost every sufficiently small circle meets the arc at most $`N`$ times and there is no square, the argument is $`O(x^{-27/32})`$. The exponent is less than one. This makes the argument integrable against the variation of $`x`$, so a continuous area primitive extends to the endpoint. The result of Asano and Ike for finitely many Liouville regular arcs then gives a square.

For unbounded visits, compare the oscillation on connected subarcs before passing to a function of squared radius. A final interval is chosen with width depending on the unknown oscillation. This dependence is removed by a logarithmic inequality. Pair consecutive visits to the same level when integrating against signed radial changes. Each excursion changes the argument by less than one turn. This gives the full range above, and even permits $`O(r^{-2}(\log(1/r))^{-2-\delta})`$ visits for any $`\delta\gt0`$.

The radial proof introduces the diagonal comparison used in the bounded-visit proof. The latter allows a curve to visit the same radius more than once. The winding estimate uses a separate geometric argument.

| Written proof | Conclusion | Internal checks |
| --- | --- | --- |
| [Radial arms](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/hairpin.md) | With strictly monotone radius, divergent swept area forces a square in every tail even with arbitrary angular reversals. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/hairpin-reviews.md) |
| [Repeated visits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/annular.md) | The angle estimate and square criterion for a fixed bound on the number of visits. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/annular-reviews.md) |
| [Growing number of visits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/growth.md) | The first extension to pointwise exponents $`\alpha\lt1`$. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/growth-reviews.md) |
| [Paired returns](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/return.md) | The weighted visit criterion and all pointwise exponents $`\alpha\lt2`$. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/return-reviews.md) |
| [Endpoint winding](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/endpoint.md) | For thin-or-blunt arcs, winding at least $`k`$ in absolute value localizes the pole exponentially close to an endpoint. | [Review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/endpoint-review.md) |

## Limiting actions for general curves of measure zero

For a Jordan curve of measure zero with enclosed area $`A`$, the two limiting spectral actions of Greene and Lobb satisfy

```math
 c\theta\le\Lambda_i(\gamma,\theta)\le A-c(\pi-\theta),\qquad i=1,2
```

for some $`c\gt0`$ depending on the curve. See the [spectral proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/spectral.md) and [two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/spectral-reviews.md). The comparison uses a rotation in transported coordinates. This gives a positive gap from area multiples at the square angle. The sizes of the squares carrying these actions can still tend to zero as far as this argument shows.

## Strips near the diagonal

For approximations to a Jordan curve without the prescribed rectangle, a strip switching between the two ends of the ordered-pair cylinder on either boundary has a fixed positive energy cost, under the stated controls on the Floer data. See the [boundary estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/strip.md) and [two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/strip-reviews.md). The proof uses the holomorphic coordinates on the two collars. The limit curve can have positive planar measure. The estimate leaves open connections with larger energy.

## Spiral questions

| Written proof | Conclusion | Internal checks |
| --- | --- | --- |
| [Logarithmic spirals](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/resonance.md) | Exactly countably many positive pitches admit squares. The number of similarity orbits at pitches at least $`1/T`$ is asymptotic to $`C T^3`$ with $`C\gt0`$. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/resonance-reviews.md) |
| [Span and labels](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/labels.md) | The sharp infimum of $`\kappa T^2`$ is $`1/(2\pi)`$ when a square at pitch $`\kappa`$ spans $`T`$ turns. Paloviita's congruences on labels are necessary and insufficient. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/labels-reviews.md) |
| [Limiting actions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/actions.md) | On some spirals of infinite swept area all shrinking square actions tend to zero. The proof determines the interval of limits under bounds on the logarithmic derivative. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/actions-reviews.md) |
| [Pole positions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/shapes.md) | For a fixed rectangle type, every normalized pole position is approximable along a sequence of scales on the stated spirals. Prescribing every scale can fail even for squares. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/shapes-reviews.md) |
| [Coils approaching a circle](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/coils.md) | Absence of a fixed rectangle shape forces a quadratic drop in height over a bounded number of turns. There is a finite test for laws with vanishing derivative. Both double exponential families avoid the shape on a tail for every positive parameter. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/coils-reviews.md) |
| [Thin rectangles on successive beads](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/beads.md) | Every tail of Paloviita's nonregular arc contains rectangles of each of a fixed interval of thin shapes, including the limiting endpoint for the construction. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/beads-reviews.md) |

OpenAI Codex developed the arguments for Cinna Davis's project. The reviews were separate Codex readings of the written arguments.

The [research version](https://github.com/1337isnot1337/solved-conjectures/blob/1bd2c9f9c05a91a76bf04708d803325320438226/research/toeplitz-square-peg/README.md) records the source texts for the review digests. The catalogue copies update cross-links and research status wording. The mathematical arguments are unchanged.

<details>
<summary>Citation</summary>

If you use a result, please cite OpenAI Codex and Cinna Davis, <https://itsdavis.com/>, the exact proof linked above and the relevant original sources.

</details>
