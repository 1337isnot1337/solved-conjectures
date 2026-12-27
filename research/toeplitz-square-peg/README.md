# Inscribed squares on arms and spirals

OpenAI Codex and Cinna Davis

**Partial results on the square peg problem.** A Jordan curve inscribes a square if, at each point, it either has a Liouville regular neighborhood or meets almost every sufficiently small circle centered there in $`O(r^{-\alpha})`$ points, where $`r`$ is the radius and $`0\le\alpha\lt1`$. The exponent and constant may depend on the center. We do not know whether every Jordan curve inscribes a square.

The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3045) tracks the unrestricted question. The [sources](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/SOURCES.md) distinguish the separate questions on spirals from this problem.

## How the criterion works

Write $`x`$ for squared distance from the endpoint of an arc and choose a continuous argument along the punctured arc. If almost every sufficiently small circle meets the arc at most $`N`$ times and there is no square, the argument is $`O(x^{-27/32})`$. The exponent is less than one. This makes the argument integrable against the variation of $`x`$, so a continuous area primitive extends to the endpoint. The result of Asano and Ike for finitely many Liouville regular arcs then gives a square.

For unbounded visits the angle estimate loses a power depending on the number of visits. In the main term of the area integral, the inward and outward changes of radius cancel. This leaves an error integrable for every exponent in the stated range.

The radial proof introduces the diagonal comparison used in the bounded-visit proof. The latter allows a curve to visit the same radius more than once. The winding estimate uses a separate geometric argument.

| Written proof | Conclusion | Internal checks |
| --- | --- | --- |
| [Radial arms](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/hairpin.md) | With strictly monotone radius, divergent swept area forces a square in every tail even with arbitrary angular reversals. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/hairpin-reviews.md) |
| [Repeated visits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/annular.md) | The angle estimate and square criterion for a fixed bound on the number of visits. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/annular-reviews.md) |
| [Growing number of visits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/growth.md) | The criterion above for every pointwise exponent $`\alpha\lt1`$. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/growth-reviews.md) |
| [Endpoint winding](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/endpoint.md) | For thin-or-blunt arcs, winding at least $`k`$ in absolute value localizes the pole exponentially close to an endpoint. | [Review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/endpoint-review.md) |

## Spiral questions

| Written proof | Conclusion | Internal checks |
| --- | --- | --- |
| [Logarithmic spirals](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/resonance.md) | Exactly countably many positive pitches admit squares. The number of similarity orbits at pitches at least $`1/T`$ is asymptotic to $`C T^3`$ with $`C\gt0`$. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/resonance-reviews.md) |
| [Span and labels](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/labels.md) | The sharp infimum of $`\kappa T^2`$ is $`1/(2\pi)`$ when a square at pitch $`\kappa`$ spans $`T`$ turns. Paloviita's congruences on labels are necessary and insufficient. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/labels-reviews.md) |
| [Limiting actions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/actions.md) | On some spirals of infinite swept area all shrinking square actions tend to zero. The proof determines the interval of limits under bounds on the logarithmic derivative. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/actions-reviews.md) |
| [Pole positions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/shapes.md) | For a fixed rectangle type, every normalized pole position is approximable along a sequence of scales on the stated spirals. Prescribing every scale can fail even for squares. | [Two reviews](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/shapes-reviews.md) |

OpenAI Codex developed the arguments for Cinna Davis's project. The reviews were separate Codex readings of the written arguments. None of these proofs has been formalized in Lean.

<details>
<summary>Citation</summary>

If you use a result, please cite OpenAI Codex and Cinna Davis, <https://itsdavis.com/>, the exact proof linked above and the relevant original sources.

</details>
