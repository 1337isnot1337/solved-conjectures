# Even orders in the Erdős–Herzog–Piranian distance product problem

[Problem 1045](https://www.erdosproblems.com/1045) · [Conjecture 4](https://arxiv.org/pdf/2603.07088v1#page=4) · [Sources and audit](audit.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1379)

**Partial result.** For $`n\ge1600`$, draw the pairs at distance two in any configuration maximizing

```math
\prod_{i\ne j}|z_i-z_j|,\qquad z_i\in\mathbb C,\qquad
|z_i-z_j|\le2 \quad(i\ne j).
```

This graph is connected and contains **exactly one cycle**, which is odd. Every active distance constraint has a strictly positive multiplier. The conclusion holds in both parities. The new application is to even orders.

## The classification beyond this result

[Cambie, Decadt, Dong, Hu and Tang](https://arxiv.org/abs/2603.07088v1) ask for much more. At every even $`n\ge6`$ must the cycle have length exactly $`n-3`$ with three pendant edges? Must there be reflection symmetry, and also threefold rotational symmetry when $`6\mid n`$? Version 1 phrases the conjecture for even orders without an explicit exception. Its $`n-3`$ cycle description requires $`n\ge6`$. The four-point case falls outside that description. [Hu's eventual theorem](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf) gives the stronger conclusions for sufficiently large even orders. On 28 December [Brian Yu](https://hexagonmath.org/pdf/2612.09875v2#page=1) reported a classification for all orders, including the cycle of length $`n-3`$ with three leaves for all even $`n\ge6`$. His [account of the argument](https://hexagonmath.org/pdf/2612.09875v2#page=3) credits the structural result here and Hu’s eventual classification. We have not independently checked the new claim.

[Yu’s Theorem 5](https://hexagonmath.org/pdf/2612.09875v2#page=7) also extends the structural result here. For every $`n\ge3`$ it gives exactly $`n`$ diameter pairs and strictly positive multipliers at every local maximum with nonzero product. The graph consists of one odd cycle with every other vertex attached directly to the cycle. Yu credits the graph argument and the two-motion test here.

## Proof

1. [Diameter graph and multipliers](graph.md). The graph is either a tree or has one odd cycle. Bridge multipliers are positive.
2. [Two motions on a spanning tree](trace.md). A tree or a vanishing multiplier would allow two angular velocities. Their second variations add up to a translation-invariant scalar. Eliminating the multipliers gives a strict inequality in the coordinates alone. This step holds at every order $`n\ge3`$.
3. [Fourier comparison](fourier.md). Align the sites with a regular polygon, then move the origin until the squared radii have zero first harmonic in polygon order. From 1,600 points onward a polynomial in the angles contradicts the strict inequality.

The last step uses [Puniru's chord-layer entropy estimate, version 1](https://github.com/Puniru01/erdos-1045-note/blob/52b7221ac5943e292fd88cf5100aac5f829e3bb0/Note.tex#L90-L121), including its computer-assisted bounds. The [external result on odd orders](https://github.com/Puniru01/erdos-1045-note/blob/52b7221ac5943e292fd88cf5100aac5f829e3bb0/Note.tex#L122-L145) is credited separately.

[Yuxuan Zhou’s paper](https://aixiv.online/pdf/2612.04400#page=1) gives the perimeter and chord-layer entropy inequalities. On [page 26](https://aixiv.online/pdf/2612.04400#page=26) Zhou describes the same results and certificates in the 12 December release.

## Verification

Written proof and author audit. There is no Lean formalization of this result, independent mathematical review or external refereeing. The following checks require only Python's standard library. Run them in this directory with assertions enabled.

```bash
python3 -I -B check_trace.py
python3 -I -B check_fourier.py
```

The [first](check_trace.py) tests the identities on rational data. The [second](check_fourier.py) checks the constants in the proof. The [audit](audit.md) explains their scope and the external input.
