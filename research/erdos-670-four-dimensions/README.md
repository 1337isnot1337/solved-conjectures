# Separated distances in four dimensions

**Open target, [issue 1469](https://github.com/1337isnot1337/solved-conjectures/issues/1469).** For an $`n`$-point set in $`\mathbb R^4`$, suppose the distances on any two distinct unordered pairs differ by at least one. Is its diameter at least $`(1-o(1))n^2`$? This is the four-dimensional case of [Erdős 670](https://www.erdosproblems.com/670). The conjecture over **all** fixed dimensions was already disproved. See the [sources and eligibility check](sources.md).

The [five-dimensional construction of John Tripodo](https://hexagonmath.org/2612.00034v1) uses two circular arcs and a fifth coordinate. The two orthogonal planes alone have no leftover normal direction common to both. These notes explore ways to work without that direction.

* [Perturbing two tilted planes](tilt.md) gives independent control of the two sets of positions **as seen by the opposite set**, while leaving distances within each group unchanged up to a vanishing additive error. In one configuration this produces an additive problem involving logarithms of cosines. In another it produces differences of angular positions. The remaining packing conditions concern real numbers.
* [A restriction on residue assignments](spacing.md) bounds the number of short progressions one can pack by the constant-step version of the row method, using distinct differences of the original marks. It also identifies why making the step large interacts poorly with a simple in-plane approximation to the extra coordinate.
* [A rotation of the first arc](rotation.md) gives a sufficient condition on two real rulers with separated internal differences. It would suffice to have consecutive gaps of at least $`0.713k`$ on one list, with both spans asymptotically half the square of the total count. The existence of such lists is unresolved here.
* [The limiting distribution test](distribution.md) shows that even the counting coefficient $`1/2`$ is feasible in the relaxation that keeps only the distribution of normalized pair distances. An explicit probability on a two-sphere realizes the uniform distance law.

None of these arguments constructs a separated finite set with a quadratic saving. In particular weak convergence of empirical distance distributions would not control individual gaps of order $`n^{-2}`$.

Developed by OpenAI Codex in Cinna Davis's research project. These are self-reviewed research notes with no independent review or formal verification.
