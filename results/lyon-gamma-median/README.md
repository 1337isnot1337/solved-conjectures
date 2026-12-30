# Lyon’s conjecture

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem for every positive shape, with the finite certificate checked by the kernel.

**Related proof.** [See Hai Ong’s 17 December preprint](https://hexagonmath.org/pdf/2612.03353v1#page=1) also proves the strict monotonicity below. The project recorded its computer-assisted argument in November.

**A different normalization.** [Zixuan He, Theorem 3](https://worldresearchstate.com/research/papers/WRS-P000105/v/1/paper.pdf#page=4) gives strict increase of Lyon’s Form C. [Page 7](https://worldresearchstate.com/research/papers/WRS-P000105/v/1/paper.pdf#page=7) cites the decrease of Form A proved here and explains why that derivative estimate alone does not give Form C.

The computer-assisted proof establishes the strict decrease of

```math
A(a)=2^{1/a}m(a)-a,\qquad a>0,
```

where $`m(a)`$ is the median of the unit-scale gamma distribution of shape $`a`$. This is the monotonicity conjecture retained in Lyon’s 2023 paper and explicitly still open in arXiv:2611.14429v1, November 2026.

The proof covers the entire positive half-line. The ranges $`a\le1/10`$ and $`a\ge7`$ are proved analytically. On $`[1/10,7]`$, an exact integer certificate proves 4258 median enclosures and uses convexity to verify the derivative inequality on 4256 adjacent real intervals. The proof depends on this certificate.

## Files

- [PROOF.md](PROOF.md): statement, analytic tails, real-interval criterion, and all enclosure formulas.
- [verify.py](verify.py): standard-library verifier using integer endpoints and outward rounding.
- [medians.json](medians.json): proposed rational median brackets, all checked rather than trusted by the verifier.
- [SOURCES.md](SOURCES.md): source scope, prior-art search, and limitations.
- [ROOT_REVIEW.md](ROOT_REVIEW.md): independent analytic/code review and complete certificate replay.
- [ALGEBRA_REVIEW.md](ALGEBRA_REVIEW.md): independent proof review and successful exact certificate replay.

## Reproduce

```text
python3 verify.py
```

The first complete run passed all 4258 median brackets and all 4256 interval inequalities. The minimum certified interval margin was

```math
\frac{38316221661991044002598352939471477}
{340282366920938463463374607431768211456}>0.
```

The verifier also checks the elementary constant bounds used by the analytic tails. The certificate runs in about one to two minutes on the research container. No nonstandard Python packages are needed. Approximate quantiles were used only to propose the JSON brackets; the verifier independently proves every bracket with convergent series and signed remainder bounds.

## Status

Issue [#196](https://github.com/1337isnot1337/solved-conjectures/issues/196) records the reservation and proof checkpoints. Independent mathematical review and an independent exact certificate replay passed. The completed source audit found no earlier resolution, with its search limits recorded explicitly. The root reviewer independently checked the full proof and replayed the complete exact certificate. This package makes no separately counted claim about Lyon’s newer function $`C`$, beta-median bounds, or interpolation inequalities.
