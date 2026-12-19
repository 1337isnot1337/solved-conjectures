# Moment transfer after completing the (5,3,0) cap

**Composite draft, unreviewed.** The current collection of strip arguments gives the candidate real-order range
```math
 0\le\alpha<409/104=3.932692307\ldots .
```
This does not settle the endpoint, the fourth moment, or the full Erdős #145 conjecture.

Use [Chan, Lemma 1 and (12)–(14), (15), (22)](https://arxiv.org/pdf/2310.08448), exactly as in [the earlier 3.927 transfer](narrow-fourth-moment-strips.md). Fix $`\alpha<\beta<409/104`$, taking $`\beta`$ close to the upper endpoint if needed. For $`h=\log_X H\le13/80=0.1625`$, the two Case 2 comparison ranges at $`\beta`$ overlap with a uniform strict power margin: $`(13/80)(8\beta-13)<3`$, with equality only at $`\beta=409/104`$. Hence the polylogarithmic factors are harmless across that overlap.

For $`h\ge13/80`$ the power-four comparison already covers Case 2. In the lower strip this follows from [three newly completed caps](cap-530-complete.md) and their linked $`(5,2,0)`$ and $`(4,2,0)`$ proofs, plus the existing direct ten-column bounds above them (outside the transition strip use the published comparisons). In the upper strip use [the frontier](fourth-moment-frontier.md), the existing cubic residual estimates and [the upper pole-cancellation draft](upper-fourth-pole-cancellation.md); tile the fixed-width bound beyond $`h=0.1889`$. As before, bounding the whole $`T`$ suffices wherever it is used; otherwise use the full pair estimate or add the separately estimated sextuple cases. The comparison at four implies the weaker required comparison for $`\alpha<\beta<4`$.

For $`h<0.1817`$, the raw Case 1 bound $`O_{\log}(X^{3/5}H^{6/5})`$ still satisfies the required $`\beta`$ comparison with room, since $`0.1817(\beta-9/5)<2/5`$; at $`h\ge0.1817`$ the existing upper-band estimates already give the asserted comparison or $`T`$ bound. Case 3 uses (12) as in the previous transfer, with $`P\gg H\log H`$; at any $`\alpha<\beta<4`$, the strict moment exponent also absorbs slack when needed. Additive estimates of type (9), (10), or (11) combine by using the dominant alternative; lowering the exponent from $`\beta`$ only relaxes them. Apply Chan's lemma dyadically and convert the upper endpoint convention to the original lower-endpoint convention using any exponent $`\alpha'`$ strictly between $`\alpha`$ and $`409/104`$, as in the earlier draft.

The new ingredient in this transfer is the cutoff $`13/80`$, not an improvement of (12)–(14). Below $`13/80`$ the full power-four transition remains, and no subpower bound for the maximum gap has been obtained.
