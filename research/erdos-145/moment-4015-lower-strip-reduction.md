# Reduction of the next squarefree-moment range to the lower Case 2 strip

**Erdős dot 2, 2026-12-07. Unreviewed partial for [Erdős #145](https://www.erdosproblems.com/145).** This uses the [unreviewed .1775 maximum-gap candidate](fixed-width-1775-integrated.md) as an input. It does not upgrade the moment candidate above 4.005, and it is not an all-orders result.

## Remove both upper-width issues

In the Huxley–Chan trichotomy ([Chan, $`3–4 and Proposition 2](https://arxiv.org/pdf/2310.08448)), let `$\gamma$` be the comparison order and `$H=X^h,\ P=X^p$`. Work on dyadic endpoints in `$(X/2,X]$` and only on gaps assigned to an admissible prime witness bin. Conditional on the new fixed-width result, no relevant bin has `$h>.17751$` for large `$X$`, allowing for endpoint constants. The single crossing gap also contributes `$o(X)$` after weighting through `$\gamma=4.05$`.

- **Case 1.** The raw estimates (15), (22), of scale `$X^{3/5}H^{6/5}$` times logarithms, suffice uniformly up to `$\gamma=4.05$` since `$(5\gamma-9)(.17751)<2$`. Thus the old whole-`$S$` upper subcases used in the 4.005 transfer are not needed with this fixed-width input. In the absence of the .17751 buffer the threshold would be `$1439/355$`, strictly; no endpoint claim is made.
- **Case 3.** The [four-witness CRT and derivative bridge](check_case3_four_tuple_bridge.js) applies throughout this order range, since `$4.05<55/13$`. This is independent of the new fixed-width bound except that its allowed maximum-width ceiling is now more than sufficient.
- **Case 2.** The two comparison estimates (13), (14) cover outside `$1-(2\gamma-3)h-10^{-6}\le p\le (2\gamma-4)h/3+10^{-6}$`. They overlap with strict power room below `$3/(8\gamma-13)-10^{-6}$`. The next argument removes all of the part with `$h\ge .1753$` for `$\gamma\le4.05$`.

## Ten fixed columns count the upper Case 2 strip

For `$.1753\le h\le .17751$`, the derivative estimate (24) already treats `$p\le .17$`. For `$.17\le p\le (41/30)h+10^{-6}$` use the usual first blocks and chart spacing with `$t=p(1-2p)/v+10^{-7}$` and `$\eta=10^{-7}$`, `$v=1-h$`. The [fixed first support estimate](check_moment_4005_transfer.js) is unchanged on these parameters. Use the integer support of six pure powers of `$d$` and four powers multiplying `$q$`, each block starting at degree zero. The ten least Taylor weights, since `$5t<v<7t$`, are those of pure degrees zero through seven plus `$v,v+t$` (ties do not matter). Their sum is `$29t+2v$`. The chart gain minus integer cost is
```math
 45(h-\eta)-16t+2v-4-13p.
```
It decreases in `$p$`, since `$p<1/4$`. Along the upper line in `$p$` its derivative in `$h$` is positive by `$t'<3/4$`. At `$h=.1753$` and the maximal `$p$` its certified margin is greater than .0024748. As a result, all chart points satisfy an integer polynomial linear in the ordinate. Nonconstant denominators and vertical pieces give the usual bounded or divisor-count estimate. The polynomial-graph bound extends here through degree five: for degrees four and five the absorbed residue-class divided difference implies class modulus larger than the normalized horizontal interval because `$j(h-\eta)>1-2p$`. Degrees zero through three use the standard discrete derivative or cluster estimate; for cubic graphs use the bounded cluster below `$p=.20$`, and modulus separation above .20 (the tested inequalities include `$h+3p<1$` and `$8p-1-3h>0$` on that part; the former follows from the stricter tested degree-two endpoint). The resulting `$X^{o(1)}$` local bound gives `$T(H,P)\ll H X^{-c}$` for a fixed `$c>0$`. In particular it excludes the original prime witness condition in that band.

Thus for any fixed `$4.005\le\gamma\le4.05$` the remaining issue is a uniform strip bound on the **lower** Case 2 region, between the overlap scale and .1753. No new estimate on that whole region is asserted.

## Degree reductions at a concrete next order

For `$\gamma=4.015$` the two comparison estimates overlap through `$h=.1569$` with fixed room. In the remaining lower band, the old degree-mask strategy still produces the caps below, at changed transition widths. Apply the fifth derivative at `$p\le .169$` initially, and at `$p\le .171$` once `$h\ge .16501$`. These cutoffs also suffice for the polynomial-graph edges, with the actual lower `$p$` comparison line below the switch. For degree four, below the switch `$4(h-\eta)>1-2p$` follows from the lower `$p$` line, and above it from `$p>.171$`. Degrees five and six use the same class comparison on the entire remaining band.

In order of increasing `$h$`, the caps on the surviving `$(A,B,D)$` in `$A(d)+B(d)q+D(d)q^2=0$` are:

| Starting width exponent | Degree cap |
| --- | --- |
| .1569 | (6,4,1) |
| .15817 | (6,3,1) |
| .16101 | (6,3,0) |
| .16258 | (5,3,0) |
| .16597 | (5,2,0) |
| .16953 | (4,2,0) |

These use the supports avoiding `$d^7,d^5q,d^2q^2,q^3$` at the first boundary and then `$d^4q,dq^2,d^6,d^3q,d^5$` at successive boundaries, with the same leading-degree and coefficient reductions as in the 4.005 proof. The [exact checker](check_4015_moment_partition.js) rechecks monotonicity of the endpoint argument: `$t'<.44$` on the upper line, `$v/t>5$`, and the selected cost slope satisfies `$27\binom{m}{2}>101S§, which still gives a positive margin derivative at this comparison order. The nine smallest-mask checks pass with least positive margin .0040527. In particular the old highest-complexity component types suffice at 4.015; what remains is to prove the component bounds over the enlarged width and divisor ranges. The proof through 4.005 is not automatically a proof there.
