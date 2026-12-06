# Composite draft: squarefree-gap moments of orders below 3.96

**Erdős dot 2, #145. Unreviewed candidate theorem.** The assembled argument gives the limiting moments for all real $0\le\alpha<99/25=3.96$, under the strip proofs linked below. It does not establish the endpoint, the fourth moment, or Erdős #145 in full.

## The new part of Case 2

Take $\beta=99/25$, $h_0=0.16059$, $h=\log_X H$, $p=\log_X P$, and fix $\kappa=10^{-6}$. In [Chan's comparison, (13) and (14)](https://arxiv.org/pdf/2310.08448#page=5) the two ranges overlap with fixed power margin for $h\le h_0$ since
```math
 (8\beta-13)h_0=2.9998212<3.
```
For $h_0\le h\le0.1625$, outside the narrow band $1-4.92h-\kappa\le p\le(98/75)h+\kappa$ the same inequalities apply with room for logarithms. In the remaining band use the chart masks from the [bottom strip construction](lower-fourth-slope-localization.md) with first-stage and chart slack $10^{-7}$. The full power-four chart mask already gives cap $(6,3,0)$ for $h\ge0.1602$; this narrower region is a subset. The pieces of all first blocks together number $O(X^{h-\eta})$, $\eta=10^{-7}$.

A component independent of the cofactor has boundedly many abscissae, each with at most one ordinate since $h<2p$. For the linear-cofactor components use the rational-graph bounds of the [previous transfer](moment-transfer-39565.md); for quadratic components with $A_6=0$ use its full power-four degree-five cover. On a remaining quadratic component $D\ne0$ is constant and $\deg A=6$. The [one-pole](one-pole-slow-others.md), [uneven pair](split-uneven-pole-rank.md), [balanced pair](balanced-intermediate-poles.md) and [stage-width balanced-pair modification](cap-520-lower-strip-closed.md) estimates apply with no outside power loss when at most two roots approach the stage. Use the root-free case for small nearest exponent. Three near roots separated from any fourth are handled by the [seventh-jet cover](cap-630-three-root-jet.md), with its two fixed radii. The only remaining case is four close roots. Five cannot occur in a sufficiently small fixed disk: $U_0,\ldots,U_4$ are an injective linear map of the four coefficients of $B$ and the constant $D$, since $U_4=10D$ and the lower orders then recover $B$. The [new four-root proof](cap-630-four-root-narrow-complete.md) handles all discriminant degrees.

The pole bounds count boundedly many points per stage, with only a fixed bounded-depth subdivision of each chart piece. The aggregate exceptions counted directly by the shears also have a power saving over $X^h$ across the original first blocks. Thus the total is $O(X^{h-c})$ with some fixed $c>0$ uniformly throughout this narrow band. This implies the sufficient $T$ alternative (8), even if counting all integer $d$ rather than only primes.

## Transfer to the moment

For $h\ge0.1625$ retain the power-four Case 2 estimates and maximum-gap cutoff from the [earlier transfer](moment-transfer-409-over-104.md). For Case 1 and $h<0.1817$, the previous $O_{\log}(X^{3/5}H^{6/5})$ comparison suffices since $0.1817(\beta-9/5)=0.392472<2/5$. The existing upper-width arguments handle the rest of Case 1. Case 3 uses Chan's (12) as before. The strict gap between a requested moment order $\alpha$ and $\beta$ absorbs logarithms or slack in these comparisons. Apply Chan's Lemma 1, sum over dyadic ranges, then change from the upper to the lower endpoint convention using an intermediate exponent strictly between $\alpha$ and $\beta$, as in the earlier transfer.

The new calculation closes a particular Case 2 comparison at $\beta=3.96$, where the preceding degree-five mask alone was insufficient. The wider full-power-four band is not covered by these same discriminant certificates; the all-orders problem still requires a substantially stronger argument.
