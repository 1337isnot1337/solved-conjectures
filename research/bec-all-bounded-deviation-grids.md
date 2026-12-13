# Bollobás–Eldridge–Catlin: automatic grids for all bounded-deviation profiles

**Scope:** Exact-product packing in the two-sided partition class below, with no extra sign-pattern, cap-ratio or routing-certificate condition. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Let degree caps plus one be A and B, and let $`L=\min(A,B)`$. Let D be a positive integer with

~~~math
L\ge 8(D+1)^2+D.
~~~

Suppose the graphs have order AB−1. The graph capped at A−1 has B parts of orders between A−D and A+D; the graph capped at B−1 has A parts of orders between B−D and B+D. With the weighted sparse-interface test of the [neutral-part theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8625f3b7a0d59511694b2bc52f2b954837fafbe5/research/bec-automatic-mixed-signed-grids.md), the graphs pack. This permits D growing as a constant times $`\sqrt L`$, even when one cap is arbitrarily larger than the other. The split can contain any mixture of positive, negative and zero deviations.

## Proof

Write $`U_H,U_F`$ for the two positive-deviation sums and $`R=U_H+U_F+1`$. The deficit sums are $`U_H+1,U_F+1`$. Set $`f=\lceil U_F/B\rceil`$ and $`h=\lceil U_H/A\rceil`$. The [no-neutral flow theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b6a9e264aba3b8dd0e8f7e22c9bf24d14eb352f4/research/bec-mixed-grids-without-neutral-parts.md) applies whenever $`R\ge4(D+f)(D+h)`$. Its degree, deviation and weighted bounds already hold here.

For $`R\ge L`$, write $`q=U_F/B`$ and $`t=U_H/A`$. We have $`q+t\le(R-1)/L`$. The A parts on the F side imply $`U_F\le AD`$, so $`qt\le DU_H/B\le D(R-1)/L`$. With $`f\le q+1`$ and $`h\le t+1`$,

~~~math
4(D+f)(D+h)\le 4(D+1)^2+4(2D+1)(R-1)/L.
~~~

The first term is at most R/2 because $`R\ge L\ge8(D+1)^2`$. The second is at most (R−1)/2 because $`L\ge8(D+1)^2\ge8(2D+1)`$. Thus the flow criterion holds without comparing A and B.

If $`4(D+1)^2\le R<L`$, then $`f,h\le1`$ and the flow criterion again holds. In the remaining case $`R<4(D+1)^2`$. The number of nonneutral parts on each side is at most the total absolute deviation $`2U+1\le2R-1<8(D+1)^2`$. Since there are at least L parts on either side, there are at least D neutral parts on both sides. Apply the neutral-part theorem.

Every case produces a signed grid and the same weighted conflict estimate. No change in the interface bound is made, including when some positive deviations are one. The graph packing conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin; compare the general asymptotic result of [Kim–Liu](https://arxiv.org/abs/2612.10346). The two cited research arguments carry the integral flow and [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) dependencies. This consequence follows directly from those hypotheses and makes no literature priority claim.
