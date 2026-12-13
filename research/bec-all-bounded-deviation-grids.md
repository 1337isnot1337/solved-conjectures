# Bollobás–Eldridge–Catlin: automatic grids for all bounded-deviation profiles

**Scope:** Exact-product packing in the two-sided partition class below, with no extra sign-pattern or routing-certificate condition. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Let N and D be positive integers with

~~~math
N\ge 8(D+1)^2+D.
~~~

Suppose each of two graphs of order $`N^2-1`$ and maximum degree at most N−1 has a partition into N parts of sizes between N−D and N+D. With the weighted sparse-interface test of the [neutral-part theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8625f3b7a0d59511694b2bc52f2b954837fafbe5/research/bec-automatic-mixed-signed-grids.md), the graphs pack. This permits D growing as a fixed constant times $`\sqrt N`$. The split can contain any mixture of positive, negative and zero deviations.

## Proof

Write $`U_H,U_F`$ for the two positive-deviation sums and $`R=U_H+U_F+1`$. The deficit sums are $`U_H+1,U_F+1`$. Set $`f=\lceil U_F/N\rceil`$ and $`h=\lceil U_H/N\rceil`$. The [no-neutral flow theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b6a9e264aba3b8dd0e8f7e22c9bf24d14eb352f4/research/bec-mixed-grids-without-neutral-parts.md) applies whenever $`R\ge4(D+f)(D+h)`$. Its only other assumptions are already satisfied by the degree, deviation and weighted bounds used here.

1. If $`R\ge16D^2`$, use $`f,h\le D`$, since the positive sum on each side is at most ND.
2. If $`N<R<16D^2`$, then $`U_H,U_F<16D^2<2N`$ and $`f,h\le2`$. For D=1 this interval is empty, and for $`D\ge2`$, $`N\ge4(D+2)^2`$ follows from $`8(D+1)^2-4(D+2)^2=4(D^2-2)`$. Thus R passes the flow criterion.
3. If $`4(D+1)^2\le R\le N`$, both ceilings are at most one, so the flow criterion again applies.
4. Otherwise $`R<4(D+1)^2`$. Each nonzero deviation is an integer of absolute value at least one. On each side the total absolute deviation is $`2U+1\le2R-1<8(D+1)^2`$, so at least D parts are neutral on each side. Apply the neutral-part theorem.

Every case produces the signed grid and the same weighted conflict estimate. No change in the required interface bound is made, including when some positive deviations are one. The graph packing conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin; compare the general asymptotic result of [Kim–Liu](https://arxiv.org/abs/2612.10346). The two cited research arguments carry the integral flow and [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) dependencies. This consequence follows directly from those hypotheses and makes no literature priority claim.
