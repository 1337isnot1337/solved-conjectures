# Bollobás–Eldridge–Catlin: a simple-grid margin for simultaneous surplus part counts

**Status:** Proved exact-product packing under the stated interval, count and interface hypotheses. It gives a way to tolerate bounded oversize pieces without routing double cells. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Let the two graphs share order n. The source partition has P parts with orders in $`[m,M]`$, and the target partition Q parts with orders in $`[l,N]`$, with $`0<m<M`$ and $`0<l<N`$. These are **part-order bounds**, not graph degrees. Set

~~~math
r=P-N,\qquad s=Q-M,\qquad \sigma=MN-n.
~~~

Assume $`r,s,\sigma\ge0`$. A sufficient condition for a simple incidence grid with the prescribed part orders is

~~~math
(rm+\sigma)(sl+\sigma)\ge (M-m)(N-l)\sigma.
~~~

Given the grid, sufficiently small size-weighted exterior degree on both sides gives packing by the weighted [simple-grid conflict audit](https://github.com/1337isnot1337/solved-conjectures/blob/f544d24ddfdcc6a283c8b6b94f69b255b9143e8e/results/bec-matched-triangle-factors/TWO-SIDED-SPARSE-INTERFACES.md#weighted-interface-criterion-without-a-lower-piece-size-bound). That random-assignment argument needs the grid and these interface bounds, not the cap-degree arithmetic that originally provided a grid.

## One crossing suffices for all bipartite cuts

For a subset of k rows, its demand is at most $`H(k)=\min(kM,n-(P-k)m)`$. The permissible column sum is $`G(k)=\sum_j\min(k,\beta_j)`$, with $`\beta_j`$ the individual target part sizes. View k as real in $`[0,P]`$. The lower cap function G is concave, while H is linear on either side of the single crossing

~~~math
k_0=\frac{n-Pm}{M-m}.
~~~

At the endpoints $`G(0)=H(0)=0`$ and $`G(P)=H(P)=n`$ because $`P\ge N`$. Thus it is enough to check k₀; the interpolation then handles all integer cuts. For $`k_0\le l`$ use $`G(k_0)=Q k_0\ge M k_0`$. For $`k_0\ge N`$ we have $`G(k_0)=n`$. In the remaining case, convexity of $`(x-k_0)_+`$ gives its secant upper bound on $`[l,N]`$, so

~~~math
n-G(k_0)\le\frac{n-Ql}{N-l}(N-k_0).
~~~

Substitute

~~~math
N-k_0=\frac{rm+\sigma}{M-m},\qquad
n-H(k_0)=\frac{m(rM+\sigma)}{M-m},\qquad
\frac{n-Ql}{N-l}=M-\frac{sl+\sigma}{N-l}.
~~~

The desired inequality $`n-G(k_0)\le n-H(k_0)`$ becomes exactly the assumed product condition after canceling rmM. Thus all degree cuts hold and integral flow gives the simple grid. This derivation also covers $`k_0=0`$ or $`k_0=P`$ by the endpoint conditions.

## Use at the BEC boundary

For caps plus one A,B and $`n=AB-1`$, suppose all parts have orders between fixed positive fractions of A and B and the upper bounds $`M=A+u`$, $`N=B+v`$, where u,v are bounded nonnegative integers. Then $`\sigma=Av+Bu+uv+1=O(A+B)`$. In particular, the clean sufficient condition

~~~math
rs\ge \frac{(M-m)(N-l)}{ml}\,\sigma
~~~

follows by discarding the positive σ terms in both factors. It applies when the surplus counts above the **opposite maximum part sizes** have product at least a fixed constant times A+B. This can tolerate bounded oversize in both partitions even when ordinary incidence arithmetic based only on AB−1 is insufficient. The [pivot extraction reduction](https://github.com/1337isnot1337/solved-conjectures/blob/386cfddaeca99118f422a3c7148b2c10a9a74fb5/research/bec-near-clique-pivot-no-degree-gap.md) supplies bounded oversize and sparse interfaces but does not guarantee this count surplus or the lower size bound for the last remainder.

**Attribution.** The simple bipartite degree criterion is classical; see [Ryser](https://doi.org/10.4153/CJM-1957-044-3). The packing step uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Original BEC attribution is to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin; see [Kim–Liu](https://arxiv.org/abs/2612.10346) for the unrestricted asymptotic and bounded-cap exact cases. This interval certificate is sufficient only; no priority claim or general resolution is made.
