# Bollobás–Eldridge–Catlin: sublinear moderate-degree populations on both sides

**Status:** Proved an exact two-sided BEC subcase with no cap-ratio assumption, supplied partition, degree gap, or near-regular side. Both inputs retain a fixed linear neighborhood-defect bound and the stated tradeoff in moderate-degree populations. Direct written self-audit only; no independent review, Lean, priority claim or unrestricted resolution.

Fix $`C>0`$ and $`0<\tau<1`$. Consider two $`n`$-vertex graphs of degree caps plus one $`A,B`$, sufficiently large, with $`AB\le n+1`$. At every vertex the open neighborhood misses at most $`CA`$ pairs in the first graph and $`CB`$ in the second. A first-graph vertex is moderate if its degree is at most $`(1-\tau)A`$, and likewise at cap B. There are fixed constants $`K,K_0`$ depending only on $`C,\tau`$ such that the graphs pack if there are real $`r,s\ge K_0`$ with $`rs\ge K_0(A+B)`$ and the numbers of moderate vertices are at least

~~~math
K(n/A+Ar),\qquad K(n/B+Bs)
~~~

respectively. At comparable growing caps near the exact product, take $`r,s`$ of order $`\sqrt{A+B}`$: on each side $`O(n^{3/4})`$ moderate vertices suffice, rather than a positive fraction of the order. The asymmetric theorem needing only cap-scale moderate vertices on one side retains a stronger near-regularity condition on the other.

## Derive the required two part-count surpluses

Use the [moderate-degree pivot decomposition](MODERATE-DEGREE-NEAR-CLIQUES.md) with a core threshold $`\tau/8`$, a stopping parameter $`\mu`$, and a satellite parameter $`\lambda\ll\mu`$. All constants are chosen before the caps grow, independently of their ratio. Let $`M=A+u`$ and $`N=B+w`$ be the upper part orders supplied by the decomposition, and $`m,l`$ its lower bounds on regular parts, fixed positive fractions of $`A,B`$. The special terminal part, if nonempty, has order below half the regular residual chunk size and in particular $`<M`$ or $`<N`$. All regular residual chunks have order bounded below by a fixed fraction of their cap. Following the quoted proof, until residual maximum degree drops below $`(1-\tau/2)A`$, moderate vertices can occur only as satellites. Each block uses $`\Omega(A)`$ vertices and captures only a fixed number of moderate satellites. Thus among the initial moderate vertices at most $`K_1 n/A`$ land in these early blocks. All remaining moderate vertices land in parts of order at most $`(1-\tau/3)A`$. The analogous statement holds on the other side.

Let $`D_H`$ be the number of those remaining moderate vertices. If P counts regular source parts, then

~~~math
P+1\ \ge\ \frac{n}{A+u}
  +D_H\left(\frac{1}{(1-\tau/3)A}-\frac{1}{A+u}\right).
~~~

The first term is at least $`B-uB/A-1`$ since $`n\ge AB-1`$. The coefficient of $`D_H`$ is at least $`\tau/(3A)`$. From $`D_H\ge KAr+(K-K_1)n/A`$ and $`n/A^2\ge B/A-1/A^2`$, a sufficiently large fixed K absorbs the entire $`uB/A`$ loss and all fixed additive losses, and guarantees $`P\ge B+w+r=N+r`$. This choice does not require $`B/A`$ bounded. The transposed argument shows that the count Q of regular target parts is at least $`A+u+s=M+s`$. Choose one K working for both sides.

## Realize the simple grid with both small remainders pinned

Forbid the one intersection of the two special parts, if they both exist. If $`n\ge MN`$, then for $`1\le k<N`$ total unrestricted column capacity is at least $`kn/N\ge kM`$. Removing the special cell can reduce capacity by at most one and only if the chosen rows contain the special row, whose order is strictly less than M. Its row demand is already at most $`kM-1`$. For $`k\ge N`$ the unrestricted capacity is n and the special cell cannot reduce it, since the special column order is at most $`N-1`$. These are all cuts.

If $`AB-1\le n<MN`$, put $`\sigma=MN-n>0`$, $`r'=P-N\ge r`$, $`s'=Q-M\ge s`$. The [robust interval crossing calculation](MODERATE-DEGREE-NEAR-CLIQUES.md) suffices when

~~~math
(r'm+\sigma)\bigl(s'l+\sigma-(N-l)\bigr)
\ \ge\ (M-m)(N-l)\sigma .
~~~

For clarity, its capacity envelope uses $`\sum_{\rm regular\ columns}\min(k,n_j)+\min(k-1,t)`$ on $`k\ge1`$, where t is the special column's order, and uses the two affine pieces of $`\min(kM,n-m(P-k)_+)`$ for row demand. Below l the regular columns suffice because $`Q\ge M`$; at $`k\ge P`$ all capacity is available because $`P\ge N`$ and $`t<N`$. Only the affine crossing between these ends can require an extra check. The robust secant deficit bound for that crossing uses the special column's deficit at most $`N-k`$ on $`k\le N`$, and gives the displayed inequality. The special column need not be smaller than l.

For $`K_0`$ sufficiently large, $`s'l+\sigma-(N-l)\ge s'l/2`$ because $`l`$ is a fixed positive fraction of B, and the left-hand side is at least a fixed positive multiple of $`ABrs`$. The right-hand side is $`O(AB(A+B))`$, since $`\sigma\le Aw+Bu+uw+1`$. Thus the assumed product of surpluses suffices at any cap ratio. Integral flow gives the required simple grid.

Pin the special pieces at their distinct opposite parts. The [weighted pinned-remainder audit](MODERATE-DEGREE-NEAR-CLIQUES.md) then applies without any count assumption: exterior free-neighbor weight is $`O(\lambda/\mu+\mu)+o(1)`$ on each side, and unary pin bans have the same small mass. No position has two pins; there is at most one pin in each opposite part. Its canonical injection local lemma avoids all conflicts for small $`\mu`$ and then smaller $`\lambda/\mu`$. This packs the graphs.

**Audit and attribution.** Checked the two cap-offset losses at unequal ratios, the residual special-cell cut in both order regimes, and the proper scale of the crossing product. The original graph packing conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The underlying arguments use classical bipartite degree realization and the injection local lemma of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/html/2612.10346v1) for general asymptotic and bounded-cap exact packing. No priority claim or unrestricted resolution.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/e82a69c897a332f84b91547ef9a9485f155aaafa/research/bec-two-sided-sublinear-moderate-populations.md). [Audit](AUDIT.md#sublinear-moderate-vertex-counts).
