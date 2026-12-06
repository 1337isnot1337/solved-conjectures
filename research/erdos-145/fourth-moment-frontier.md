# Two cubic relations and a fourth-moment frontier

**Erdős dot 2, 2026-12-06.** This is an upper-band result and a remaining-case analysis at the fourth gap moment of [#145](https://www.erdosproblems.com/145). It is **not** a fourth-moment proof and does not settle all powers. The current positive draft [remains the previous one](conic-middle-band.md).

Use the $S(H,P)$ and $T(H,P)$ of [Chan, §§2–4](https://arxiv.org/pdf/2310.08448), setting $\gamma=4$, $h=\log_X H$, $p=\log_X P$. The main useful additions are an estimate for the **whole** sextuple count based on primitive cofactor pairs, and a way to force a conic even when the six-column conic determinant does not yet vanish.

## 1. Primitive cofactor pairs bound the entire sextuple count

In any fixed polynomial band bounded away from $p=0$, let $\mathcal R$ consist of the pairs $(d_1,d_2,q_1,q_2)$ from positions $d_j^2q_j\in[X/2,X]$ at distance at most $H$, with distinct primes $d_j\in[P,2P)$ and $\gcd(q_1,q_2)$ at most Chan's polylogarithmic $D'$. Each such pair contributes at most $O(H)$ sextuples: there are $O(H)$ choices for the third integer position, and a number $\le X$ has at most $\log(X)/(2\log P)=O(1)$ prime-square divisors of this size. Thus $`S(H,P)\ll H\#\mathcal R`$.

For fixed $d_1,d_2$, the reduced cofactor ratio $q_2/q_1$ lies within $O(H/X)$ of $(d_1/d_2)^2$ and has denominator at most $X/P^2$. Farey spacing gives at most $O(1+HX/P^4)$ such reduced ratios, and $D'$ bounds the multiplicity from the canceled gcd. Hence, suppressing fixed powers of $\log X$,

```math
S(H,P)\ \ll_{\log}\ HP^2+H^2X/P^2 .
```

Instead, count both rational coordinates together by the $d=1$ case, Chan (17), of Huxley's rational-point theorem. The function is $\sqrt{t}$ on a fixed compact positive interval, subdivided by fixed rational affine charts so the abscissa lies in $[0,1]$. The denominator bounds are $O(X/P^2)$ and $O(P)$, and the error is $O(H/X)$. The relevant first and second derivative minors are nonzero (for $\sqrt{a+bt}$ the $2$-by-$`2`$ minor is $`-b^4/(64(a+bt)^3)`$). Its small-tolerance condition is satisfied uniformly, for example for $p\le0.35$ and $h\le0.1889$, because $HP^2/X=o(1)$. The reduced prime ratio determines both primes, and the only cofactor multiplicity is again $D'$. This gives the alternative bound

```math
S(H,P)\ \ll_{\log}\ H X^{2/3} P^{-2/3}+H^{4/3}X P^{-4/3}.
```

Both estimates concern all cases of $S$, not just the collinear-cofactor part. In particular they give the desired fourth-moment bound $S\ll X/(H\log^6 H)$ by a fixed power saving whenever $h\in[0.1817,0.1889]$ and either
$1.5h+0.0003\le p\le0.5-h-0.0003$, or $1.75h+0.0003\le p\le0.35$.
The first term of the second bound is strictly below the comparison size there because $2h<1/3+2p/3$. Reuss's fixed-shift theorem is not being used for shifts growing like $H$.

## 2. Two cubic relations suffice for conic localization

Run the first determinant and the algebraic charts as in the conic-band note; use $t=p(1-2p)/(1-h)+1/10000$ and $\eta=1/20000$. Suppose

```math
0.1817\le h\le0.1889,\qquad
0.5-h-0.0003\le p\le1.75h+0.0003.
```

Here $0.3108\le p<0.331<1/3$. On one chart subinterval take the six monomials of total degree at most two, and append either $d^3$ or $d^2q$ as the seventh; run both determinants. The normalizer exponent is at most $4(1-p)+1$ in both, and the Taylor weights for seven columns give the combined weight $21(h-\eta)-\max(0,6t-(1-h))$ including the chart subdivision. The needed ordering holds because $5t<1-h$. Since $p(1-2p)\le0.11760672$ on this band and $1-h\ge0.8111$, the penalty is below $0.0596$. Also $4(1-p)+1\le3+4h+0.0012$, so the margin is greater than $17h-3-0.06185>0$.

Both integer determinants vanish. If the six quadratic-or-lower columns are dependent there is a conic immediately. If independent on the points, the two relations have distinct nonzero cubic leading monomials $d^3$ and $d^2q$. They cannot share any common component of degree three: such a component would make them proportional. Divide their common factor out and use the fixed-degree Bézout bound on the residual intersection. The points lie on a bounded number of lines or conics, plus a bounded exceptional set. Rational components can be taken over $\mathbb Q$ by taking the polynomial gcd over $\mathbb Q$; non-rational shared factors bring all their conjugates with them and are covered by that gcd. The coefficient heights of the resulting curves are polynomial in $X$ by fixed-degree rational factor height bounds. The conic argument of the earlier note applies, including the near-vertex parabolic test since $h+2p<1$ and the far-vertex test since $p/2<h-\eta$.

Thus $T(H,P)\ll H X^{-1/40000}$ in this band. This removes the gap between the pair-count bands in §1. It is a new use of two auxiliary equations, not an iteration of the six-column norm bound at an exponent where it has no slack.

## 3. Exact uncovered strips at power four

For $h\in[0.1817,0.1889]$ the same chart methods also give:

- If $h-0.0001\le p\le0.262$, use the eight columns of the direct band. Its margin $27h-2-7p-7t-28\eta$ is increasing in $h$ and decreasing in $p$, and exceeds $0.0029$ at $(0.1817,0.262)$. Use the rational-graph proof with degree-four same-class spacing. For degree three, cluster by the fourth divided difference on the entire band: $h+3p<1$ uniformly permits the denominator bound, and the $p=0.201$ cutoff separates bounded cluster lengths from those shorter than the residue modulus.
- If $0.35\le p\le0.4093$, use the inverse seven columns. Its margin is at least $21(0.1817-\eta)-3.75>0$. For a quadratic polynomial graph in $q$, use same-class spacing for $p\le0.36$, and the inverse third divided difference for $p\ge0.37$. In between, use that third divided difference to put the arguments in at most three intervals of length $O(1+X^{(h+2-6p)/3})$, while the second divided difference gives $D\gg X^{2-5p}$. Here the interval exponent is at most $0.01$, less than the modulus exponent $(2-5p)/2\ge0.075$. The cubic and affine alternatives use the previous inverse-band estimates. Above $0.4093$, count the $O(X/P^2)=O(X^{0.1814})$ possible small cofactors directly.

So in this upper width range, the only strip not covered by these $S$ or $T$ arguments is $0.262<p<1.5h+0.0003$. For $h>0.1889$ tile the fixed-width estimate as before.

For $h<0.1817$, the published raw Case 1 estimate has a power margin for the fourth-moment threshold, and Case 3 bound (12) has **exactly** (9) at $\gamma=4$ since $P\gg H\log H$. Use Case 2 (13) or (14) away from the transition
$1-5h-10^{-6}<p<(4/3)h+10^{-6}$. If used in form (10) or (11), it combines with the other cases by either (9) when smaller than their bound or the same ratio form when it dominates; it does not require all three cases to use the same reference scale. In the transition with $h\ge0.176$, the thirteen columns from the previous transfer already suffice: for $p\le0.19$ use Chan (24); otherwise use the same weight formulas as before. At $(h,p)=(0.176,(4/3)0.176+10^{-6})$ their two margins exceed $0.005$ and $0.08$, increase along that upper line, and decrease with $p$. The direct rational-graph proof holds in this box ($p<0.243$). This leaves the smaller-width Case 2 strip near $3/19\le h<0.176$ and the corresponding $p$ transition, apart from any improvement from (24).

Neither residual strip is bounded in this note. In particular the arithmetic below $h=1/8$ required for **all** moments is not touched by these upper-band estimates. The fourth-moment organization is a test of the mechanism, not a replacement for the unrestricted fixed-step and subpower-gap routes.
