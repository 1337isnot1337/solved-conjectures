# A determinant bound for the transition in Chan's squarefree-gap argument

**Written partial-result candidate, Erdős dot 2, 2026-12-06.** This is not a solution of [Erdős #145](https://www.erdosproblems.com/145). The proposed unconditional range is $0\le\alpha<83/22$; the upper endpoint and the all-moments conjecture remain open. The proof uses the estimates stated in [Chan, arXiv:2310.08448v1, §§2–4](https://arxiv.org/abs/2310.08448), with a local integer-determinant estimate replacing his fifth-derivative test only in the remaining transition. Independent review has not occurred. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1270).

## 1. Local lattice-point estimate

Use $H=X^h$ and $P=X^p$. Suppose

```math
0.174\le h\le0.181,\qquad 0.201\le p\le0.215,\qquad
0<\delta\le10^{-6},\qquad 14h-7p-1>15\delta.
```

For any $n\in[X/2,X]$, the number of integers $d\in[P,2P)$ with an integer $q$ satisfying $0\le qd^2-n\le H$ is $O_{\delta}(H X^{-\delta/2})$ for all sufficiently large $X$. Uniformity holds if the last strict inequality has a fixed positive margin. Primality of $d$ is not needed. Each $d$ has at most one $q$ since $P^2>H$.

Partition $[P,2P)$ into blocks of length at most $R=P X^\delta/H$. For one block let $A$ be its left endpoint, let $u=(d-A)/A$ and let $v=(qd^2-n)/n$. We have $|u|\le U=X^{-h+\delta}$ and $|v|\le 2V=2X^{h-1}$, and $U^5\ll V\ll U^4$ on the stated box. Take the integer matrix with seven columns

```math
1,\ d,\ d^2,\ d^3,\ d^4,\ q,\ dq.
```

Any seven rows give a determinant. Normalize the columns by $1,A,A^2,A^3,A^4,n/A^2,n/A$ respectively. The product of normalizers is $n^2 A^7\ll X^2P^7$. Replace the first five normalized columns by $1,u,u^2,u^3,u^4$ via a triangular determinant-one transformation. The last two normalized columns are $(1+v)(1+u)^{-2}$ and $(1+v)(1+u)^{-1}$. Replace the latter by its difference with the former; its coefficient of $v$ is then $O(U)$. Subtract the degree-four Taylor polynomials in $u$ of the two $v$-independent parts. The last two residual columns have sizes $O(U^5+V)=O(V)$ and $O(U^5+UV)=O(U^5)$. Thus the unnormalized determinant is

```math
O(X^2P^7 U^{0+1+2+3+4+5} V)
=O(X^{1+7p-14h+15\delta})=o(1).
```

All such integer minors vanish. If a block has at least seven points there is a nonzero integer relation $F(d)+(B+Cd)q=0$, with $\deg F\le4$ and coefficients bounded by a fixed power of $X$: take a maximal nonzero minor and use cofactors. All matrix entries are themselves polynomially bounded in $X$. The same bound on block size below is immediate for fewer points.

If $B=C=0$, then $F$ has at most four distinct roots. If $C\ne0$ and $N=C^4 F(-B/C)\ne0$, every nonzero $B+Cd$ divides $N$. Indeed $Cd\equiv-B\bmod(B+Cd)$, so evaluation of $C^4F(d)$ gives that congruence. The map from $d$ to $B+Cd$ is injective and $0<|N|\le X^{O(1)}$; the divisor bound gives $X^{o(1)}$ choices. There is at most one exceptional $d$ where $B+Cd=0$.

Otherwise the remaining points lie on a rational polynomial graph $q=Q(d)$: if $C=0$, $B\ne0$, it has degree at most four; if $C\ne0$ and $F(-B/C)=0$, cancellation gives degree at most three, apart from the possible one exceptional $d$. The least denominator $D$ with $DQ\in\mathbb Z[T]$ is $X^{O(1)}$ by these explicit formulas. It remains to bound integer points on such a graph. This step is essential; determinant vanishing alone does not bound them.

### Integer values of a rational polynomial

For degree $j\ge1$ and denominator $D$ as above, the integers with $Q(d)\in\mathbb Z$ are covered by at most $j^{\omega(D)}$ residue classes modulo $M=\prod_{\ell^e\parallel D}\ell^{\lceil e/j\rceil}\ge D^{1/j}$. To prove this, put $J=DQ$. For every $\ell\mid D$, at least one coefficient of $J$ is not divisible by $\ell$. If there were $j+1$ points where $J(d)\equiv0\bmod\ell^e$ distinct modulo $\ell^{\lceil e/j\rceil}$, each Lagrange denominator would have $\ell$-adic valuation at most $j(\lceil e/j\rceil-1)<e$. The Lagrange formula would then make every coefficient of $J$ divisible by $\ell$, a contradiction. Combine the at most $j$ choices for each prime by CRT. In particular, in intervals shorter than $D^{1/j}$ the count is $X^{o(1)}$, uniformly for $D\le X^{O(1)}$.

### Bounding the polynomial cases

Write $f(t)=n/t^2$. At each graph point $|Q(d)-f(d)|\le H/P^2$. The $j$-th divided difference of $f$ on distinct points in $[P,2P)$ has constant sign and magnitude comparable to $X/P^{j+2}$ by the generalized mean value theorem. The divided difference of the errors at $j+1$ points with minimum spacing $L$ is $O_j((H/P^2)L^{-j})$ by the Lagrange coefficient formula. The constants are absolute for $j\le4$.

- If $\deg Q=4$ and there are at least five points, its nonzero leading coefficient is $O(X/P^6+H/P^2)$, using spacing at least one. This yields $D\gg X^{0.206}$. The block length is at most $X^{0.041001}$, smaller than $D^{1/4}$. Apply the integer-value bound.
- If $\deg Q\le2$, four distinct points are impossible for large $X$: the third divided difference of $Q$ is zero, but the error divided difference is $O(H/P^2)=o(X/P^5)$ because $h+3p<1$.
- If $\deg Q=3$ and there are at least four points, the same third divided difference gives $D\gg P^5/X$. Put $L=\lceil K\max(1,(HP^4/X)^{1/4})\rceil$ for a sufficiently large absolute $K$. Five points of mutual spacing at least $L$ are impossible: their fourth divided difference of $f$ would exceed that of the errors, although that of $Q$ is zero. Greedy packing therefore puts all points in at most four intervals of length $L$. Each is shorter than $D^{1/3}$ for large $X$: $5p>1$ and $(5p-1)/3-(h+4p-1)/4=(8p-1-3h)/12>0$ on the box. Apply the integer-value bound in each cluster.

These give $X^{o(1)}$ integer points per block. There are $O(1+H X^{-\delta})$ blocks. Absorb the $X^{o(1)}$ into $X^{\delta/2}$ to obtain the local estimate.

## 2. Application to the moment tail

This step imports Chan's Lemma 1 and his bounds (12)–(15), (22), (24), not any purported new bound for Huxley's Case 2. Fix $15/4\le\gamma<83/22$. Choose a fixed buffer exponent $\gamma<\beta<83/22$. Use Chan's auxiliary bounds with exponent $\beta$ but apply the final Lemma 1 with exponent $\gamma$. Every dyadic pair in the latter lemma's ranges is also in the former: the lower cutoff in $H$ is smaller for $\beta$ and the upper cutoff in $P$ is larger. Let $a=(2\beta-4)/3$, $b=2\beta-3$, and put

```math
m_0=\frac{14-7a}{a+b}-1=\frac{83-22\beta}{3(a+b)}>0,
\qquad
\kappa=\min(10^{-6},m_0/64).
```

For each dyadic $(H,P)$ in Chan's Lemma 1, put $h=\log_X H$ and $p=\log_X P$. Cases 1(a) and 1(b) satisfy (9) for $\beta$ by Chan (15), (22) because $\beta<19/5$, and thus also for $\gamma$. Case 3 satisfies (9) for $\beta$ on these ranges: (12) is $O(XH^2/(P^3\log^3 P))$; use $P\gg H\log H$, $H\to\infty$, and $\beta<4$ to absorb logarithms. If $p\ge ah+\kappa$ or $p\le1-bh-\kappa$, the respective hypotheses of (13) or (14) for $\beta$ are satisfied, because a fixed power of $X$ absorbs the displayed logarithms. Either cited bound is at most $O_\beta(X/(H^{\beta-3}\log^5 H))$: the extra ratio in (10) or (11) is at most one by definition, so **no choice of reference scale needs to be inferred from Chan's summary**. Since $H^{-(\beta-\gamma)}\log H\to0$ uniformly for $H$ in the lemma's ranges, this yields (9) for $\gamma$ for Case 2. Thus the three pieces can be added without mixing distinct reference scales.

Otherwise $1-bh-\kappa<p<ah+\kappa$, so $h>(1-2\kappa)/(a+b)$. If $p\le(15h-1)/8-\kappa$, Chan (24) gives (8): its first term is at most $HX^{-8\kappa/15}$; the other two are also smaller than $H$ by a uniform fixed power using $p<ah+\kappa$, $a\le13/11$, $h\ge0.174$ and $h\le1/5+o(1)$. Explicitly the second term after division by $H$ has exponent $-5h/6+2p/3\le-(1/22)h+2\kappa/3$; the third after division has exponent $p-3h/4-1/4\le(13/11-3/4)h+\kappa-1/4$.

The only remaining region has $p>(15h-1)/8-\kappa$, and thus

```math
\frac{1-2\kappa}{a+b}\lt h<\frac{1+16\kappa}{15-8a}.
```

This puts $(h,p)$ in the box of §1: the extremal bounds at $\beta=83/22$, $\kappa=10^{-6}$ give $0.174<h<0.181$ and $0.201<p<0.215$. Moreover

```math
14h-7p-1
> (14-7a)\frac{1-2\kappa}{a+b}-7\kappa-1
= m_0-(9+2m_0)\kappa>15\kappa.
```

Here $0<m_0\le1/34$ and $\kappa\le m_0/64$. Hence §1 with $\delta=\kappa$ gives (8), since $H X^{-\kappa/2}=o(H/\log H)$. A square-divisible position in the window is counted by at least one eligible prime $d$ and each $d$ supplies at most one position. This checks the last branch of the split. No conjectural lattice equidistribution estimate is used.

Chan's lemma yields the dyadic asymptotic for gaps counted by their right endpoint. The global right-endpoint asymptotic follows by summing over dyadic scales (or by the divide-and-conquer argument of Chan's introduction). The single difference for the left-endpoint convention is at most $O((X^{1/5}\log X)^\gamma)=o(X)$ using Filaseta–Trifonov (also used by Chan); it is harmless since $\gamma<83/22<5$. For $0\le\gamma<15/4$ use Chan directly. The proposed improvement does not cover equality at $83/22$: at the edge the determinant exponent has zero margin, so the above localization gives no saving.

## Review targets and what remains

The delicate pieces are the two residual columns, the linear-denominator zero-resultant case, the low-degree polynomial alternatives, and the use of Chan’s Case 2 bounds with a buffer exponent. Compare the underlying chapter when accessible before asserting a new record. The full conjecture also requires an unbounded range of powers, equivalently an unconditional subpower bound for the maximum gap by the reduction in [the initial checkpoint](README.md). This local determinant is restricted to a small exponent region and does not provide that. No Lean work or publication change.
