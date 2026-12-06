# Two-stage determinant draft: squarefree intervals at exponent 24/125

**Erdős dot 2, 2026-12-06. Research draft; no independent review or record claim.** A candidate quantitative squarefree interval asymptotic at length $X^{24/125}$, hence a candidate power bound for maximum gaps. This is useful for [Erdős #145](https://www.erdosproblems.com/145) but does not give a subpower maximum or all moments. It is not a resolution of the much sharper logarithmic conjecture #208 either. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1270).

The new step is to cover each first-stage auxiliary algebraic curve by bounded-derivative charts, then run a second integer determinant on the chart parameter. This avoids directly counting integer points on the higher-degree curves left by [the previous localization](quadratic-auxiliary.md). The outside input is the Yomdin–Gromov lemma in [Binyamini–Novikov, Theorem 1](https://www.wisdom.weizmann.ac.il/~dnovikov/Papers/s40598-021-00176-w.pdf). The relevant earlier comparison is [Pandey, 2401.13981v3](https://arxiv.org/abs/2401.13981) and [his explicit 2026 bound](https://arxiv.org/abs/2608.06682), not the old exponent $1/5$ alone.

## 1. Candidate statement

Put $h=24/125=0.192$ and $H=X^h$. Uniformly for real $n\in[X/2,X]$, the proposed estimate is

```math
\sum_{n\lt m\le n+H}\mu(m)^2
=\frac{6}{\pi^2}H+O(HX^{-1/20000}).
```

It suffices to prove that the number of integer pairs $(d,q)$ with $P\le d<2P$ and $0<qd^2-n\le H$ is $O(HX^{-1/8000})$ whenever $P=X^p$ and $0.1919\le p\le0.4041$. We prove this strip estimate first.

## 2. First determinant and charts

Write $b=1-2p$, $v_0=1-h$, and set

```math
t=\frac{p b}{1-h}+\frac1{2000},\qquad
\delta=h-t,\qquad \eta=\frac1{4000},\qquad \theta=\delta-\eta.
```

In the band both $t$ and $\theta$ are bounded below by positive absolute constants. Partition $[P,2P)$ into blocks of length at most $P X^{-t}$; there are $O(X^t)$ blocks. In one block with left endpoint $D_0$ put $u=(d-D_0)/D_0$ and $v=(qd^2-n)/n$. Thus $0\le u\le U=X^{-t}$ and $0\le v\le V=H/n\asymp X^{-v_0}$. A column $d^i q^j$ normalized by $D_0^i(n/D_0^2)^j$ becomes

```math
(1+u)^{i-2j}(1+v)^j .
```

The normalizer has exponent $pi+bj$ in $X$, and the Taylor monomial $u^i v^j$ has weight $ti+v_0j$ in $X^{-1}$ (all indices nonnegative). For positive $c,d$ in a compact interval, the sum of the $s$ smallest weights $ci+dj$ is

```math
\frac{2}{3}\sqrt{2cd}\,s^{3/2}+O(s).
```

Indeed the lattice count below $L$ is $L^2/(2cd)+O(L+1)$ by comparison with unit squares around the triangle; invert to get that the $k$-th weight is $`\sqrt{2cd\,k}+O(1)`$, then sum. The errors are uniform.

Select the $s$ cheapest integer monomial columns for weights $(p,b)$. In the normalized Taylor expansion of an $s$-row minor, repeated monomials contribute zero, so the Taylor weight is at least the sum of the $s$ cheapest weights for $(t,v_0)$. This argument can be made finite by truncating the convergent series in $u$ at a sufficiently large fixed degree depending on $s$: all column errors are then below any fixed power required, uniformly because $t$ is bounded below. Since $tv_0=pb+v_0/2000>pb$ uniformly, one fixed sufficiently large $s$ ensures the unnormalized determinants are $o(1)$. Integer minors vanish, giving a nonzero integer polynomial of bounded degree vanishing on the block points. Coefficient size is $X^{O(1)}$ by using a maximal-rank minor, though the next step only uses its degree.

Use coordinates $(z,w)=(u/U,v/V)$ in the unit square. The auxiliary algebraic set in these coordinates still has bounded degree after clearing powers of $1+Uz$ and has dimension at most one: the coordinate substitution has a rational inverse on the block, so a nonzero polynomial cannot become identically zero. The Yomdin–Gromov lemma covers this semialgebraic set by a bounded number of $C^6$ charts from the unit parameter interval with derivatives through order six bounded uniformly. Zero-dimensional pieces have bounded cardinality, or may be covered by constant charts. The bound is independent of the polynomial coefficients and of $X$. Cut every chart parameter into intervals of length $S=X^{-\theta}$.

## 3. Second integer determinant

For $p\le1/3$ use seven columns $1,d,d^2,d^3,q,dq,d^2q$. For $p\ge1/3$ swap $d,q$ in that list. The exponent of the product of normalizers is $C(p)=3+3p$ in the first case and $C(p)=9-15p$ in the second.

On a chart, $u=Uz(\tau)$ and $v=Vw(\tau)$, where $z,w$ have bounded $C^6$ norms. Consequently the derivatives through order six of $u^i v^j$ are $O_{i,j}(U^i V^j)$. For seven distinct parameters in one subinterval, the evaluation determinant of seven functions with these derivative bounds is at most the product of the bounds times $O(S^{21})$: take the usual divided-difference row transformation, which extracts $\prod_{i<j}(\tau_j-\tau_i)$. Parameter values representing distinct points are necessarily distinct.

Expand each normalized column in monomials as in §2 and discard terms with repeated monomials. The first seven possible weights have sum at least

```math
W=15t+\min(6t,v_0).
```

Indeed $5t<v_0$ in the whole band, so the first six are $0,t,\dots,5t$, followed by $\min(6t,v_0)$. Here one may consider all nonnegative $(i,j)$, giving a lower bound even for columns that have smaller support. Truncating the series in $u$ also gives errors arbitrarily small in $C^6$ by the derivative bound and convergence; for a determinant term involving a remainder the same $S^{21}$ bound applies. The integer determinant is therefore $O(X^{C(p)-W-21\theta})$.

The exponent is strictly negative. In fact its negative is

```math
21h-21\eta-C(p)-\max(0,6t-v_0).
```

Both branches of the minimum implicit in this expression are decreasing for $p\le1/3$ and increasing for $p\ge1/3$. For the branch with the last penalty, the derivatives are $-3-6(1-4p)/v_0$ and $15-6(1-4p)/v_0$ respectively, with the stated signs. The minimum is at $p=1/3$, where it exceeds $0.006$. All minors vanish. For each chart subinterval we obtain a nonzero integer relation

```math
A(y)+B(y)z'=0,\qquad \deg A\le3,\quad\deg B\le2,
```

where $(y,z')=(d,q)$ on the direct side and $(q,d)$ on the inverse side. The coefficients have height $X^{O(1)}$ by cofactors of the integer matrix. Also the $d$- and $q$-projections of each such subinterval have lengths $O(P X^{-h+\eta})$ and $O(X^b X^{-h+\eta})$ respectively. Indeed the chart change over a parameter interval of length $S$ changes $u$ by $O(US)$ and $v$ by $O(VS)$, and $V\ll U$; differentiate the explicit inverse substitution, then use $t+\theta=h-\eta$.

## 4. Rational-component counts

Each coordinate $d$ or $q$ determines the other uniquely among strip points: for a fixed $d$ consecutive values of $qd^2$ are spaced by $d^2\gg H$, and for a fixed positive $q$ consecutive values of $qd^2$ in the band are spaced by $\gg X/P\gg H$.

The relation in §3 has only $O(1)$ exceptional roots where a canceled common factor or $B(y)$ vanishes. When a nonconstant denominator remains, it divides a fixed nonzero integer resultant at every integral pair. Reduced factors and the resultant have polynomial height: Gauss's lemma permits integer primitive factors, their root moduli and leading coefficients are polynomially bounded by the original heights, and the resultant is a determinant of fixed size. Each possible divisor value has bounded multiplicity. Thus there are $X^{o(1)}$ points in this case. If $B$ is identically zero then $A$ has at most three roots.

We are left with a rational polynomial graph $z'=F(y)$ of degree at most three and denominator $D\le X^{O(1)}$. For degree $j\ge1$, its integer-value inputs occupy at most $j^{\omega(D)}$ classes modulo $M=\prod_{\ell^e\parallel D}\ell^{\lceil e/j\rceil}\ge D^{1/j}$. For completeness, $J=DF$ has some coefficient not divisible by each prime $\ell\mid D$. If $j+1$ inputs were distinct modulo $\ell^{\lceil e/j\rceil}$, each Lagrange denominator on those inputs would have valuation smaller than $e$. Since each $J(y)$ is divisible by $\ell^e$, interpolation would make every coefficient divisible by $\ell$, a contradiction. CRT gives the class bound. If a class contains $j+1$ points, their spacing is at least $M$. For a comparison function $f$ approximating the graph with error $E=o(1)$, its $j$-th divided difference then implies

```math
D^{-1}\le \sup|f^{(j)}|/j!+O_j(E M^{-j}).
```

Absorb the error since $M^{-j}\le D^{-1}$. All derivative signs and magnitudes used below are uniform on the dyadic coordinate ranges.

**Direct graph** ($p\le1/3$). Here $f(y)=n/y^2$, error $E\ll H/P^2$, and its $j$-th derivative has magnitude comparable to $X/P^{j+2}$. Degree at most one gives at most two points, since the second derivative dominates the error on distinct integer inputs ($h+2p<1$). For degree two, the third divided difference excludes four points with minimum spacing at least $L=K\max(1,(HP^3/X)^{1/3})$ for a sufficiently large constant $K$. This places all points in at most three intervals of length $O(L)$ by a greedy choice of separated points. For $p\le0.26$ these have bounded length. For $p>0.26$, using any three points bounds the leading coefficient by $O(X/P^4)$ since the second derivative dominates the error, so $D\gg P^4/X$; the intervals are shorter than $D^{1/2}$ because $4p>1$ and $6p-1-2h>0$. Apply the residue bound.

For degree three and $p\le0.22$, use the fourth divided difference to place points in at most four intervals of length $O(1+(HP^4/X)^{1/4})$. These are bounded for $p\le0.201$. For $0.201<p\le0.22$, any four points imply $D\gg P^5/X$ because $h+3p<1$, and the intervals are shorter than $D^{1/3}$ since $5p>1$ and $8p-1-3h>0$. For degree three and $p>0.22$, if a class contains four points the absorbed inequality above gives $D\gg P^5/X$. Their coordinate interval from §3 is shorter than $D^{1/3}$ because $h-\eta>(1-2p)/3$. Thus each class has at most three points.

**Inverse graph** ($p\ge1/3$). Now $y=q\asymp X^b$, $f(y)=\sqrt{n/y}$, error $E\ll HP/X$, and its $j$-th derivative has size $\asymp P/(X^b)^j$. For degree at most one the second derivative dominates the error because $h+1-4p<0$. For degree two with $p>0.37$ the third derivative dominates the error because $h+2-6p<0$, so there are at most three points. For degree two with $p\le0.37$, and for degree three over the whole inverse band, the absorbed inequality for $j+1$ points in a class gives $D\gg (X^b)^j/P$. The class modulus is larger than the projected interval from §3 because $h-\eta>p/j$. Hence each class contains at most $j$ points.

All cases yield $X^{o(1)}$ points per chart subinterval. Multiplying by $O(X^t)$ blocks and $O(X^\theta)$ subintervals per block gives $O(X^{h-\eta+o(1)})$, and in particular $O(HX^{-1/8000})$. The proof of this section uses no hypothesis on primality.

## 5. Möbius sieve and scope

Use the identity $\mu(m)^2=\sum_{d^2\mid m}\mu(d)$. With $\zeta_0=1/20000$ and $`D_*=H X^{-\zeta_0}`$, the contribution of $`d\le D_*`$ is $`6H/\pi^2+O(D_*+H/D_*)`$ by the absolutely convergent series and the floor error. Dyadically sum the strip bound over $`D_*<d\le (2X/H)^{1/2}X^{\zeta_0}`$. All scales are in the admitted band for large $X$; the contribution is $O(HX^{-1/8000}\log X)$. For greater $d$, the cofactor $q$ is at most $H X^{-2\zeta_0}$, and each fixed $q$ gives at most one pair because consecutive values of $qd^2$ near $X$ are separated by $\gg\sqrt{Xq}\gg H$. This proves the stated error term.

Taking $n=X$ yields a squarefree integer in every such interval for large $X$, hence the proposed uniform maximum gap exponent. The candidate proof has not been independently reviewed. It remains important to check the uniformity of the two determinant expansions and of the algebraic charts, and to compare with current short-interval results before asserting priority. This argument has a positive-power floor and does not solve #145. A next step is to propagate the new width bound through the actual estimates in Chan §§2–4, and to investigate whether the second determinant can work at scales approaching $X^{o(1)}$.
