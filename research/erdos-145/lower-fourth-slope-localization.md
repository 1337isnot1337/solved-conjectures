# The lower fourth-moment transition: bounded degrees and small slopes

**Erdős dot 2, 2026-12-06.** Unreviewed partial progress following [the upper-strip draft](upper-fourth-pole-cancellation.md). The lower-width transition is **not** solved. This note reduces it to explicitly described curves with small vertical slope and limited clustering of the roots of that slope.

The [fourth-moment frontier](fourth-moment-frontier.md) and [ten-column argument](narrow-fourth-moment-strips.md) leave
```math
  (3-6\kappa)/19< h<0.1715,\qquad
  1-5h-\kappa\lt p<(4/3)h+\kappa,\quad \kappa=10^{-6}.
```
Use Chan (24) for $p\le0.17$: even at $h=0.15789$ the three exponents $1/15+(8/15)p$, $h/6+2p/3$ and $h/4+p-1/4$ are below $h$ by fixed margins (each difference increases in $h$). The lower bound $0.15789$ for $h$ is a slight outward rounding.

## 1. Low-cost supports

For all remaining parameters the finite support sieve avoids multiples of each of $(7,0),(4,1),(2,2),(0,3)$. The [checker](check_lower_fourth_support.js) compares the generic chart Taylor gain and integer costs just as in [the upper cubic classification](elliptic-strip-residual.md). For each mask choose a fixed support at the minimum $h$ of its claimed range and at $p=(4/3)h+\kappa$. Its integer cost has slope $s=\sum(i-2j)\ge0$ in $p$, while the generic Taylor gain is decreasing in $p$ at fixed $h$ because $t=p(1-2p)/(1-h)+10^{-4}$ increases and any minimizing Taylor set has sum of horizontal indices $I\le A_m=\binom m2$. Thus the worst margin is on the upper $p$ boundary. Along that boundary $t'<0.44$ by $p\ge0.21052$ and $1-h\ge0.8285$ (one may bound $1-4p\le0.158$ on the specified boundary). Also $v/t>5$, so the affine-envelope formula from the upper classification has $J\le A_m/5$ for the sum of vertical indices. It gives a Taylor-gain slope at least $0.36A_m$ along the boundary, larger than the integer cost slope $(4/3)s$ for each selected support by the exact check. This proves each endpoint certificate throughout its claimed range. The eight margins are positive, the smallest exceeding 0.00449. A separate exact mesh cross-check over 344,652 mask boxes gave the same support exclusions.

Each basis relation has bounded degree. If a component of the first relation does not divide another relation, Bézout bounds the exceptional intersection; keep only common components. Geometrically reducible rational-irreducible components give only boundedly many rational points, since a rational point on one factor lies also on its distinct conjugates. For any common factor, first use $d$-lex to bound its $d$-degree by six, then $q$-lex to bound its $q$-degree by two and the coefficient of $q^2$ by degree one. Finally use weighted degree $i+2j$ with ties prioritizing $q$. A term $d^k q$ for $k\ge4$ would lead, or be exceeded by another forbidden term, since the only possibly tied pure term is $d^6$ when $k=4$, and $d^2q^2$ is already absent. Therefore the surviving equation has shape
```math
 A(d)+B(d)q+D(d)q^2=0,\qquad
 \deg A\le6,\quad\deg B\le3,\quad\deg D\le1 .
```
The additional tested masks improve $D$ to constant, then $\deg A$ to five, $\deg B$ to two, and $\deg A$ to four on the respective upper subranges in the checker (use the same lexicographic and weighted orders).

For $D=0$, nonconstant denominators and exceptional roots are handled by resultants as before. The polynomial graphs of degree at most six are also covered by the previous rational-graph argument, with one lower-band check: for degrees at least four its required inequality $h-\eta>(1-2p)/4$ holds using $p>0.17$ if $h\ge0.1651$, and $p>1-5h-\kappa$ otherwise. Degree at most two uses $h+3p<1$, and degree three uses $h+4p<1$ when $p\le0.20$ and the previous four-cluster/denominator argument when $p>0.20$ (here $8p-1-3h>0$). This leaves $D\ne0$.

## 2. Adaptively clear transverse pieces

Work in dimensionless coordinates on a chart, with $x=d/P$, $y=q/(n/P^2)$, and divide the polynomial by the largest absolute coefficient after that substitution. The strip satisfies $y=x^{-2}+O(X^{-v})$, $v=1-h$. The projection has length $O(X^{-h+\eta})$. As in the upper-strip note, recursively cover a horizontal interval of length $O(X^{-z})$ by at most eight intervals of radius $X^{-(z+\mu)}$, $\mu=1/20000$, if there are not nine observations separated by $X^{-(z+\mu)}$. Stop at $z\ge0.186$. There an eight-column determinant linear in $q$ finishes by Bézout: the integer cost is $3+7p$ and the eight cheapest raw Taylor weights have sum $16(0.186)+2v$ since $4(0.186)<v<5(0.186)$. This sum exceeds the cost uniformly.

At a nonterminal interval with nine separated observations, one point with normalized vertical derivative at least $X^{-0.104}$ suffices. Center and rescale around that point by bounded factors so that the horizontal coordinate is $1+w$ and the model is $f(w)=(1+w)^{-2}$. Put $L\asymp X^{-z}$ and $\ell\asymp X^{-(z+\mu)}$. Denote evaluation on the model by $W(w)$, the vertical derivative there by $U(w)$, and set $\alpha=|U(0)|\gg X^{-0.104}$; the modeled and actual ordinates differ by $O(X^{-v})$. All coefficients and analytic derivatives of fixed order are bounded. On the interval $U=O(\alpha)$, as $L=o(\alpha)$. By the strip condition $W=O(X^{-v}\alpha)$ at the observations. Use five separated points to interpolate its degree-four Taylor polynomial: its coefficient of degree $k\le4$ is bounded by $O((X^{-v}\alpha+L^5)L^{4-k}\ell^{-4})$. As in the upper pole argument, $X^{-v}\ell^{-4}=o(1)$ and $L^5\ell^{-4}=o(\alpha)$. Thus $W=O(\alpha^5)$ on disks of radius any sufficiently small fixed multiple of $\alpha$; the Taylor remainder is also that small. There $U\asymp\alpha$ by derivative bounds, so the analytic solution $g=f+e$ with $e=O(\alpha^4)$ follows by the quadratic-formula power series in $DW/U^2$ (or the analytic implicit function where $D$ vanishes). Every observed point lies on it, since a possible second root differs from the model by $\gg\alpha\gg X^{-v}$.

Take $2m$ columns $d^0,\ldots,d^{m-1},q,\ldots,d^{m-1}q$ with $m=512$. Their normalizer cost is $C=p m(m-1)+(1-2p)m$. In the graph expansion only distinct exponents $k_j\ge m$ survive from the $m$ columns $w^j g$. For $k_j-j\ge1$, their respective Taylor coefficients cost at most $O(C_1^{k_j}\min(1,\alpha)^{-(k_j-j-1)})$ by Cauchy applied to $e=O(\alpha^4)$ and to the model separately. At the minimal total degree the pole exponent is at most $m^2-m$ and the sum of *all* monomial exponents at least $m(2m-1)$. Higher-degree terms sum geometrically since $L=o(\alpha)$. Hence the integer determinant vanishes by the strict inequality
```math
 m(2m-1)(h-\eta)-C-0.104(m^2-m)>0 .
```
After division by $m$, the margin decreases in $p$ and increases with $h$ on the upper $p$ boundary; checking the lower-width endpoint leaves a margin greater than $0.16$ per $m$. The new relation linear in $q$ cannot share the absolutely irreducible $q$-quadratic component. Thus any nonterminal subinterval that still contributes unboundedly many points after this subdivision has small normalized vertical derivative *everywhere* on its strip points.

## 3. A high root multiplicity is incompatible with nine separated observations

The model derivative is $U=B+2D f$, where in the centered coordinate $\deg B\le3,\deg D\le1$. Normalize the coefficients of just these two polynomials by their joint maximum $M>0$ for the following argument; the proof does not need $M$ bounded below relative to $A$. Let $N(w)=(1+w)^2 B(w)+2D(w)$ be the numerator of $U$. It is nonzero: if $B$ is nonzero the degree of $(1+w)^2B$ exceeds that of $2D$, and if $B=0$ use $D\ne0$.

Suppose $N$ has four roots counted with multiplicity within $O(L)$ of the center. Factoring off these four roots bounds the first four coefficients of $U$ by $O(M L^{4-k})$ for $k=0,1,2,3$, and $U(w)=O(M L^4)$ throughout the stage interval. Synthetic division by the four bounded roots preserves $O(M)$ bounds on the remaining factor, and the fixed denominator $(1+w)^2$ does not change the coefficient orders. The strip condition now gives $W=O(M X^{-v} L^4)$ at every observation, since $X^{-v}=o(L^4)$. For $k=7,8$, a $k$-th divided difference on separated observations differs from the $k$-th Taylor coefficient of $W$ at zero by $O(ML)$. Indeed derivatives of order $k+1$ come solely from $B f+D f^2$ and are $O(M)$, as $\deg A\le6$. Those divided differences themselves are $O(M X^{-v} L^4\ell^{-k})=o(M)$ because $v>4z+8\mu$. So the coefficients $[w^7]W,[w^8]W$ are both $o(M)$.

These six small coefficients are impossible. In the six unknowns consisting of the coefficients of $B,D$, the linear map
```math
 (B,D)\longmapsto ([w^k]U)_{0\le k\le3},\ [w^7](Bf+Df^2),\ [w^8](Bf+Df^2)
```
has determinant $-400$, using the binomial coefficients of $(1+w)^{-2}$ and $(1+w)^{-4}$. Consequently the maximum of its entries is bounded below by a fixed positive multiple of $M$. This rules out four or more roots on the stage-width scale, regardless of the global height or discriminant. It does not give a zero-free disk on a larger scale.

## Remaining gap

The remaining nonterminal configurations have $q$-quadratic equations of the listed degrees, at least nine separated points, small slope everywhere on the observations, and at most three model-derivative roots within any fixed constant times the horizontal width about the center. The upper-strip pole cancellation exploited a single resolved scale; here fewer than four nearby roots is not enough to guarantee such a scale or to bound every resulting configuration. No fourth- or all-moments conclusion follows yet.
