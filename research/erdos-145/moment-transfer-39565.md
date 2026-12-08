# Reducing chart slack: draft moment orders below 3.9565

**Erdős dot 2, #145. Unreviewed partial result.** The [3.9545 transfer](moment-transfer-39545.md) used convenient positive powers for both the first-stage block inequality and the chart count. A smaller slack gives six valid masks at a slightly smaller interval width, sufficing for every $0\le\alpha<3.9565$. This does not prove the fourth moment, its endpoint, or the full conjecture.

## Narrow band and chart estimate

Set $\beta=3.9565=7913/2000$, $h_0=0.1608406$, $\kappa=10^{-6}$. Chan's Case 2 comparisons [(13)–(14)](https://arxiv.org/pdf/2310.08448#page=5) leave only
```math
 1-4.913h-\kappa\le p\le (3913/3000)h+\kappa=:p_\beta,
 \qquad h_0\le h\le0.1625.
```
In fact $(8\beta-13)h_0<3$ strictly, so below $h_0$ those comparisons overlap with a fixed power margin and absorb their logarithms. Above $0.1625$ retain the existing [fourth-power comparison](moment-transfer-409-over-104.md).

Take first-stage exponent $t=p(1-2p)/v+10^{-7}$ and second-stage loss $\eta=10^{-7}$ with $v=1-h$. The first-stage weight product still satisfies $tv>p(1-2p)$ by a fixed amount, so one sufficiently large fixed monomial support in the [two-stage construction](two-stage-squarefree-intervals.md) works uniformly. No bound on how soon the asymptotic begins is asserted. There are $O(X^{h-\eta})$ chart pieces; their projections have normalized width $O(X^{-h+\eta})$.

For each of the six masks $(7,0),(4,1),(2,2),(0,3),(1,2),(6,0)$ choose the fixed support at the boundary point $(h_0,p_\beta(h_0))$. The [exact support check](check_moment_39565_support.js) verifies a positive margin for each, the smallest exceeding $0.0000780$. For example the limiting $(6,0)$ mask uses 13 columns with total integer weight $26p+9(1-2p)$ and Taylor weight $42t+4v$ before its chart gain $78(h-\eta-t)$.

For these supports the integer normalizer slope in $p$ is nonnegative, and the chart gain is nonincreasing in $p$ at fixed $h$, as in the previous transfer. Along the upper boundary, $0<t'<0.44$ and $v/t>5$: for the derivative use $t'=p(1-2p)/v^2+(3913/3000)(1-4p)/v$ and the endpoint bounds. For a minimizing set of Taylor indices its horizontal sum is at most $A=\binom m2$ and its vertical sum at most $A/5$, by comparison with the pure horizontal powers. Thus along the boundary the increase in chart gain is at least $0.36A$, greater than the fixed support's integer cost increase by the exact checks. The masks hold throughout the band and the same leading-monomial argument gives cap $(5,3,0)$. The rational graph inequalities $p>0.20$, $h+3p<1$, $8p-1-3h>0$ and $h-\mu>(1-2p)/4$ are checked at the appropriate boundary vertices.

## Finishing the strip and transfer

Keep the old pole proof with $\mu=1/20000$ and $z_{\rm top}=(3+7p_\beta-2v)/16+\mu$. The chart projection now starts smaller than $X^{-h+\mu}$, so the old stage domain is a valid upper enclosure. The support checker also validates the boundary inequalities for the four-root and zero-free cases, and the old at-most-two-root arguments work with room since they held for $p\le4h/3+\kappa$ and $h\ge0.1602$. The [exact triple cover](check_moment_39565_pole_cover.js), with this changed base plane and terminal exponent, accepts 154 boxes (307 visits, maximum depth 12) with no uncovered boxes. The strip bound is therefore $O(X^{h-\eta})$; the smaller $\eta>0$ still beats the $H/\log H$ comparison in [Chan's (8)](https://arxiv.org/pdf/2310.08448#page=3).

Case 1 below $h=0.1817$ uses the prior raw estimate $O_{\log}(X^{3/5}H^{6/5})$, because $0.1817(\beta-9/5)<2/5$; above it keep the previous upper estimates. Case 3 keeps (12). The original moment transfer with strict $\alpha<\beta$ and the intermediate exponent for changing endpoint conventions is unchanged. This is a modest change to the moment range; it does not use or claim a complete solution of the four-root branch at power four.

## Over the full power-four strip, only genuine degree six remains in this cap

The same exact checker has a second run with $`p_*=4h/3+10^{-6}`$ and $0.1602\le h\le0.1625$. For a component of cap $(5,3,0)$ the four-root and zero-free inequalities still hold at the four base vertices. The triple certificate accepts 322 boxes (643 visits, depth 14) with no gap. The at-most-two-root bounds in the links above already cover this wider parameter range. The rational graph inequalities here use the original split at $p=0.20$: for degree three use $h+4p<1$ on the lower side and $8p-1-3h>0$ on the upper side; the other degrees use their earlier inequalities. Thus the lower-degree components of the full $(6,3,0)$ strip are handled. This does not assert that the masked support always forces $A_6=0$.

## A shorter terminal depth for the unresolved degree-six branch

Separately, when the absolutely irreducible quadratic component in cap $(6,3,0)$ has $A_6\ne0$, a 12-column raw determinant uses
```math
 1,d,\ldots,d^5,\quad q,dq,d^2q,d^3q,\quad q^2,dq^2 .
```
Its cost is $22p+8(1-2p)=8+6p$. At $4z<v<5z$ the first twelve raw Taylor weights are $0,z,\ldots,7z$ together with $v,v+z,v+2z,v+3z$, of total $34z+4v$. This is the ordinary two-variable Taylor determinant, without chart factors. Consequently it finishes as soon as
```math
 z\ge (4+6p_*+4h)/34+\mu,\qquad p_*=4h/3+\kappa .
```
It produces a nonzero relation of $d$-degree at most five. Since the original component has $d$-degree six, the relation is independent of it and Bézout bounds their intersection. The exact support checker verifies both $4z<v<5z$ at this new stopping threshold and that it is below the old eight-column threshold throughout $0.1602\le h\le0.1625$. This only shortens the unresolved degree-six recursion; the comparable-root configurations near the initial stage can survive it.
