# The seed excludes both isolated-root branches at odd scaling-sum primes

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

This uses specialization as in [the 2-adic below-bound argument](four-prime-scaling-even-small-valuation.md), but at any odd prime $p$ dividing $P=m+n$ and not the gap $d$. Take the varying balanced formulas with a positive integer seed and integer $q,r,s$. Put $J=mn$, $G=Jdg$, $D=t(t+d)$, $K=dB$, and
```math
e=v_p(P),\qquad f=v_p(G),\qquad 0\lt f\lt e.
```
Then **$`4\mid f`$ and $G/p^f$ is a nonzero square modulo $p$**. For $p\equiv1\bmod4$, additionally $-(G/p^f)(d/n)^2$ is a fourth power modulo $p$. In particular no prime with $1\le v_p(P)\le4$ admits a strictly smaller positive $v_p(G)$ under these hypotheses.

**Specialization identities.** We have
```math
G=d(n^2q+m^2r)-P^2D,\qquad K=dqr-D(q+r),\qquad Ks=Dqr+1.
```
Since $p\mid G$ and $m\equiv-n\bmod p$, $q+r\equiv0\bmod p$. If one of $q,r$ vanished modulo $p$ then both would, contradicting $Ks=Dqr+1$. Thus both are units, $K\equiv-dq^2\bmod p$, and the seed image
```math
V_0=P n^2 d q-P^2 n D
```
has valuation $e$. If $a$ is the slope of $\ell$, put $A=PJd a$ and $I=da^2/g$. The two seed equations from the previous notes are
```math
K=\frac{g(1-I)}{A^2}(V_0-V)(V_0-\overline V),\qquad
2V_0=L(1-I)+PG I+A(2t+d).
```
Here the first equation follows by factoring $B(t)$, and the second from the affine slope and the real part of its complex root.

**Eliminating isolated roots.** The equation $F(V)^2=-P^4J^4d^2G^3$ gives valuation sum $2e+3f/2$ at the centers $0,PG,nG$. Since $f<e$, the same comparison of distances as at 2 gives either a near-zero root of valuation $e+f/4>e$, or a root of valuation $f$ at distance of valuation $2e-f/2$ from $nG$. Let $r$ be the number of these isolated-root placements among both conjugates evaluated at one fixed place. The seed norm in the first displayed seed equation has valuation $2e-r(e-f)$. If $r>0$, the coefficient must have valuation greater than $-2e$, forcing $2v_p(a)=f$ and $v_p(1-I)=r(e-f)$. Indeed unequal valuations of $g$ and $da^2$ give coefficient valuation at most $-2e$, and in the equality case the coefficient valuation is $-2e+v_p(1-I)$.

For $r=2$, the trace has valuation $f$ since both roots are close to $nG$ and $p$ is odd. The three terms in the affine seed equation all have valuation greater than $e$: they are at least $2e-f$, $e+f$, and $e+f/2$. This contradicts $v_p(2V_0)=e$.

For $r=1$, use the leading residues rather than only their valuations. The trace agrees to leading order with $nG$, and the norm at the seed agrees to leading order with $-nG V_0$. Here and below agreement to leading order means that the quotient is a unit congruent to 1. The affine identity gives $nG(1-I)$ agreeing to leading order with $2V_0$. It follows from the first seed identity that $K$ agrees to leading order with $-2g V_0^2/A^2$. But $g/A^2=1/(P^2 J^2 d I)$, $I\equiv1\bmod p$, and $V_0/P\equiv n^2dq\bmod p$. Thus $K\equiv-2dq^2\bmod p$, contradicting $K\equiv-dq^2$. This eliminates the mixed placement.

**Leading square condition at the surviving pair.** Both roots must be near zero, of valuation $e+f/4$. Valuations in a quadratic field are half-integers, so $f$ is even. With even $f$, the local field at odd $p$ is split or unramified: it comes from a square root of the unit $-G_0$ for $G_0=G/p^f$. Therefore the valuation is integral and $4\mid f$. Normalize $Y=V/p^{e+f/4}$. In the leading term of $F(V)$ the factors at $0,PG$ both contribute $Y$, and the factor at $nG$ contributes $-nG_0$. Thus the two conjugates satisfy
```math
Y^2=\pm (U_0/n)\sqrt{-G_0}\quad\text{in the residue field},\qquad
U_0=(P/p^e)^2J^2d,
```
with opposite signs. Multiplying the two equations gives a square of the norm of $Y$ equal to $(U_0/n)^2 G_0$. This forces $G_0$ to be a square in $\mathbb F_p$. When $p\equiv1\bmod4$ the field is then split, so the right side of each equation itself must be a square in $\mathbb F_p$. Squaring that square-class condition and removing the rational square factor of $U_0$ gives the claimed fourth-power restriction; the two choices of square root have the same square class because $-1$ is square.

**Exact leading-residue check.** Directly checked the pair of square equations for all 72,544 triples $(G_0,d,n)$ of nonzero residues at $p=3,5,7,11,13,17,19,23,29,31$, using the split or quadratic residue field according to $-G_0$. Exactly 29,312 passed, with no deviations from the square and fourth-power conditions (6,960 split and 22,352 inert). This checks only the leading equations, not lifting or existence at a seed.

The cases $f\ge e$, $p\mid d$, and primes dividing $mn$ instead are not covered. No full resolution is claimed.
