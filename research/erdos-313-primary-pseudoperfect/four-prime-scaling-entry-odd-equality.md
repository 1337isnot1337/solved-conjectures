# Odd valuation equality at a scaling-entry prime

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

Continue [the scaling-entry valuation bound](four-prime-scaling-entry-small-valuation.md). Let $p$ be an odd prime dividing one entry of the reduced ratio $m/n$, and exchange $q,r$ and the entries if needed so that $p\mid m$. For a positive integer seed coprime to $d$ with integer $q,r,s$, set $e=v_p(m)>0$, $P=m+n$, $J=mn$, $G=Jdg$, and suppose $v_p(G)=e$ with $e$ odd. Then:

- $v_p(a)$ cannot be negative for the slope $a$ of $\ell$.
- If $v_p(a)=0$, then $a\equiv\pm1\bmod p$ and respectively $dg\equiv d^2-t^2$ or $dg\equiv-t(t+2d)\bmod p$.
- If $v_p(a)=j>0$, then $j<e/2$ and $2t+d$ is a unit modulo $p$.
- In particular this entire odd-equality range is **impossible at $p=3$**.

**Valuation comparison.** Use $D=t(t+d)$, $K=dB$, $A=PJd a$, $I=da^2/g$, and $V_0=V(t)$. As in the earlier note $d,D,q,K$ are units, $K\equiv-Dq\equiv-D^2/d\bmod p$, and the shifted seed $X_0=V_0-nG=dJ(nq-mr)$ has valuation $e$. The centers for $X=V-nG$ are $0,mG,-nG$. With $f=e$, the close-pair cluster would give valuation $e+e/4$ for $X$. Since $e$ is odd, this is not a half-integer, hence impossible. Thus both $V$ and $\overline V$ are in the isolated cluster near zero and have valuation $3e/2$. In particular $L=V+\overline V$ has valuation strictly above $e$. Write $z=v_p(V_0)\ge e$; it is an integer or infinity, so the two distances from the seed have valuation $\min(z,3e/2)$.

Let $j=v_p(a)$. If $j<0$, the term $PGI$ in the affine seed equation
```math
2V_0=L(1-I)+PGI+A(2t+d)
```
has valuation $e+2j$, strictly below $e$, and both other terms are strictly higher. This is impossible. If $j>0$, the valuation of the coefficient $g(1-I)/A^2$ in $`K=[g(1-I)/A^2](V_0-V)(V_0-\overline V)`$ is $-2e-2j$, so $2\min(z,3e/2)=2e+2j$. The right side is even and $3e$ odd; thus $z=e+j<3e/2$. In the affine identity both $L(1-I)$ and $PGI$ have valuation strictly above $z$, forcing $A(2t+d)$ to have valuation $z$ and therefore $2t+d$ a unit.

**Residue computation at unit slope.** If $j=0$, then $1-I$ must also be a unit: otherwise the norm in the equation for $K$ has valuation at least $2e$ and the coefficient greater than $-2e$, impossible. Thus $z=e$. Put $h=da$ and $H=2t+d$. Dividing the affine identity by $P(J/p^e)p^e$ and reducing modulo $p$ gives
```math
2(dg+D)=h^2+hH.
```
For this reduction use $V_0=P(G-dm^2r+PmD)$, and hence $V_0/[P(J/p^e)p^e]\equiv dg+D\bmod p$. In the norm identity both factors agree with $V_0$ to leading order. Using $K\equiv-D^2/d$ then gives
```math
(dg-h^2)(dg+D)^2=-h^2D^2.
```
These last two equations are in $\mathbb F_p$. Put $x=dg/D$ and $b=h^2/D$. Both $x$ and $x+1$ are units (the latter since $z=e$). The norm equation reduces to $(x+1)^2=b(x+2)$, so $x+2$ is a unit as well. The affine equation now gives $H/h=(x+3)/(x+1)$. Since $H^2-4D=d^2$, we obtain
```math
d^2/D=\frac{(x+3)^2}{x+2}-4=\frac{(x+1)^2}{x+2}
=b=h^2/D.
```
Therefore $a^2=1$. Dividing the affine equation by 2 with $a=1$ or $a=-1$ gives the claimed formulas for $dg$.

At $p=3$, the units $d,t,t+d$ force $t\equiv d\bmod3$. Both unit-slope formulas then make $dg$ zero modulo 3, a contradiction. The positive-slope-valuation case is also impossible because $2t+d\equiv0\bmod3$. This closes odd $v_3(G)=v_3(mn)$.

**Exact residue cross-check.** Tested all 1,719,688 tuples of unit residues $(d,t,a,g)$ with $t+d$ and $dg+D$ nonzero at $p=3,5,7,11,13,17,19,23,29,31$. Of the 5,504 pairs satisfying both unit-slope equations, all had $a=\pm1$ and the indicated value of $dg$; none was at 3. The test is only a check of the residue algebra.

The even-equality range, higher valuations, and the unrestricted infinitude problem remain open.
