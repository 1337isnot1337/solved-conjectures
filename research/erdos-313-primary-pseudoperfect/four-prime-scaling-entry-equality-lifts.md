# Split squareclass and lifted seed identities at equality

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

Continue [the even equality branches](four-prime-scaling-entry-even-equality.md) for an odd prime $p$ dividing the scaling entry $m$ of a reduced $m/n$, at a coprime integer seed and gap with integer $q,r,s$. Put $P=m+n$, $J=mn$, $G=Jdg$, $D=t(t+d)$ and assume $e=v_p(J)=v_p(G)>0$. Write $J_0=J/p^e$, $G_0=G/p^e$. Both are units. The two root clusters have $v(V-nG)=5e/4$ for the close pair, and $v(V)=3e/2$ for the isolated root.

**The positive-slope branch splits.** Assume the slope $a$ has $v_p(a)=e/2>0$, both roots are isolated, and the seed value has $v_p(V_0)>3e/2$. These are the necessary conditions from the previous note for positive slope valuation at $p=3$. Write $a_0=a/p^{e/2}$. Then
```math
J_0\equiv -n^2 D^2a_0^2\bmod p.
```
Indeed let $U_0=P^2J_0^2 d$. In $F(V)=V(V-PG)(V-nG)$ the leading term is $PnG^2 V$. The root equation $F(V)^2=-P^4J^4d^2G^3$ and the opposite leading units of the conjugate roots yield
```math
\frac{\mathop{\mathrm{Norm}}(V)}{p^{3e}}\equiv
\frac{U_0^2}{P^2 n^2G_0}\bmod p.
```
In the seed norm $(V_0-V)(V_0-\overline V)$ the leading term is $`\mathop{\mathrm{Norm}}(V)`$ since $V_0$ is deeper. Using $A=PJd a$ and $I=da^2/g$, the identity $`K=[g(1-I)/A^2](V_0-V)(V_0-\overline V)`$ gives
```math
K\equiv \frac{g}{P^2J_0^2d^2a_0^2}
           \frac{U_0^2}{P^2n^2G_0}
 =\frac{J_0}{n^2 d a_0^2}\bmod p.
```
The actual seed gives $K=dqr-D(q+r)\equiv-D^2/d$, proving the restriction on $J_0$. At $p=3$, this means $J_0\equiv-1\bmod3$. Also $dg\equiv-D\equiv d^2\bmod3$ because $V_0/(PJ)\equiv dg+D$ and $t\equiv d$. Hence $G_0=J_0dg\equiv-1\bmod3$, and the quadratic field splits at 3. In fact at any odd $p$ under these positive-slope hypotheses and $p\mid2t+d$, we have $dg\equiv-D\equiv d^2/4$, so the same restriction on $J_0$ implies that the unit $-G_0$ is a square modulo $p$.

**Lifted identities in the mixed branch.** Suppose instead that $a$ is a unit and the two roots are mixed. The field splits because the conjugate valuations differ, and $4\mid e$ by the close-pair distance. Put $h=e/4$ and work modulo $p^h$. The normalized seed value is $V_0/(PJ)\equiv dg+D$. The isolated conjugate normalized by $PJ$ vanishes modulo $p^h$, while the near conjugate normalized by $PJ$ equals $dg$ modulo $p^h$ (subtract $nG$ and use $P\equiv n\bmod p^e$). Thus the affine and norm identities give, with $H=2t+d$ and $w=da$,
```math
2D+dg\equiv wH,\qquad
(dg-w^2)(dg+D)\equiv-w^2D \pmod{p^h}.
```
Indeed $K\equiv-D^2/d\bmod p^h$ follows from $dq\equiv D\bmod p^e$ by the seed formula for $G$. Also $w$ and $D$ are units. Set $x=dg/D$ and $b=w^2/D$. The norm gives $b\equiv x+1$, a unit, and the affine equation gives $H/w\equiv(x+2)/(x+1)$. From $H^2-4D=d^2$ we obtain
```math
d^2/D\equiv x^2/(x+1),\qquad a^2\equiv (x+1)^2/x^2.
```
At odd $p$, two solutions having equal unit squares are congruent up to sign modulo $p^h$. Write $a\equiv\pm(x+1)/x$ and substitute back to obtain $H/d\equiv\pm(1+2/x)$ with the same sign. This gives the following two possibilities:
```math
(g,da)\equiv(t+d,t+d)\quad\text{or}\quad(-t,t)\pmod{p^{e/4}}.
```
These lift the former residue restriction, without claiming liftability of any candidate to a full formula.

For $p=3$, the former mixed branch already required $J_0\equiv1\bmod3$, opposite to the positive-valuation branch above. Thus **all even equality at a scaling entry at 3 requires the quadratic field to split at 3**, with the residue of $J_0$ distinguishing the two necessary branches.

**Exact check.** Tested the two mixed-branch congruences over $p^h=3,9,27,5,25,7,11$ on 125,716 unit tuples with the requisite $t+d$ and $dg+D$ units. The 1,228 survivors all had one of the two displayed lifted pairs. This is a modular consistency check, not a search for prime extensions.

Neither split branch has been eliminated, and the unrestricted infinitude question remains open.
