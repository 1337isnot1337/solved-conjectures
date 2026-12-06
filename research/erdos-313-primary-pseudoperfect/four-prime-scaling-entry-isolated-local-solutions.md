# The isolated equality branch genuinely survives locally

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

The [isolated-pair congruences](four-prime-scaling-entry-isolated-lifts.md) do not lead to a local contradiction at 3. More generally, the isolated equality branch has exact solutions over the relevant odd $p$-adic field, with all three specialized denominators units. This is a limitation of the single-prime strategy, not a construction of primary pseudoperfect numbers.

**Proposition.** Let $p$ be odd, $p\mid m$ in a reduced $m/n>0$, and $v_p(J)=2h>0$ for $J=mn$. Write $J_0=J/p^{2h}$ and suppose $-J_0$ is a square unit modulo $p$. For any positive integers $d,t$ with $p\nmid d$ and $2t+d\equiv0\bmod p^{2h}$, there are parameters over $\mathbb Q_p$ in the nonconstant balanced formulas, with $v_p(G)=2h$, $v_p(a)=h$, both root valuations $3h$, seed valuation $v_p(V_0)>3h$, and $q(t),r(t),s(t)$ all $p$-adic units. The positive integer seed and gap may be required to be coprime (for example take $d=1$). The slope and intercept are not required to be rational, and primality is not asserted.

**Choose the local roots.** Set $P=m+n$, $G=Jdg$, $G_0=J_0dg$ and $U_0=P^2J_0^2d$. Vary $g$ over rational numbers in the class $d/4\bmod p^{2h}$; these may be taken greater than $d$ in the real ordering. Then $-G_0$ is a square unit in $\mathbb Q_p$: its reduction is $-J_0$ times the square $d^2/4$. Choose a unit square root $\xi$. For each sign, solve
```math
Y(p^hY-PG_0)(p^hY-nG_0)=\pm U_0 G_0\xi.
```
Modulo $p$ this is linear with unit derivative, so each equation has a unique lift for its prescribed unit residue by simple-root Hensel lifting. Set $V_\pm=p^{3h}Y_\pm$. They are distinct, with opposite leading units, and satisfy $F(V_\pm)=\pm U G\sqrt{-G}$ for $U=P^2J^2d$, choosing $\sqrt{-G}=p^h\xi$. Let $L=V_++V_-$ and $N=V_+V_-$. The trace equation and opposite leading units give $v_p(L)=4h$, as in the isolated-pair note, and $v_p(N)=6h$.

**Choose the slope and reconstruct the polynomial identity.** Define
```math
\mathcal U=(L/(PG)-1)^2,\qquad \mathcal W=(4N-L^2)/(P^2G^2).
```
The first is $1\bmod p$ and the second has valuation $2h$. The equation for $I=da^2/g$ from the two algebraic roots is
```math
\mathcal U I^2+(\mathcal W-\mathcal U-d/g+1)I-\mathcal W=0.
```
With $I=p^{2h} I_0$ and after dividing by $p^{2h}$, this has a unique unit solution $I_0$ by Hensel lifting, since the reduction is linear with coefficient $-d/g$. Moreover
```math
(g/d)I_0\equiv-(g/d)^2\mathcal W/p^{2h}
\equiv-\frac{4J_0}{n^2d^3g}\bmod p.
```
The last formula follows directly from the leading norm $N/p^{6h}\equiv U_0^2/(P^2n^2G_0)$. Since $g\equiv d/4$, the right side is $-J_0$ times the square $16/(n^2d^4)$. Lift a square root $a_0$ of $(g/d)I_0$ and use $a=p^h a_0$.

To check that this constructs the local polynomial identity, set $w=L/(2PG)-1/2$ and choose the affine function
```math
\ell(T)=g(1/2+w)+a(T+d/2-da w).
```
If $z_\pm=V_\pm/(PG)$, then the inverse images under $\ell(T)/g$ have $T_\pm+d/2=da w+(g/a)(z_\pm-1/2-w)$. Expanding their squares gives $T_\pm(T_\pm+d)/d=g z_\pm(z_\pm-1)$: the cross term agrees identically and the remaining equation is the displayed quadratic in $I$. Thus they are the two roots of $B=gS+g\ell-\ell^2$ with $S=T(T+d)/d$. This is quadratic since $g/d-a^2$ is a unit. The earlier root identity reverses: $F(V_\pm)^2=-U^2G^3$ gives $Sqr+1/d=0$ at each root. Therefore the polynomial $s=(Sqr+1/d)/B$ is defined over $\mathbb Q_p$, with no remaining polynomial remainder.

**Specialization and units.** With $D=t(t+d)$, $H=2t+d$, and $Z=V_0/(PJ)=d\ell(t)$, the affine identity gives
```math
2Z=\frac{L}{PJ}(1-I)+dg I+daH.
```
Every term has valuation at least $2h$, so $v_p(V_0)\ge4h>3h$. The seed values are
```math
q=(D+u(D+Z))/d,\qquad r=(D+(D+dg-Z)/u)/d.
```
Here $q$ is a unit and $r$ integral, since $D+dg\equiv0\bmod p^{2h}$ and $v_p(u)=2h$. Also $B(t)$ is a unit because $gS(t)$ is a unit and $\ell(t)$ has positive valuation. Finally $Z/p^{2h}\bmod p$ depends only on $g\bmod p$ and the fixed entries and gap: use the affine identity, the residue of $I_0$, and the leading trace formula $L\equiv-2(P+n)GN/(PnG^2)$ to relative precision at least $p$. The term $daH$ drops out. As $g$ varies by multiples of $p^{2h}$, the next digit of $g$ therefore runs $r$ through all residues. Exclude $r=0$ and the one residue giving $Dqr+1=0\bmod p$; at least one residue remains even for $p=3$. This also makes $s$ a unit.

**Exact lifting check.** Implemented digit-by-digit lifting through 24 powers of each of $p=3,5,7$, with $h=1,2,3$, $n=d=1$, $m=(p-1)p^{2h}$, and $t=(p^{2h}-1)/2$. Across the 45 choices of the next digit of $g$ over the nine cases, $r$ ranged through the entire residue field every time. For example at $p=3$ the three pairs $(r,s)$ modulo 3 were $(2,0),(1,1),(0,2)$ at each depth parameter $h$.

Thus arbitrarily deep congruences at a single odd prime cannot by themselves exclude this isolated equality branch. Rational polynomial coefficients, compatibility across primes, and simultaneous primality are all additional problems. The original infinitude conjecture remains open.
