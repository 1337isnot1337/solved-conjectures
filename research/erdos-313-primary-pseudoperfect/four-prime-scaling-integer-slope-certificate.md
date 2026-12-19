# An integer certificate for reconstructing the balanced slope

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

The [local constructions](four-prime-scaling-entry-isolated-local-solutions.md) show why the isolated branch cannot be ruled out at one prime. This returns to the global rational-polynomial problem. It turns the geometric slope reconstruction in [the fixed-ratio test](four-prime-fixed-scaling-test.md) into a single integer factor and square-class test.

Let $u=m/n\ne1$ be reduced, $P=m+n$, $J=mn$ and $G=Jdg=kb^2>d^2J$ with $k$ squarefree. Use the root notation of [the valuation reduction](four-prime-scaling-valuation-test.md): $`L=\mathop{\mathrm{Tr}}(V)=kb\lambda`$, $`N=\mathop{\mathrm{Norm}}(V)`$ and $4N-L^2=Gc^2$ for positive integer $c$. Put
```math
B_0=k(\lambda-Pb)^2,\qquad C_0=c^2,\qquad E_0=P^2(G-Jd^2)>0.
```
Here $B_0>0$: if $L=PG$, then $z=V/(PG)$ has real part $1/2$. In the root identity $z(z-1)((1+u)z-1)$ must be purely imaginary, but its first two factors have nonzero real product and the last factor has nonzero real part $(u-1)/2$.

**Certificate.** The positive-leading slope can be reconstructed over the rationals from the root data if and only if there is an integer $M$ satisfying
```math
0\lt M\lt B_0,\qquad (B_0-M)(M+C_0)=E_0 M,\qquad M/J\text{ is a rational square}.
```
In particular $M$ is the unique positive root of
```math
M^2+(C_0-B_0+E_0)M-B_0 C_0=0.
```
Thus $M\mid B_0 C_0$ and $(M+C_0)/\gcd(M,C_0)\mid E_0$. If $J=j_0 j_1^2$ with $j_0$ squarefree, then $M=j_0 y^2$ for an integer $y>0$. The slope is then
```math
a=\pm\frac{b y}{d(\lambda-Pb)j_1}.
```

**Proof of equivalence.** Write $z=1/2+w+i v$ at a root and put $I=da^2/g$. The real-root-coordinate relation in the earlier notes is
```math
d/g-1=(I-1)(4w^2+4v^2/I).
```
Substitute $4w^2=(L-PG)^2/(P^2G^2)=B_0/(P^2G)$ and $4v^2=C_0/(P^2G)$. Since $P^2G(d/g-1)=-E_0$, the relation becomes $(1-I)(B_0+C_0/I)=E_0$. Set $M=I B_0$ to get the certificate equation. A rational $M$ is an integer by the monic polynomial, $0<I<1$ yields the interval, and $M=J[d a(\lambda-Pb)/b]^2$ yields the square class. The two divisor assertions follow from the equation, using $\gcd(M,M+C_0)=\gcd(M,C_0)$.

Conversely such an integer gives rational $I=M/B_0$ with $0<I<1$ and the two indicated slopes, so the real and imaginary comparisons recover $\ell=g(1/2+w)+a(T+d/2-da w)$. At the inverse images of the two roots $z$ this gives $S=gz(z-1)$; the original equation for $F(V)$ then gives $Sqr+1/d=0$ at both roots of $B=gS+g\ell-\ell^2$. Hence there is no polynomial remainder in the division by $B$. This establishes existence of the rational coefficient identity from the certified root data; it does not guarantee even one integer seed, which still requires checking simultaneous integrality.

**Exact arithmetic cross-check.** As a filter-only experiment (without imposing the earlier root equations), took the 17 reduced ratios with $1\le n<m\le7$, squarefree $k\le22$, $1\le b\le9$, positive $d$ with $Jd^2<kb^2$, and $1\le|\lambda-Pb|,c\le18$. Of 3,506,976 tuples, 16,276 gave an integral positive quadratic root, and only 4,847 had the required square class of $J$. The integer-root candidates all passed the two asserted divisor identities. This experiment checks how the new certificate separates arithmetic stages; the passing tuples are not extensions.

A useful next step is to use the certificate as a global sieve together with the earlier cubic trace and norm conditions, or derive an obstruction independent of the ratio. The unrestricted infinitude conjecture remains open.
