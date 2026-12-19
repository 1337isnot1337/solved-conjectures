# Critical valuations at odd primes

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

The [critical argument at 2](four-prime-scaling-critical-two-adic.md) extends to an explicit finite-field test at every odd prime. It completely excludes the analogous critical valuation at 3 for coprime seeds.

Take the nonconstant balanced formulas, and put $P=m+n$, $J=mn$, $G=Jdg$, $U=P^2J^2d$, and $D=t(t+d)$. With a positive integer seed $t$ coprime to the positive integer gap $d$ and integer $q,r$, we have
```math
G=d(n^2q+m^2r)-P^2D,\qquad
F(V)^2=-U^2G^3,\quad F(X)=X(X-PG)(X-nG).
```
Fix any odd prime $p$, and suppose $f=v_p(G)>0$ satisfies the critical relation $3f=2v_p(U)$. This implies $f$ is even and **$`p\mid PJ`$**: otherwise $p\mid d$ and $p\nmid P$, so coprimality gives $D$ a unit, contrary to $p\mid G$. The same seed identity shows that if $p\mid J$, necessarily $p\nmid d$ in this situation.

As at 2, the critical relation forces $v(V)=f$ at every place above $p$. A strictly smaller valuation would make all three factors too small; a strictly larger one would make their sum too large, since the factors at 0 and $PG$ could not both have valuation $f$ unless $v(V)=f$. More directly, if $v(V)>f$ and **both** $PG,nG$ have valuation $f$, the factor at zero alone makes the sum too large; if either center is deeper, each other factor still has valuation at least $f$. Write $Y=V/p^f$, $G_0=G/p^f$, $U_0=U/p^{v_p(U)}$. The normalized identity is
```math
[Y(Y-PG_0)(Y-nG_0)]^2=-U_0^2G_0^3.
```
Since the entries $m,n$ are coprime, exactly one of $m,n,P$ is divisible by $p$. Thus among the three centers modulo $p$ there is a double center $r$ and a simple center $r+s$, with $s\ne0$. The change $Y=r+s X$ gives the necessary residue equation
```math
X^2(X-1)=w,\qquad w^2=\omega:=-U_0^2G_0^3/s^6\ne0.
```

**Exact finite-field criterion.** If $\omega$ is a square in $\mathbb F_p$, then the two conjugate residues of the original root equation have opposite nonzero right sides in $\mathbb F_p$. Indeed the field splits at $p$ since $-G_0$ is a square unit modulo $p$; lifting its square root modulo powers of $p$ gives the two local roots. Therefore both $w$ and $-w$ must lie in the image of $X^2(X-1)$ on $\mathbb F_p$.

If $\omega$ is a nonsquare, the residue field is quadratic, and $w$ has trace zero. In this case the admissible values of $\omega$ are exactly the nonzero values
```math
Z(3A^2-2A+Z)^2,\qquad
A^2(A-1)+Z(3A-1)=0,
```
with $A\in\mathbb F_p$ and $Z$ a nonsquare in $\mathbb F_p$. In fact write $X=A+T$ with $`\mathop{\mathrm{Tr}}(T)=0`$ and $T^2=Z$; then the real component of $X^2(X-1)$ is the displayed vanishing expression and its imaginary component is $T(3A^2-2A+Z)$. Conversely every such $A,Z$ gives a root for one square root of $\omega$, and conjugation gives the other. This is equivalence at the residue level only, not a lifting or prime-specialization result.

**Consequences at the smallest primes.**

- At $p=3$, the image on $\mathbb F_3$ is $`\{0,1\}`$ so no nonzero opposite pair occurs. For the nonsquare test $Z=2$, the real-part equation becomes $Z=A^2(A-1)$ in $\mathbb F_3$, whose right side is 0 or 1. Thus no critical $p=3$ is possible.
- At $p=5$, no opposite pair occurs in the image on $\mathbb F_5$. The nonsquare test leaves only $\omega=3$. For example, $A=1,2,3$ respectively force $Z=0$, are inconsistent, or force $Z=4$; $A=0$ forces $Z=0$, and $A=4$ gives $Z=2$, producing $\omega=3$. Thus all critical $p=5$ cases must be inert and satisfy this explicit normalized congruence.

Checked all 65,792 elements of $\mathbb F_{p^2}$ for the 24 odd primes $p\le97$, directly multiplying in a quadratic field and checking the image, as a cross-check of the residue criterion. The first rows are (square $\omega$ set; nonsquare $\omega$ set):
- $3$: empty; empty.
- $5$: empty; $`\{3\}`$.
- $7$: $`\{4\}`$; $`\{3,6\}`$.
- $11$: $`\{1,5\}`$; $`\{2,7,10\}`$.
- $13$: $`\{3,12\}`$; $`\{2,6,7,11\}`$.

Other valuations at 3, and the surviving residue classes at larger primes, still need analysis. This is not a resolution of the unrestricted infinitude conjecture.
