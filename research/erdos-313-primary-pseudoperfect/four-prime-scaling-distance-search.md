# Real root distance fixes the squarefree part before enumeration

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

This replaces the divisor loop of the [fixed-ratio valuation search](four-prime-scaling-valuation-test.md) with a shorter enumeration in which the squarefree parameter is forced. It searches the entire necessary root condition at each tested ratio, not particular seeds or gaps. The [integer slope certificate](four-prime-scaling-integer-slope-certificate.md) would then apply to any survivors.

Use reduced $m/n>1$, $P=m+n$, $J=mn$, $h=\min(m,n)$, $G=kb^2>Jd^2$, and $L=kb\lambda$. The quadratic algebraic integer $V$ gives
```math
|F(V)|=P^2J^2 d\,G^{3/2}\lt P^2J^{3/2}G^2,\qquad
F(X)=X(X-nG)(X-PG).
```
For $`x=\mathop{\mathrm{Re}}(V)`$, the largest real distance to the three roots of $F$ is at least $PG/2$ and the second largest is at least $hG/2$. The distances from the complex $V$ are at least the respective real distances. So if $\delta$ is the nearest distance from $\lambda$ to $`\{0,2nb,2Pb\}`$, then
```math
0\lt h^2 k^2 b^2\delta^2<64P^2J^3.
```
The strict lower bound follows because the real part cannot equal one of the roots unless that root is the mean of all three (use the real-part equation for $F$), and $m\ne n$. As before $k^2 b^3<192P^2\max(m,n)^3$. Thus only three integer intervals of radius $8PJ^{3/2}/(hb)$ have to be scanned at each $b$, even before taking $k$ into account. Summing these lengths gives order $(PJ^{3/2}/h)\log(2+B)$ candidate traces for $1\le b\le B$, separate from the cost of factoring.

**Squarefree reconstruction.** With $C=(P+n)b$, $E=Pn b^2$, $T=3\lambda-2C$, the previous trace equation determines $\nu=N/G$ by
```math
T\nu=k\lambda(\lambda^2-C\lambda+E).
```
In the unequal case $T$ is nonzero, as shown in the earlier divisor test. Substituting into $c^2=4\nu-k\lambda^2$ gives the factorization
```math
c^2=k\frac{\lambda(\lambda-2nb)(\lambda-2Pb)}{T}.
```
In particular the quotient on the right without $k$ must be positive. Its square class then fixes $k$ uniquely: $k$ is the squarefree part of the product of the four factors $\lambda,\lambda-2nb,\lambda-2Pb,T$ in absolute value. This is because multiplying a positive rational by the squarefree part of its numerator times denominator makes it a rational square, and there is just one positive squarefree integer with this property.

The resulting exact procedure is:

1. Loop over positive $b$ below the cube-root bound; loop over each integer $\lambda$ in the union of the three distance intervals for $k=1$, excluding their centers and $T=0$.
2. Reject negative quotients. Obtain $k$ by squarefree-part lookup for the four factors and cancelling common factors in pairs. Check both strict size inequalities with this $k$.
3. Compute $c^2$ by the factored quotient. Require positive integral square and $\nu=(c^2+k\lambda^2)/4$ integral.
4. Set $A=k(\lambda-Pb)(\lambda-nb)-\nu$. Require $d=|A|c/(2P^2J^2)$ a positive integer and $Jd^2<G$. Only then apply the slope certificate and seed-integrality tests.

For reproducibility the interval radius at step 1 is the integer
```math
\left\lfloor\frac1b\mathop{\mathrm{isqrt}}\left(\left\lfloor\frac{64P^2J^3-1}{h^2}\right\rfloor\right)\right\rfloor.
```
Adjacent nearest-center intervals can be split at the integer midpoint (ties assigned to the smaller center) to avoid duplicates. A smallest-prime-factor sieve gives the squarefree parts of the four factors; all subsequent divisions, squares, and integrality tests can be done in exact integer arithmetic.

**Exact search result.** Tested all 127 reduced ratios $1\le n<m\le20$, plus their reciprocals by symmetry. There were 102,068,199 distinct bounded $(b,\lambda)$ pairs after skipping the centers. The positive quotient condition retained 63,947,501; the squarefree-part and size conditions retained 53,764; the positive-square and norm-integrality tests retained 41,539; and the gap-integrality test retained 381. Only one had positive $d$ with $Jd^2<G$:
$
(m,n,b,k,\lambda,c,d)=(20,1,2,23,14,70,2).
$
For this tuple $G=92$ and $\nu=2352$. The slope certificate has $B_0=18032$, $C_0=4900$, and $E_0=5292$, hence quadratic discriminant $414892800$, strictly between $20368^2$ and $20369^2$. It has no rational slope. Therefore all 127 tested ratios and their reciprocals are excluded, including the first example found in this search that passes all root-data tests but fails global slope reconstruction. The earlier range through 9 had no root-data survivor.

This tests a growing finite collection of scale ratios, not the unrestricted branch. No prime extension and no solution to Erdős #313 are claimed.
