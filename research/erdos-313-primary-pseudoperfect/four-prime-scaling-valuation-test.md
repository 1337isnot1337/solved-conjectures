# Prime valuations accelerate the unequal scaling test

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

This strengthens the [fixed-scaling finite test](four-prime-fixed-scaling-test.md). For reduced $u=m/n>1$, write $P=m+n$, $J=mn$, $h=\min(m,n)$, and $G=Jdg>d^2J$. At a root of the nonconstant balanced denominator the quadratic algebraic integer $V$ satisfies
```math
F(V)^2=-P^4J^4d^2G^3,\qquad F(X)=X(X-PG)(X-nG).
```
Let $L,N$ be the trace and norm of $V$, and write $G=k b^2$ with $k$ positive and squarefree.

**Divisibility of trace and norm.** For any valuation above a rational prime $p$, normalized by $v(p)=1$, we have $v(V)\ge v(G)/2$. Indeed, if $v(V)\ge v(G)$ this is immediate. Otherwise all three factors of $F(V)$ have the same valuation $v(V)$ and the identity gives $6v(V)\ge3v(G)$. The same holds for the conjugate of $V$ at each valuation. Thus
```math
kb\mid L,\qquad G\mid N
```
(the trace valuation is an integer at least $v_p(G)/2$, and the norm valuation is at least $`v_p(G)`$).

The previous distance argument now improves: $`\mathop{\mathrm{Re}}(V)=L/2`$ and all three real roots of $F$ lie on the grid of multiples of $kb$. The real part is not a root, because the three roots are not an arithmetic progression and $F(V)$ is purely imaginary. Therefore its smallest distance to a root is at least $kb/2=G/(2b)$. The second and third distances are still at least $hG/2$ and $PG/2$. The real-part equation gives $`(\mathop{\mathrm{Im}} V)^2\ge hG^2/(12b)`$, so $|F(V)|^2\ge h^3 P^2 G^6/(192b)$. Combining this with $G>Jd^2$ gives
```math
k^2 b^3=G^2/b<192P^2\max(m,n)^3.
```

**Reduced enumeration.** Put $\lambda=L/(kb)$, $\nu=N/G$, $C_0=(P+n)b$, and $E_0=Pn b^2$. Taking the trace as in the previous note gives
```math
(3\lambda-2C_0)\nu=k\lambda(\lambda^2-C_0\lambda+E_0).
```
The nonzero divisor $T=3\lambda-2C_0$ therefore divides the smaller number $2k C_0(9E_0-2C_0^2)$. The discriminant $4N-L^2=G(4\nu-k\lambda^2)$ and the coefficient $\alpha=L^2-N-(P+n)GL+PnG^2=G[k(\lambda^2-C_0\lambda+E_0)-\nu]$ in the previous note's linear remainder give
```math
Q=4\nu-k\lambda^2=c^2>0,\qquad
\left|k(\lambda^2-C_0\lambda+E_0)-\nu\right|c=2P^2J^2d
```
for an integer $c$. Indeed $Q$ is integral and a rational square by the equation for $F(V)^2$, hence an integer square. These tests involve only a square and a divisibility after finding each candidate trace.

Reproduction, using integer divisors and integer square roots:

~~~python
from math import gcd, isqrt
from sympy import divisors, factorint

counts = [0, 0, 0, 0]
hits = []
for m in range(2, 10):
    for n in range(1, m):
        if gcd(m, n) != 1:
            continue
        P, J = m+n, m*n
        limit = 192*P**2*m**3
        b = 1
        while b**3 < limit:
            C0, E0 = (P+n)*b, P*n*b*b
            for k in range(1, isqrt((limit-1)//b**3)+1):
                if any(e > 1 for e in factorint(k).values()):
                    continue
                counts[0] += 1
                G = k*b*b
                for a in divisors(abs(2*k*C0*(9*E0-2*C0*C0))):
                    for T in (a, -a):
                        L, rem = divmod(T+2*C0, 3)
                        if rem:
                            continue
                        counts[1] += 1
                        U = L*L-C0*L+E0
                        N, rem = divmod(k*L*U, T)
                        Q = 4*N-k*L*L
                        if rem or Q <= 0:
                            continue
                        counts[2] += 1
                        c = isqrt(Q)
                        if c*c != Q:
                            continue
                        counts[3] += 1
                        d, rem = divmod(abs(k*U-N)*c, 2*P**2*J**2)
                        if not rem and 0 < J*d*d < G:
                            hits.append((m, n, k, b, L, N, d))
            b += 1
print(counts, hits)
~~~

The exact test ruled out all 27 reduced ratios with $2\le m\le9$ and $1\le n<m$, and their reciprocals. The four counts are 110,870 parameter pairs, 22,212,176 traces, 9,875,118 positive discriminants, and 24,842 square discriminants. No square candidate passed the final gap test. At ratio 2 alone, the reduced test uses 6,762 traces rather than the earlier test’s 6,629,355.

No bound independent of the ratio has been established. The inequalities and congruences above may help get one, but the full balanced branch and the unrestricted infinitude conjecture remain open.
