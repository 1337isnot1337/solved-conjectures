# A finite test for each unequal scaling ratio

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

This continues [the varying-denominator balanced formulas](four-prime-equal-scaling-obstruction.md), with $S=t(t+d)/d$, $u=m/n>0$ in lowest terms, $m\ne n$, $g>d>0$, and $\ell$ rational affine. The identities are
```math
q=S+u(S+\ell),\quad r=S+(S+g-\ell)/u,\quad
B=gS+g\ell-\ell^2,\quad Bs=Sqr+1/d.
```
Here $B$ is a quadratic with nonreal roots and $d$ is an integer. Set $P=m+n$, $J=mn$, and $h=\min(m,n)$.

**Finite reduction.** If the formulas have a single integer specialization, then $G=Jdg$ is an integer: use $g=(q-S)/u+u(r-S)-2S$. The bound $g>d$ gives $G>Jd^2$. At a complex root of $B$, put $z=\ell/g$. The root identity gives
```math
d g^3[z(z-1)((1+u)z-1)]^2=-u.
```
Define $V=PGz$, and $F(x)=x(x-PG)(x-nG)$. Substitution gives
```math
F(V)^2=-P^4 J^4 d^2 G^3.
```
In particular $V$ is an algebraic integer, by the monic polynomial $F(x)^2+P^4J^4d^2G^3$. Its imaginary part is nonzero by the root identity, and its degree is two since $\ell$ is affine and $B$ quadratic. Therefore its real part $x$ is half an integer. Write $V=x+i y$. Since $F(V)$ is purely imaginary,
```math
F(x)=y^2(3x-(P+n)G).
```
If $x$ were one of $0,nG,PG$, that root would be the mean of all three, which is impossible for $m\ne n$. Thus the distance to the nearest root is at least $1/2$. The second-largest of the three distances is at least $hG/2$, because the minimum spacing is $hG$; the largest is at least $PG/2$, by the two endpoints. The absolute value of the sum of the three signed distances is at most three times the largest. Dividing in the real-part relation consequently gives $y^2\ge hG/12$. Since the factors other than the nearest have magnitudes at least $hG/2$ and $PG/2$, we get
```math
P^4J^4d^2G^3=|F(V)|^2\ge h^3 P^2G^5/192.
```
Combine with $G>Jd^2$ to obtain the explicit bound
```math
0\lt G<192(m+n)^2\max(m,n)^3.
```

**Exact enumeration.** Write the minimal polynomial of $V$ as $X^2-LX+N$. Use $C=(P+n)G$, $E=PnG^2$, so $F(X)=X^3-CX^2+EX$. Modulo the minimal polynomial, $F(V)=\alpha V+N(C-L)$ with $\alpha=L^2-N-CL+E$. Taking the trace gives
```math
(3L-2C)N=L(L^2-CL+E).
```
The divisor $T=3L-2C$ is nonzero, and it divides $2C(9E-2C^2)$ (multiply the right side by 27 and substitute $3L\equiv2C\bmod T$). This constant is nonzero because $9E-2C^2=(2PG-nG)(2nG-PG)$. Enumerate the signed divisors $T$, then recover $L=(T+2C)/3$ and $N=L(L^2-CL+E)/T$, rejecting nonintegers. Require $4N>L^2$, and test whether
```math
d^2=\frac{\alpha^2(4N-L^2)}{4P^4J^4G^3}
```
is a positive integer square with $Jd^2<G$. Any possible formula at the fixed ratio must reach this point.

For completeness one can finish the finite test even if some tuples survive. Recover $`w=\mathop{\mathrm{Re}}(z)-1/2`$, $`R=(\mathop{\mathrm{Im}}(z))^2`$ from $V/(PG)$ using the trace and discriminant, and put $c=d/(4g)-1/4$. The real/imaginary comparison in the equal-scaling note, valid for all $u$, requires $I=da^2/g$ to be a rational root in $(0,1)$ of
```math
w^2 I^2+(R-w^2-c)I-R=0,
```
where $a$ is the slope of $\ell$. Test whether $gI/d$ is a rational square and recover both signs of $a$. With $X=t+d/2$, the candidate affine function is $\ell=g(1/2+w)+a(X-da w)$. Verify the polynomial identity and check for a residue class of simultaneous integral values using a common coefficient denominator. If desired check $\gcd(t,d)=1$ on residue classes modulo the least common multiple with $d$. This yields a finite algorithm for the existence of integer specializations at a fixed ratio; it does not decide simultaneous primality when integral specializations exist.

**Exact ratio 2 test.** For $(m,n)=(2,1)$, the bound is $G<13,824$. Enumerating the above divisors and rejecting nonintegral $L$ examined $6,629,355$ traces; $2,516,072$ gave integral $N$ and positive $4N-L^2$. None gave an admissible square $d^2$. Below is an exact reproduction of the terminal enumeration (standard SymPy integer divisors); no floating point is needed.

~~~python
from math import isqrt
from sympy import divisors

m, n = 2, 1
P, J = m+n, m*n
counts = [0, 0]
hits = []
for G in range(1, 192*P**2*max(m,n)**3):
    C, E = (P+n)*G, P*n*G**2
    denom = 4*P**4*J**4*G**3
    for a in divisors(abs(2*C*(9*E-2*C*C))):
        for T in (a, -a):
            L, rem = divmod(T+2*C, 3)
            if rem:
                continue
            counts[0] += 1
            N, rem = divmod(L*(L*L-C*L+E), T)
            Q = 4*N-L*L
            if rem or Q <= 0:
                continue
            counts[1] += 1
            alpha = L*L-N-C*L+E
            d2, rem = divmod(alpha*alpha*Q, denom)
            if not rem and 0 < J*d2 < G and isqrt(d2)**2 == d2:
                hits.append((G, L, N, isqrt(d2)))
print(counts, hits)
~~~

Exchanging $q,r$ sends $u$ to $1/u$ and $\ell$ to $g-\ell$, so this also excludes ratio $1/2$. The bound grows with the numerator and denominator of the scale ratio. A uniform exclusion or a construction at some ratio, and the full infinitude question, remain open.
