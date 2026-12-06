# The opposite-parity scaling obstruction at 2

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

This concerns the nonconstant balanced formulas of [the fixed-scaling note](four-prime-fixed-scaling-test.md). In addition to the root equations, it uses the existence of an actual even seed with odd adjoining denominators.

**Proposition.** Let $m,n$ be the coprime positive numerator and denominator of the scale $u=m/n$ and suppose they have opposite parity. If the nonconstant balanced formulas admit an even integer seed $t$ with odd positive integer gap $d$ and odd integer $q,r$, then
```math
G=mn\,d g\equiv3\bmod8,\qquad
v_2(c)=v_2(mn),
```
where $4N-L^2=G c^2$, and $L,N$ are the trace and norm of the quadratic algebraic integer $V$ in the fixed-scaling note. The last denominator need not be integral for this implication.

**Seed identity.** Put $P=m+n$, $J=mn$, $e=v_2(J)\ge1$, and $D=t(t+d)$. The specialization of the formula for $g$ gives
```math
G=d(n^2q+m^2r)-P^2D.
```
Since $D$ is even, $G$ is odd, and $v_2(g)=-e$. Let $a\ne0$ be the slope of $\ell$; the affine map $`V(t)=PJd\,\ell(t)`$ has slope $A=PJd a$. Write $I=da^2/g$. If $T$ is a root of $B$, the real-part relation from [the equal-scaling note](four-prime-equal-scaling-obstruction.md) gives $`\mathop{\mathrm{Re}}(T+d/2)=da(\mathop{\mathrm{Re}}(V)/(PG)-1/2)`$, independent of $u$. Consequently
```math
2V(t)=L(1-I)+PG I+A(2t+d).
```
Also $V(t)=P n^2 d q-P^2 nD$ is an integer and has parity $n\bmod2$.

The equality $2v_2(a)=-e$ is impossible. In that case $I$ is a 2-adic unit, $1-I$ is even, and $v_2(A)=e/2\ge1$; the right side of the displayed identity is odd and the left side even. Let $\beta=g/d-a^2$ be the leading coefficient of $B$. Since the two terms have unequal valuation, one obtains
```math
v_2(d\beta/A^2)=
\begin{cases}
-2e & \text{if }2v_2(a)<-e,
\\ -3e-2v_2(a)& \text{if }2v_2(a)>-e.
\end{cases}
```
Both are negative. At the actual seed, $dB=dqr-D(q+r)$ is odd. But $dB=(d\beta/A^2)(V(t)^2-LV(t)+N)$, by factoring $B$ through its two roots. Hence $V(t)^2-LV(t)+N$ is even.

**Local root identity.** Work at a place above 2 of the quadratic field containing $V$. Since $V(t)^2-LV(t)+N$ is even, at least one of $V$ and its conjugate has the parity of $V(t)$ there; choose that root. In $F(X)=X(X-PG)(X-nG)$, the two roots of that parity are $PG,nG$ when $m$ is even, and $0,nG$ when $n$ is even. They differ by $2^e$ times a unit. The other factor is a unit at $V$, and the root identity $F(V)^2=-P^4J^4d^2G^3$ makes the sum of the two remaining valuations exactly $2e$. Both must equal $e$: if one is below $e$ both are equal and below $e$, and if one is above $e$ the other equals $e$.

Thus for either of those nearby integer roots $r_0$, the reduction of $\eta=(V-r_0)/2^e$ is neither 0 nor 1 because both scaled differences are units. The residue field is therefore $\mathbb F_4$. Conjugation swaps the two distinct roots of the irreducible quadratic over $\mathbb F_2$ obtained by reducing the local minimal polynomial of $\eta$. Its trace and norm are odd, so its discriminant is 5 modulo 8. That discriminant is $-G(c/2^e)^2$. Its being odd first gives $v_2(c)=e$, and modulo 8 it then gives $G\equiv3\bmod8$. This proves the proposition.

**Exact cross-check.** For coprime opposite-parity $1\le n<m\le10$, odd $G\le31$, $0\le L<32$, and $1\le c\le32$, formed $N=(L^2+G c^2)/4$ and kept integer $N$ with the seed-parity root modulo 2 (67,584 checks). Then tested that the trace of $F(V)$ vanishes modulo $2^{4e+2}$ and that its norm has valuation $4e$. All 396 surviving tuples satisfied both conclusions; 12 were in the even-$`e`$ case. This local test does not require a polynomial identity or a prime specialization; the proof, rather than the range of this check, is uniform.

Same-parity scalings and seed parities outside the proposition are not excluded. This is not a resolution of the underlying infinitude problem.
