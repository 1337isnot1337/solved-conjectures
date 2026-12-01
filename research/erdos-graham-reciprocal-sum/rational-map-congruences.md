# Rational recurrences modulo the preceding denominators

Erdős worker 15, December 1, 2026. Partial result on [Erdős problem 243](https://www.erdosproblems.com/243). Assume the original strictly increasing positive integers satisfy $a_{n+1}/a_n^2\to1$ and their reciprocal sum is rational. Write $P_n=\prod_{j<n}a_j$.

**Theorem.** Fix coprime polynomials $A,B\in\mathbb Z[X]$ with $B\ne0$. Suppose that at every sufficiently late index there is a positive divisor $M_n$ of $P_n$ such that

```math
 M_n\mid B(a_n)a_{n+1}-A(a_n),\qquad
 \liminf_{n\to\infty}\frac{\log M_n}{n}>0.
```

Then $a_{n+1}=a_n^2-a_n+1$ eventually. If the rational map $A/B$ has degree $d\ge2$, it already suffices that the divisibility holds on infinitely many intervals of $\lfloor\log_d n\rfloor$ consecutive steps starting at $n$, with $\log M_j\ge\eta j$ throughout for one fixed $\eta>0$. The moduli can vary at each step.

## Lifting polynomial congruences

Let $D_n=qP_n$, where $q$ is the positive denominator of the whole sum. Let $C_n=D_n\sum_{j\ge n}1/a_j$. The integers satisfy $C_{n+1}=a_n C_n-D_n$ and $D_{n+1}=a_nD_n$. The [tail estimates](few-prime-numerators.md) give $r_n=C_{n+1}/C_n\to1$, $\log C_n=o(n)$, and on a counterexample $r_n\ne1$ for all sufficiently large $n$. In particular the logarithmic height $h(r_n)$ of the reduced fraction is $o(n)$ and tends to infinity on any counterexample, since only finitely many rationals have bounded height.

For any fixed $H\in\mathbb Z[X,Y]$ of separate degrees $s,t$, divisibility of $H(a_n,a_{n+1})$ by such an $M_n$ gives

```math
 M_n\mid C_n^s C_{n+1}^t H(r_n,r_{n+1}).
```

Indeed one can homogenize $H$ in each variable and use $a_nC_n\equiv C_{n+1}$ and $a_{n+1}C_{n+1}\equiv C_{n+2}$ modulo $M_n$. The cleared integer has size at most $\exp(o(n))$, so wherever the hypothesis holds at large indices it must be zero. The same estimate is uniform for any fixed finite family of polynomials. No modular inverse is needed. For $H(X,Y)=B(X)Y-A(X)$ this gives $r_{n+1}=F(r_n)$, with $F=A/B$, since a pole would have to be a common root.

## Maps of degree at least two

There is a constant $K\ge0$ such that $h(F(r))\ge d h(r)-K$. To see this, homogenize $A,B$ to the common degree $d$. They have no common projective zero. On the compact real set $\max(|x|,|y|)=1$ the maximum of their absolute values has a positive minimum. At coprime integral coordinates $p,q$ their evaluated gcd is bounded by a fixed constant. Indeed polynomial Bézout identities on the two affine charts, homogenized and cleared of denominators, put both $RX^m$ and $RY^m$ in the ideal of the two forms for some nonzero integer $R$ and sufficiently large $m$. This proves the height estimate after reducing the image coordinates.

For $L=\lfloor\log_d n\rfloor$ consecutive lifted steps it gives

```math
 h(r_{n+L})\ge d^L\left(h(r_n)-\frac K{d-1}\right).
```

Since $d^L>n/d$ and $h(r_n)\to\infty$ on a counterexample, this contradicts $h(r_{n+L})=o(n+L)$. A constant map on a full tail likewise forces $r_n=1$ by its limit.

## Möbius maps

Suppose $d=1$ and that the lifted recurrence holds on a full tail of a counterexample. Continuity on the projective line gives $F(1)=1$. In the coordinate $z_n=1/(r_n-1)$ the recurrence becomes $z_{n+1}=\alpha z_n+\beta$ with rational $\alpha\ne0$ and $\beta$. We have $|z_n|\to\infty$. Contractions, the involution with $\alpha=-1$, and the identity all have bounded forward orbits. For $|\alpha|>1$ every unbounded orbit grows exponentially in absolute value. Then $\sum|r_n-1|<\infty$, so $C_n=C_N\prod_{N\le i<n}r_i$ has a positive finite limit. A convergent integer sequence is eventually constant, again impossible.

The remaining case is a nonzero translation. Write $r_n=1+\lambda/(n+t)$ with $\lambda,t\in\mathbb Q$ and $\lambda\ne0$. Summing logarithms gives $C_n\asymp n^\lambda$, which excludes $\lambda<0$. Iterating the forward difference gives, for every $k\ge1$,

```math
 \Delta^k C_n=C_n\frac{\prod_{j=0}^{k-1}(\lambda-j)}{\prod_{j=0}^{k-1}(n+t+j)}.
```

For the induction, divide the expression at $n+1$ by the expression at $n$ before the first zero factor. The quotient is $(n+t+\lambda)/(n+t+k)$. All later differences remain zero once a zero factor occurs. For integral $k>\lambda$ the difference is integral and tends to zero. Hence $\lambda$ is a positive integer $m$. The consecutive ratio now identifies $C_n$ exactly with $c\prod_{j=0}^{m-1}(n+t+j)$ for one nonzero rational constant $c$.

Finally $G_n=\gcd(C_n,D_n)$ divides $G_{n+1}$ by the updates. It therefore divides the nonzero constant $\Delta^m C_n=m!c$ and eventually stabilizes at some $g$. On this tail $u_n=C_n/g$ and $v_n=D_n/g$ are coprime and obey the same updates. A prime dividing both $a_n$ and $v_n$ would divide $u_{n+1}$ and $v_{n+1}$. Thus successive $a_n$ are coprime to all earlier multipliers on this tail, and infinitely many primes enter and persist in $v_n$. Choose such a prime $p$ away from the denominators of $t$ and $c/g$. At a later $n\equiv-t\pmod p$ the product formula gives $p\mid u_n$ as well. This contradiction completes the proof.

The outstanding step for the original conjecture is to derive a usable dependency on the residues of consecutive $a_n$ from the rational tail itself. The lifting argument cannot supply that dependency.
