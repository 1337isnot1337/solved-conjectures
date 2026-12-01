# Four elliptic factors of the common sextic cover

**Partial theorem for Erdős #364.** For $4\mid n$, $n>0$, write $n^3-n=A z^6$ with $A$ positive sixth-power-free. Put

```math
F=\mathbb Q(i,\sqrt3),\qquad r^4=2\sqrt3-3,\quad r>0,\qquad
L=F(r),\quad \alpha=r^2.
```

On the rational Mordell curve $M_A:Y^2=X^3-A$, the difference between its Mordell–Weil ranks over $L$ and over $F(\alpha)$ is at least four. This holds for every such center. For a powerful triple the four independent points constructed below must also reduce to infinity at every prime above each $p\ge5$ with $v_p(A)=1$. Their exact denominator depths are given below.

## Explicit elliptic factors

The smooth projective model of $C_A:t^3-t=A s^6$ has genus four. The degree-six map to the $t$-line is fully ramified over $0,1,-1$ and has three points of index two above infinity. Riemann–Hurwitz gives $2g-2=-12+15+3=6$. At $A=1$ this superelliptic curve and its order-twelve automorphism also appear in work on normal forms. [Borowiecki, §4](https://borowiecki.dev/pdf/2609.00672)

Two quotient maps over $\mathbb Q$ take $(t,s)$ to

```math
(At,A^2s^3)\quad\text{on }Y^2=X^3-A^2X,qquad
(-A s^2/t,A/t)\quad\text{on }Y^2=X^3+A^2.
```

Removing the square or cube factor from $A$ gives the previously studied [congruent-number point](elliptic-primitivity.md) and [Mordell point](mordell-primitivity.md), respectively. The homomorphisms induced by the other two maps come from the identity

```math
(1+\sqrt3\alpha t)^2=(1+\alpha t)^3-\alpha^3(t^3-t),
\qquad \alpha^2=2\sqrt3-3.
```

One map $f$ to $M_A$ and its conjugate $g$ are given by

```math
f(t,s)=\left(\frac{t+1/\alpha}{s^2},\frac{1+\sqrt3\alpha t}{r^3s^3}\right),
\qquad g=\sigma f,\qquad \sigma(r)=ir.
```

Here $L/F$ is cyclic of degree four. The real number $2\sqrt3-3$ and its negative both have rational norm $-3$ from $\mathbb Q(\sqrt3)$, so neither can be a square there. A real element becoming a square after adjoining $i$ is a square or the negative of a square before adjoining it. Hence $2\sqrt3-3$ is nonsquare in $F$, and Kummer theory gives the assertion since $i\in F$. The displayed rational maps extend to the smooth projective curves.

All four maps induce a product isogeny from the Jacobian of $C_A$ to the product of their elliptic targets over $L$. In fact their pullbacks of $dX/Y$ are nonzero constant multiples of

```math
\frac{dt}{s^3},\quad\frac{dt}{s^4},\quad
\left(1-\frac{\sqrt3}{\alpha}t\right)\frac{dt}{s^5},\quad
\left(1+\frac{\sqrt3}{\alpha}t\right)\frac{dt}{s^5}.
```

Direct differentiation gives the last two using $1-2\alpha t-3t^2=(1+\sqrt3\alpha t)(1-\sqrt3 t/\alpha)$. The first three powers of $s$ in the denominators belong to distinct characters under $s\mapsto\zeta_6s$, and the last two linear factors are independent. The resulting differential isomorphism between two four-dimensional abelian varieties proves the isogeny in characteristic zero.

## The two new images have rank four under complex multiplication

Set $P=f(n,z)$, so $g(n,z)=\sigma P$ and $\sigma^2P=-P$. To see that $P$ is nontorsion, base change to a finite extension containing $\lambda$ with $\lambda^6=-A$. On $Y^2=X^3+1$ its abscissa $x=X(P)/\lambda^2$ satisfies

```math
x^3=-\frac{(1+\alpha n)^3}{\alpha^3(n^3-n)}.
```

At every prime over three the numerator is a unit, since $\alpha^4+6\alpha^2-3=0$ is Eisenstein there over $\mathbb Q_3$. The abscissa has negative valuation. There also exists $p\ge5$ dividing $n^3-n$. Otherwise both odd coprime integers $n-1,n+1>1$ would be powers of three. At any such $p$, $n\equiv0,1,-1\pmod p$ and $\alpha,1+\alpha,1-\alpha$ are units: their rational norms from $\mathbb Q(\alpha)$ have absolute values $3,4,4$. Hence $x$ again has negative valuation. At both primes the point therefore belongs to the formal group of the integral equation, whose torsion is primary to the residue characteristic. Two distinct residue characteristics force a torsion point belonging to both groups to be the identity; the displayed point is finite. This proves the assertion.

The endomorphism $[\zeta_3]:(X,Y)\mapsto(\zeta_3 X,Y)$ is defined over $F$. If the span of $P,\sigma P$ modulo torsion over $\mathbb Q(\zeta_3)$ had dimension one, $\sigma$ would act on it by a scalar whose square is $-1$. The field $\mathbb Q(\zeta_3)$ has no such scalar. Thus $P,[\zeta_3]P,\sigma P,[\zeta_3]\sigma P$ are independent over $\mathbb Z$. They all belong to the minus eigenspace of $\sigma^2$, which is disjoint from $M_A(F(\alpha))\otimes\mathbb Q$. This proves the relative rank bound for every input center.

## The additional constraint of powerfulness

Fix $p\ge5$ dividing $n^3-n$ and put $d=\lfloor v_p(n^3-n)/6\rfloor$. Normalize valuations in $L$ by $v(p)=1$. For $P$ and $\sigma P$ the numerators of their abscissae are units by the norm computation. The same holds for their two complex multiplication images. Each abscissa therefore has valuation exactly $-2d$. Positive $d$ puts all four points in the formal group, with parameter valuation $d$; $d=0$ gives a finite reduction.

If $v_p(A)=1$, the actual exponent of $p$ in the triple is $1+6d$. Powerfulness requires $d\ge1$ at *every* such prime, simultaneously for the four specified points. The rank bound alone holds also for nonpowerful triples. Multiples can force formal reduction for arbitrary points, so the condition concerns these explicit images and does not establish the conjecture.
