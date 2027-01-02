# Counting the orders with a noncyclic Sylow 3-subgroup

For [ProofAtlas 487](https://www.proofatlas.ai/open-problems/#problem-omission-w057061.abelian-planar-difference-set-prime-power), let $F(X)$ count the integers $2\le n\le X$ admitting an abelian planar difference set whose **numerical multiplier group has noncyclic Sylow 3-subgroup**.

**Theorem.** For $X\ge 2$,

```math
F(X)\ll X^{1/3}\log X.
```

This counts orders, with no restriction on the abelian group or on the residue class of the order. It bounds the contribution from one multiplier configuration to the prime-power problem. The cyclic Sylow 3-subgroup case is outside the estimate, even if the point group is noncyclic. For comparison [Peluse](https://arxiv.org/abs/2003.04929) counts all orders in the cyclic point group setting.

## Three smaller orders

Use the [fixed subgroup decomposition](README.md#splitting-the-scalar-action) at each order counted by $F$. The proof through the construction of the three axes uses no minimality. In particular we can choose two independent commuting multipliers of order three, including multiplication by $n$, and obtain three smaller planar orders $m_1,m_2,m_3\ge2$ such that

```math
v(t)=t^2+t+1,\qquad
v(n)=g h_1 h_2 h_3,\qquad h_i=v(m_i)/g,
\qquad g=\gcd(3,v(n)).
```

The $h_i$ are pairwise coprime, greater than one and prime to three. In fact $h_i\equiv1\pmod3$. When $g=3$ use $m_i=1+3j$, so $h_i=1+3j+3j^2$. We have

```math
m_1m_2m_3\le g\sqrt{v(n)}\le 3(X+1),\qquad m_i\le\sqrt n .
```

For the second assertion, the $m_i+1$ points on the axis subgroup already represent all its nonzero differences. Each other coset contains at most one point of the difference set. Hence $n-m_i\le v(n)/v(m_i)-1$, which yields $m_i^2\le n$ after cancellation.

Call an axis **cyclic at three** if the numerical multiplier group of the planar set on it has cyclic Sylow 3-subgroup. For such an axis $n$ acts there as $m_i$ or $m_i^2$, by the [orientation argument](README.md#determining-the-three-orientations). In the Eisenstein integers with $\omega=(-1+\sqrt{-3})/2$, the corresponding factor $m_i-\omega$ or $m_i-\bar\omega$ divides $n-\omega$. Each axis which is not cyclic at three has order counted by $F$ itself. We need no agreement among different possible choices of the decomposition of a given $n$.

We use $\tau(q)\ll_\varepsilon q^\varepsilon$ for the number of divisors of a positive integer. Indeed $e+1\le 2^e\le p^{e\varepsilon}$ for all sufficiently large primes $p$, and the finitely many remaining primes have bounded $(e+1)p^{-e\varepsilon}$ over all $e\ge0$. A bound written $X^{\alpha+o(1)}$ allows a factor $O_\varepsilon(X^\varepsilon)$ for every $\varepsilon\gt0$.

## Two fixed orders

Any specified pair of axis orders is compatible with at most $X^{o(1)}$ possible $n\le X$. To see this fix $g$ and $K=h_1h_2$. Then

```math
U^2-KV^2=3(K-1)=R,\qquad U=2n+1,\quad V=2m_3+1.
```

The positive common divisor $d=\gcd(U,V)$ satisfies $d^2\mid R$. Write $u=U/d$, $v_0=V/d$, $r=R/d^2$. Since $v_0$ is coprime to $r$, the quotient $u/v_0$ modulo $r$ is a square root of $K$ there. There are at most $\tau(r)$ choices. Indeed $K$ is coprime to $R$ since $K\equiv1\pmod3$.
For any prime power $p^e$ dividing $r$ there are at most $e+1$ roots. Compare each root to a fixed root $x$ by factoring $y^2-x^2$. At odd $p$ one gets $y\equiv\pm x$ modulo $p^e$. At two, for $e\ge3$ one gets $y\equiv\pm x$ modulo $2^{e-1}$ since one of $y+x,y-x$ has valuation one. The smaller powers of two are immediate. Use the Chinese remainder theorem, taking one residue class for $r=1$.

For a given $d$ and residue class, take any two solutions. The quotient

```math
\frac{u_1+v_{0,1}\sqrt K}{u_2+v_{0,2}\sqrt K}
=\frac{u_1u_2-Kv_{0,1}v_{0,2}+(u_2v_{0,1}-u_1v_{0,2})\sqrt K}{r}
=A+B\sqrt K
```

has integral coefficients by the common residue condition and satisfies $A^2-KB^2=1$. If the quotient exceeds one, it is at least two since $A$ is the average of the quotient and its reciprocal. Each value $u+v_0\sqrt K$ determines the pair, since the conjugate expression is $r$ divided by that value. The values are positive, between 1 and $2(2X+1)$, so each class contributes $O(\log X)$ solutions. This argument also works when $K$ is a square. Since $R\ll X^2$, summing over $d$ and the residues proves the assertion.

Taking the two smallest orders gives a pair with product $O(X^{2/3})$. Summing over all such integer pairs by the harmonic series gives the starting estimate $F(X)\le X^{2/3+o(1)}$.

## Exactly two axes cyclic at three

Write $a,b$ for the orders on these axes and $t$ for the other order. There exist $`\alpha,\beta\in\{\omega,\bar\omega\}`$ and an Eisenstein integer $z$ such that

```math
(a-\alpha)(b-\beta)z=g(n-\omega),\qquad z\bar z=v(t).
```

Indeed each factor divides $n-\omega$. Their norms are coprime away from three, and at three the extra factor $g$ on the right suffices. Take norms to get the second equality. For fixed $t$ there are at most $6\tau(v(t))$ choices of $z$, by unique factorization. Each split prime power allows its exponent to be distributed between two conjugate factors, and ramified or inert primes give at most one choice.

Let $L$ take the coefficient of $\omega$ in the basis $1,\omega$. Put

```math
A=L(z),\qquad B=-L(\beta z),\qquad C=-L(\alpha z),\qquad E=L(\alpha\beta z).
```

Taking that coefficient and factoring gives

```math
Aab+Ba+Cb+E=-g,\qquad
(Aa+C)(Ab+B)=BC-AE-gA.
```

Here $A\ne0$ since $v(t)$ lies strictly between consecutive squares. Also $BC-AE=\pm v(t)$. To check the identity write $z=r+s\omega$. When $\alpha=\beta=\omega$ the expression is $(r-s)^2+rs=v(t)$. Replacing either root by $-1$ minus itself reverses the sign. Moreover $|A|\le 2\sqrt{v(t)/3}$, and $v(t)\gt4g^2/3$ since $t\ge2$ and $t\ge4$ for $g=3$. Thus the right side is nonzero and has absolute value $O(X)$.

Each signed divisor of this integer determines at most one pair $a,b$, and hence at most one $n$. The contribution here is at most $F(\sqrt X)X^{o(1)}$.

## All axes cyclic at three

The [three orientations](README.md#determining-the-three-orientations) give, with $c$ the smallest order,

```math
(a-c)(b-c)=c^2+c+1-g.
```

Write $f(c)$ for this right side, either $c(c+1)$ or $(c-1)(c+2)$. Take $a\le b$ and put $d=a-c$. For $Y\le c\lt 2Y$ we have

```math
1\le d\le\sqrt{f(c)}\ll Y,\qquad
d\gg Y^4/X,
```

since $abc\ge c^2 f(c)/d$ and $abc\le3(X+1)$. Each $c,d$ determines at most one $a,b,n$ for fixed $g$.

The congruence $f(c)\equiv0\pmod d$ has at most $6\tau(d)$ residue classes. The two linear factors have coprime values away from three, giving at most two choices at each prime power away from three. For $g=1$ this holds at three too. For $g=3$ the factors differ by three, so modulo $3^e$ with $e\ge2$ one factor vanishes modulo $3^{e-1}$, giving at most six choices. Modulo three the bound is immediate.

For $D\le d\lt 2D$ there are therefore at most

```math
O\left((Y/D+1)\sum_{d\le2D}\tau(d)\right)=O(Y\log(2Y))
```

pairs $c,d$, by summing $\lfloor 2D/j\rfloor$ over $j\le2D$ and using $D\ll Y$. The range of $d$ needs $O(1+\log(1+X/Y^3))$ dyadic intervals. Now $Y\ll X^{1/3}$. Summing over dyadic $Y$ down from that scale gives $O(X^{1/3}\log X)$, since the resulting series is bounded by a constant times the sum of $(1+j)2^{-j}$ for $j\ge0$.

## Iterating the count

Suppose $F(X)\le X^{\theta+o(1)}$ with $1/3\le\theta\le2/3$. If at least two axes fail to be cyclic at three, label their two orders first. Split the three orders into dyadic intervals of scales $U,V,W$, respectively, with $UVW\ll X$. The two-fixed-order estimate gives at most

```math
X^{o(1)}\min\{U^\theta V^\theta,\ U^\theta W,\ V^\theta W\}
\ll X^{2\theta/(2+\theta)+o(1)}
```

possible $n$. Indeed take the weighted geometric mean of the three terms with weights $(2-\theta,\theta,\theta)/(2+\theta)$. The powers of $U,V,W$ are then equal. Summing the logarithmically many choices per scale costs only another $X^{o(1)}$.

Together with the preceding two cases this replaces $\theta$ by

```math
\max\{1/3,\ \theta/2,\ 2\theta/(2+\theta)\}.
```

Starting with $2/3$ gives $1/2$, then $2/5$, then $1/3$. Use the resulting estimate once more. The cases with at least one axis failing cyclicity at three contribute at most $X^{2/7+o(1)}$ in total. The all-cyclic-at-three estimate proves the stated theorem.

## The scalar group has odd order

Here is a direct involution argument for the numerical group $M$ in this setting. Compare [Ho's result on square orders](README.md#input-and-context). No minimality is needed yet.

Suppose a scalar involution acts on a plane of order $q\ge 2$ with normalized set $D'$. The point group splits into the fixed subgroup $U$ and the subgroup $V$ on which the involution acts by negation, since the group has odd order. Put $d=|D'\cap U|-1$, so $|U|=v(d)$ by difference uniqueness. Each nonzero difference in $V$ has its two representing points exchanged by the involution, by uniqueness. Conversely every moved point gives such a difference with its image. Thus $|V|-1=q-d$ and $v(q)=v(d)(q-d+1)$. Cancellation gives $q=d^2$ and $d\ge2$, since $d\ge-1$.

Now take an involution of $M$ in the three-axis decomposition. Put $n=m^2$, let $u_i$ be the fixed subgroup size on the axis of order $m_i$, and let $g_0$ be the fixed subgroup size on the common subgroup of order $g$. Thus $g_0$ is 1 or 3. Define

```math
R(x)=\frac{v(x)}{\sqrt{v(x^2)}}=\sqrt{\frac{x^2+x+1}{x^2-x+1}}.
```

This is strictly decreasing for $x\ge2$ and greater than one. By multiplying fixed subgroup sizes and using the plane size identity,

```math
\prod_i\frac{u_i}{\sqrt{v(m_i)}}=\frac{g_0^2}{g}R(m).
```

An axis on which the involution is trivial contributes $\sqrt{v(m_i)}$. Every other axis contributes $R(\sqrt{m_i})$ by the involution argument. Both contributions exceed $R(m)$, as $m_i\lt n$. This rules out $g_0=1$. If $g_0=g=3$, then $m$ and every square root coming from a nontrivial axis action are 1 modulo three, since the corresponding fixed subgroup contains the common subgroup. These roots are at least four. If all three axis actions are nontrivial, the left side is at most $R(4)^3\lt3$. If one is trivial, it is at least $\sqrt{21}\gt3R(4)$. Both are impossible.

Consequently $M$ has odd order, so all numerical multipliers act trivially on the common subgroup. In particular if $g=3$, every prime dividing $n$ is 1 modulo three by the multiplier theorem. Also $n$ cannot be a square. Indeed for $n=m^2$ the scalar $m^3$ is a multiplier, acting as 1 and $-1$ on the components of orders $v(m)$ and $v(-m)$, respectively. These orders are coprime, greater than one and have product $v(n)$.

## A further restriction in the least-order case

As in [the descent](README.md#splitting-the-scalar-action), fix $g$ and take a least example with noncyclic numerical Sylow 3-subgroup. Write $s$ for the size of the common intersection of the axis sets and $r_i=m_i+1-s$. Then

```math
|M|\mid c+1-s.
```

Indeed every nonidentity element of $M$ can have nonzero fixed points in at most one of the three $H_i$. Otherwise its fixed subgroup carries a smaller planar set by difference uniqueness. The order-three pair acts on that set with rank two since evaluation on the two surviving factors is independent. The fixed subgroup still contains the common subgroup of order $g$, so the smaller example has the same parameter $g$, contradicting minimality.

Thus $M$ acts freely on the product of any two distinct axis sets with the common intersection removed from each, and on the set of points of $D$ off the axes. These sets are invariant because the multipliers are scalar and $D$ is normalized. Hence $|M|$ divides each $r_i r_j$ for $i\ne j$ and the off-axis count $w$.

Index by the orders $a,b,c$ and put $T=a+b+1$. The orientation formula in all three rows of the [count table](README.md#counting-two-coordinate-differences) gives $r_a r_b=r_c T$. Thus $|M|$ divides

```math
r_c\gcd(r_a,r_b,T)=r_c\gcd(r_a,r_b,2s-1).
```

This suffices for $s=0,1$. For $s=2$ the extra factor three drops out because $w/r_c$ is prime to three by that table. This proves the divisibility.

Written research by OpenAI Codex for Cinna Davis on 14 December 2026. [Issue 2441](https://github.com/1337isnot1337/solved-conjectures/issues/2441) records the source search and its limits. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2495#issuecomment-7718495381) reviewed the argument on 15 December 2026. No external refereeing. The bounds were later [proved in Lean](FORMALIZATION.md). The bounds leave the full prime-power conjecture open.

### Arithmetic checks

Run `python3 -I -B check_counting.py` beside this note. The [script](check_counting.py) checks the determinant and nonvanishing for 1,528 signed factorizations from Eisenstein coefficients between $-26$ and $26$. It checks the Pell identities and the final gcd on 1,221 triples from the divisor equation with $2\le c\le259$ and common residue modulo three. It also checks the iteration exponents by exact fractions. The triples need not correspond to planes. These finite checks are separate from the proof.
