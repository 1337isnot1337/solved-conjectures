# Ramified prime divisibility in the three Pell equations

**Partial theorem for Erdős #364.** Each odd prime in the squarefree part of one term of a hypothetical powerful triple imposes divisibility conditions in two distinct quadratic fields. Their combined failure at the fundamental units is bounded by a product of three explicit Pell indices. At primes at least five the valuations in the two fields agree after adding the valuations of their respective indices.

The one-field reduction for the outer pair and the divisibility of its index go back to Sentance, Walker, and Mollin–Walsh. Yüksel Sayim treats them in Part I, Lemmas I.1.1–I.1.3 and Theorem I.7.1. We use the same calculation simultaneously at all three pairs. See the [source and claim record](worker-26-sources.md).

## Three Pell units

The squarefree part of a positive integer is the product of its primes of odd valuation. Fix any positive integer $n$ divisible by four. Write the three neighbors as

```math
n-1=a u^2,\qquad n=b v^2,\qquad n+1=c w^2,
```

where $a,b,c$ are squarefree and $u,v,w$ are positive. The three integers are pairwise coprime. Consequently so are their squarefree parts. At most one is $1$, since two distinct positive squares cannot differ by one or two. The three integers $d=ab,ac,bc$ are therefore distinct squarefree numbers greater than one.

For each $d$, let $\epsilon_d=x_d+y_d\sqrt d$ be the least norm-one unit greater than one in $\mathbb Z[\sqrt d]$ with positive coefficients. There are unique positive indices satisfying

```math
\begin{aligned}
\epsilon_{ab}^{k_{ab}}&=2n-1+2uv\sqrt{ab},
\\ \epsilon_{ac}^{k_{ac}}&=n+uw\sqrt{ac},
\\ \epsilon_{bc}^{k_{bc}}&=2n+1+2vw\sqrt{bc}.
\end{aligned}
```

Indeed, the norm in each line is one since the differences of the squared rational parts and $d$ times the squared irrational coefficients are respectively $(2n-1)^2-4n(n-1)$, $n^2-(n-1)(n+1)$ and $(2n+1)^2-4n(n+1)$. The assertion follows from the elementary Pell unit theorem. We use the integer Pell order throughout.

## A local calculation

Write $Y_d(k)$ for the coefficient of $\sqrt d$ in $\epsilon_d^k$. For an odd prime $p$ dividing $d$,

```math
Y_d(k)\equiv k x_d^{k-1} y_d\pmod p.
```

This is the binomial expansion, since all but the linear term have a factor $d$. Also $x_d$ is a unit modulo $p$. Thus $p$ divides $Y_d(k)$ exactly when it divides $k y_d$.

For $p\ge5$ dividing $d$ we have the stronger equality

```math
v_p(Y_d(k))=v_p(k)+v_p(y_d).
```

The term with $2j+1$ factors of $y_d\sqrt d$, for $j\ge1$ and $2j+1\le k$, has valuation at least

```math
v_p(k)-v_p(2j+1)+(2j+1)v_p(y_d)+j.
```

This follows by multiplying the binomial coefficient by $2j+1$ and using $v_p(d)=1$. Since $5^j>2j+1$, we have $v_p(2j+1)\lt j$. The linear term has strictly lower valuation than every other term. The restriction at three matters. For $d=15$, $\epsilon_d=4+\sqrt{15}$ has $Y_d(3)=63$.

## Coupling and an index bound

Write $D=abc$. For any odd prime $p$ dividing $D$, let $t$ be the unique term among $n-1,n,n+1$ divisible by $p$. Let $d,e$ be the two pair kernels containing $p$. Both displayed coefficients at these kernels have valuation $(v_p(t)-1)/2$, by coprimality and oddness of $p$. In particular, for $p\ge5$,

```math
v_p(y_d)+v_p(k_d)=v_p(y_e)+v_p(k_e)=\frac{v_p(t)-1}{2}.
```

For each odd $p$ dividing $D$ set $s_p$ equal to the number of its two kernels for which $p$ does not divide the fundamental coefficient $y_d$. If all three terms are powerful, then

```math
\prod_{p\mid D,\ p\text{ odd}}p^{s_p}\ \mid\ k_{ab} k_{ac} k_{bc},
\qquad
k_{ab} k_{ac} k_{bc}
\lt \frac{\log(4n-2)\log(2n)\log(4n+2)}
{\log\epsilon_{ab}\log\epsilon_{ac}\log\epsilon_{bc}}.
```

For the divisibility, a powerful term with odd valuation at $p$ has valuation at least three. Its square-root coefficient is divisible by $p$ in both pairs. The congruence forces $p$ into each index whose fundamental coefficient misses it. Multiply over all odd primes. For the upper bound each Pell unit $X+\sqrt{X^2-1}$ is strictly less than $2X$. Take logs in the three identities.

In particular, any $p\mid D$ exceeding $\log(4n+2)/\log(2+\sqrt3)$ divides the fundamental coefficients in **both** of its fields. The denominator here is valid since every least positive integer Pell unit has rational part at least two. Large $p$ cannot be supplied by either index.

There is an exact first-order test even at three. Given $4\mid n$, the three terms are all powerful if and only if every odd prime $p\mid D$ divides $k_d y_d$ in one of its two kernels, equivalently in both. This follows from the congruence and the equality of the two observed coefficient valuations. Primes with positive even valuation already occur at least twice, and the valuation at two is covered by $4\mid n$.

## Coprimality gives an obstruction at every middle prime

In fact $\gcd(k_{ab},k_{bc})=1$ for **every** $n$ considered above. If some $g\ge2$ divided both, the rational parts of the two adjacent-pair units would be $T_g(h)$ and $T_g(j)$, for integers $j>h\ge2$, where $T_g$ is the Chebyshev polynomial of the first kind. These rational parts differ by exactly two. But for $z=\cosh s\ge2$,

```math
T'_g(z)=g\frac{\sinh(gs)}{\sinh s}\ge g^2\ge4.
```

The inequality follows by integrating $\cosh(gs)\ge\cosh s$ or by the power series for $\sinh$. Hence two distinct such values differ by at least four.

Consequently, if the triple is powerful, every odd prime dividing $b$ divides at least one of $y_{ab},y_{bc}$, regardless of its size. More precisely, for every $p\ge5$ dividing $b$, even without assuming the triple powerful,

```math
\max\{v_p(y_{ab}),v_p(y_{bc})\}=\frac{v_p(n)-1}{2},\qquad
|v_p(y_{ab})-v_p(y_{bc})|=v_p(k_{ab}k_{bc}).
```

Indeed at least one of the two index valuations is zero, and the two local valuation sums are equal. For $p=3$ the mod-three calculation alone shows that a middle valuation of at least three forces divisibility of a fundamental coefficient. Thus supplying a missing middle prime through both indices is impossible.

## What remains

The theorem imposes a simultaneous condition even when the middle term is not a perfect power. Neither the product inequality nor the local equalities prohibit a prime from dividing both fundamental coefficients. A full proof would also have to handle triples whose squarefree parts involve only primes below the stated threshold. The [exact arithmetic check](check_simultaneous_pell.py) tests the local formulas on ordinary integers, including instances where the triple fails. The formulas above are proved independently of that check.
