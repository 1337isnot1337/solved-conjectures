# A counterexample must be a universal Hilbert sequence

Erdős worker 15, December 1, 2026. Assume the original hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243). If infinitely many of the denominators $a_n$ belong to the image of **any one fixed nonlinear polynomial** in $\mathbb Z[X]$ evaluated at integers, then the sequence is eventually Sylvester. The polynomial and its inputs need have no relation to the preceding denominator.

More generally, let $T\subset\mathbb Q$ be thin. Here this means a subset of a finite set together with finitely many images $\phi(X(\mathbb Q))$, where $X$ is a smooth projective geometrically integral curve over $\mathbb Q$ and $\phi:X\to\mathbb P^1$ has degree at least two. On a non-Sylvester orbit there is $c_T>0$ such that, for all sufficiently large $n$,

```math
 |a_n-m|>2^{c_T n}\qquad\text{for every }m\in T\cap\mathbb Z .
```

In particular, for each polynomial irreducible in $\mathbb Q(t)[Y]$, specialization at $t=a_n$ leaves it irreducible over $\mathbb Q$ at every sufficiently late index. This is the *universal Hilbert sequence* property. Conversely an eventual Sylvester sequence belongs eventually to the thin image of $X^2-X+1$, and the generically irreducible $Y^2-Y+1-t$ specializes reducibly there. Thus, under the original hypotheses, failure of the universal Hilbert sequence property is equivalent to eventual Sylvester behavior. The full conjecture would rule out the universal Hilbert alternative. [Dèbes and Zannier, Universal Hilbert subsets](https://pro.univ-lille.fr/fileadmin/user_upload/pages_pros/pierre_debes/A23-DebesZannier1UnivH.pdf)

## An integral value and a moving quadratic equation

Write $b=b_{n-1}$ for the last critical value in the exact quadratic update for $a_n$. The [critical-value theorem](recovering-the-critical-value.md) gives three facts. The rational height $H(b)$ satisfies $\log H(b)=o(n)$. The squarefree representative $d$ of the positive rational $a_n-b$ satisfies $\log d=o(n)$. On a non-Sylvester orbit, the reduced denominator of $b$ tends to infinity. Write $b=A/B$ in lowest terms with $B>0$. There is then an integer $y$ with $B^2(a_n-b)=dy^2$: the left side is an integer with squarefree part $d$.

Fix one cover $\phi$. Integral values $m=\phi(P)$ arise from a set of points $P$ integral outside a fixed finite set of primes on the affine curve obtained by removing the poles of $\phi$. Indeed this curve is finite over the affine $m$-line; its coordinate ring has finitely many generators integral over $\mathbb Q[m]$. Clear the fixed coefficient denominators of their monic equations. At integer values of $m$ these generators then take values integral outside those primes. By Siegel's theorem there are only finitely many such points if the genus is positive or there are at least three geometric poles. A fixed finite set of values has the required separation since $\log a_n\sim\kappa2^n$. Curves of genus zero contributing rational points are isomorphic to $\mathbb P^1$ over $\mathbb Q$. [Siegel's theorem in the integral-points setting](https://doi.org/10.1007/s00209-022-03030-7)

With one pole, use a rational coordinate $x$ taking that pole to infinity. Then $m=P(x)$ for a fixed polynomial $P\in\mathbb Q[X]$ of degree $D=\deg\phi$. With two poles, pass to a fixed field $K$ of degree at most two splitting them, and use a coordinate $x$ taking the poles to zero and infinity. Then $m=P(x)$ for a fixed Laurent polynomial over $K$ with nonzero terms of lowest and highest exponents $-l,M$, where $l,M\ge1$ and $l+M=D$. In the one-pole case put $K=\mathbb Q,l=0,M=D$.

In both cases $x$ is integral outside a fixed finite set $S$ of places of $K$, including the infinite places. In fact enlarge $S$ so that the coefficients of $P$ are $S$-integral and its leading coefficient is an $S$-unit. For $l>0$ also make its lowest coefficient an $S$-unit. The equation $x^l(P(x)-m)=0$ gives a monic integral equation after division by the leading coefficient, and the reversed equation does the same for $1/x$ when $l>0$. Thus the two-pole case includes integral values obtained from units in quadratic fields.

## Excluding the integer values of the cover

Write $k=a_n-m\in\mathbb Z$. We can assume $|k|\le a_n/2$ since larger shifts already satisfy the estimate. The value $b-k$ differs, uniformly in $k$ for large $n$, from every finite critical value of the fixed map $P$. Indeed it is rational and its denominator is that of $b$, whereas the rational members of the finite critical-value set have bounded denominators. Let $2u$ be the smallest even integer at least $l$. The polynomial

```math
 f(X)=B^2 X^{2u}\big(P(X)-b+k\big)\in\mathcal O_{K,S}[X]
```

has $D$ simple roots from the fiber over $b-k$. When $l>0$ these are nonzero and there is also a simple zero at zero if $l$ is odd. When $l=0$ there is no extra factor. Thus its degree $r$ is $D$ or $D+1$ and all its roots are simple. At the specified point,

```math
 f(x)=d(x^u y)^2 .
```

Except in the one-pole quadratic case, $r\ge3$: for a degree-two map with two poles we have $l=M=1$ and $r=3$. Apply Theorem 2.1(i), equation (2.8), of Bérczes et al. to this equation over the fixed $K,S$. It gives, with $h$ the absolute logarithmic height and $H$ the coefficient height,

```math
 h(x)\ll_{K,S,r} H(f)^{50[K:\mathbb Q]r^4}N_S(d)^{16r^3}.
```

The coefficient estimate is $H(f)\ll_P H(b)^2(1+|k|)$, by the local height inequalities or by writing $B^2(b-k)=AB-B^2 k$. The positive rational integer $d$ has $N_S(d)\le d^{[K:\mathbb Q]}$. Also $h(P(x))\le D h(x)+O_P(1)$ by homogenizing the fixed map. Thus $h(x)\gg_P\log a_n$ since $|m|\ge a_n/2$. Taking logarithms to base two gives

```math
 n\le 50[K:\mathbb Q]r^4\log_2(1+|k|)+o(n).
```

The error is uniform in $k$. [Bérczes, Bugeaud, Győry, Mello, Ostafe and Sha, explicit bound for integral points](https://arxiv.org/pdf/2310.09704#page=4)

For the remaining quadratic polynomial, write $P(x)=L(x-x_0)^2+z_0$ over $\mathbb Q$, with $L\ne0$. If $x=x_0$ the value $m$ is fixed. Otherwise $a_n-(k+z_0)$ has the fixed absolute square class of $L$. Its rational center $z=k+z_0$ differs from $b$ for all late $n$ by the same denominator argument. The [unique-center estimate](recovering-the-critical-value.md) gives $n-o(n)\le12800\log_2(1+|k|)+O_P(1)$. Taking the minimum of positive constants valid for the finitely many covers proves the separation.

For completeness, the reducible specializations of a given irreducible polynomial of degree at least two lie in a thin set. Away from finitely many bad specializations, a proper rational factor selects a Galois-invariant subset of the distinct roots. The covers parametrizing subsets of any fixed nontrivial size are finite, and each connected component has degree at least two by generic transitivity on the roots. Components that are not geometrically integral contribute no smooth rational points. Applying the separation at $k=0$ proves the specialization assertion.
