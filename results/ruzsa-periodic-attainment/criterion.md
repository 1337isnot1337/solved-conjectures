# A Fourier criterion for attainment

In [Problem 2.8, p. 390](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7248.pdf#page=6), Ruzsa asks when a supremum over periodic sets is a maximum. We give a necessary and sufficient condition on a sequence of real numbers computed from the equation. The sequence comes from unconstrained maximization on cubes. Its limit measures the least Fourier norm of an optimizer, with value infinity if there is no optimizer. The same calculations give two-sided approximations to the supremum with guaranteed error.

The criterion involves **boundedness of an infinite sequence**. We give no terminating decision algorithm for that property and no general formula for the answer in terms of divisibility conditions. The [explicit formula](README.md) for $`x+y=kz`$ is stronger in these respects for that family.

## Statement

Let $`G_m=\mathbb Z/m\mathbb Z`$ and consider

```math
 a_1x_1+\cdots+a_t x_t=b\quad\text{in }G_m.
 \tag{A}
```

All coefficients and the right side are integers. Inputs may coincide. Call a set free if it contains no solution, and write $\rho$ for the supremum of free densities over all $m\ge2$. First apply the [elementary reductions and short cases](short-equations.md). They preserve the value and the answer about attainment or settle both outright. In what follows

```math
 t\ge3,\qquad a_i\ne0,\qquad \gcd(a_1,\ldots,a_t)=1,\qquad A=\max_i |a_i|.
```

For $`f:G_m\to[0,1]`$ define

```math
 \begin{aligned}
 \mu f&=\frac1m\sum_x f(x),&
 T(f)&=\frac1{m^{t-1}}\sum_{a\cdot x=b} f(x_1)\cdots f(x_t),
 \\ \widehat f(\xi)&=\frac1m\sum_x f(x)e^{-2\pi i\xi x},&
 W(f)&=\sum_{\xi\in (1/m)\mathbb Z/\mathbb Z}|\widehat f(\xi)|.
 \end{aligned}
```

Thus $T$ is the expectation over a uniform solution. Primitivity makes the map $`x\mapsto a\cdot x`$ surjective. We use normalized norms on the group and counting measure on frequencies. For $P,h\ge0$ put

```math
 F_m(P,h)=\max_{f\in[0,1]^{G_m}}\{\mu f-P T(f)-hW(f)\}.
```

For each $n\ge2$, use $\varepsilon=n^{-2}$.

From [removal](removal.md) take $`P_n=P(\varepsilon)`$. From [finite modeling](modeling.md) take $`M_n=M(P_n,\varepsilon)`$. Both integers are prescribed by the input, without any extremal values.

Compute

```math
 U_n=F_{M_n}(P_n,0),\qquad
 D_n=n\left(U_n-F_{M_n}(P_n,1/n)\right).
```

Each maximum is a real algebraic number. The roots of unity are algebraic and the absolute values can be included as nonnegative square roots. Quantifier elimination over real closed fields suffices. One can also compute the maxima to arbitrary precision by a finite grid, as explained below.

**Theorem A.** $`|U_n-\rho|\le n^{-2}`$. In fact $G_{M_n}$ has a free set of density at least $`\rho-2n^{-2}`$.

There is a finite attaining modulus **if and only if** $`(D_n)`$ is bounded. More precisely,

```math
 \lim_{n\to\infty}D_n
  =\min\{W(1_B):B\subset G_m\text{ free},\ |B|/m=\rho,\ m\ge2\},
 \tag{B}
```

with the empty minimum interpreted as $+\infty$. When the minimum is finite it is attained.

In the case of nonattainment **every** sequence of weights with $`T(f_j)\to0`$ and $`\mu f_j\to\rho`$ satisfies $`W(f_j)\to\infty`$.

There is also a convex formulation. Define

```math
 F(P,h)=\sup_{m\ge2} F_m(P,h),\qquad V(h)=\lim_{P\to\infty}F(P,h).
```

Then $V(0)=\rho$ and the right side of (B) equals $`-V'_+(0)`$. In particular, the condition is local Lipschitz continuity of $V$ at zero.

[Theorem B](bounded-period.md) gives a complementary exact finite search at any fixed bound on the number of signed residue classes representing the indicator. Together with the quantitative idempotent theorem this bounds an attaining period in terms of the equation and a bound for the limit in (B).

## The two estimates used

[Removal](removal.md) gives, uniformly in $m$,

```math
 T(f)\le1/P(\varepsilon)
 \quad\Longrightarrow\quad
 \exists\ B\text{ free with }\mu(1_{G_m\setminus B}f)\le\varepsilon.
 \tag{C}
```

In particular, $\mu f\le\rho+\varepsilon$. A maximizer for any of the finite programs has objective at least zero by testing zero. Thus $`T(f)\le1/P`$ for $P\gt0$. Testing free indicators for the reverse inequality after taking the supremum gives

```math
 \rho\le F(P(\varepsilon),0)\le\rho+\varepsilon.
```

[Modeling](modeling.md) gives, simultaneously for every $h\ge0$,

```math
 F(P,h)-\varepsilon\le F_{M(P,\varepsilon)}(P,h)\le F(P,h).
 \tag{D}
```

These prove the assertion about $U_n$. Applying (C) to a maximizer for $U_n$ proves the assertion about a free set in that same group.

We will use the elementary estimate

```math
 |T(f)-T(g)|\le tA\|f-g\|_1\qquad (0\le f,g\le1).
 \tag{E}
```

Indeed each coordinate of a uniform solution has point masses at most $A/m$. After fixing it and all but one other coordinate, at most $A$ choices remain. Telescope the products. This argument works already for $t\ge2$. For a grid computation of $F_m$, an error of $r$ in sup norm costs at most $`(1+Pt+hm)r`$ in the objective, directly from the definitions. For example, errors at most $n^{-3}$ in each maximum change $D_n$ by at most $2n^{-2}$.

## Rounding bounded Fourier norms

**Lemma.** Suppose that along a sequence of finite cyclic groups we have weights $`0\le f_j\le1`$, with $`T(f_j)\to0`$, $`\mu f_j\to\rho`$ and $`W(f_j)\le C`$. There is a finite optimizer with norm at most $`\liminf_j W(f_j)`$.

**Proof.** Take a subsequence tending to the lower limit of the norms, increasing $C$ to at least one if necessary. First,

```math
 \mu\min(f_j,1-f_j)\longrightarrow0.
 \tag{F}
```

For fixed $\varepsilon$, take $B_j$ as in (C) once $j$ is large. Then $`\|f_j-1_{B_j}\|_1\le\rho-\mu f_j+2\varepsilon`$. Let $\varepsilon$ decrease to zero.

List the moduli of the Fourier coefficients in decreasing order as $`c_{j,1},c_{j,2},\ldots`$, padding with zeros. Pass to a diagonal subsequence so $`c_{j,i}\to c_i`$ for every $i$. Since $`\sum_i c_i\le C`$, fix $r$ with $`\sum_{i\gt r}c_i\lt1/32`$. Let $g_j$ be the real part of the Fourier sum of the first $r$ terms, including the corresponding characters. We claim

```math
 \mathbb P(|f_j-g_j|\gt1/8)\longrightarrow0.
 \tag{G}
```

For each fixed $R\gt r$ the terms from $r+1$ to $R$ have total modulus at most $1/16$ for all sufficiently large $j$. The remaining sum has squared $L^2$ norm at most $`C^2/(R+1)`$ by Parseval and $`c_{j,R+1}\le C/(R+1)`$. Apply Chebyshev and then let $R$ grow. This order of the limits allows a fixed $r$ in (G).

Let $H_j$ consist of the shifts $u$ for which each of these first $r$ frequencies satisfies $`\|\xi u\|_{\mathbb R/\mathbb Z}\le1/K`$, with $K=\lceil100C\rceil$. This set has density at least $K^{-r}$. Indeed, partition the torus of frequency values into $K^r$ boxes and subtract one point in a most populated box from the others, including itself. For $u\in H_j$,

```math
 |g_j(x+u)-g_j(x)|\le 2\pi C/K\lt1/12.
```

For all sufficiently large $j$ the range of $g_j$ misses $[1/3,2/3]$. Otherwise on a whole translate of $H_j$ its values would be in $[1/4,3/4]$, contradicting (F) and (G). Hence $`B'_j=\{g_j\gt1/2\}`$ is invariant under $H_j$ and therefore under the subgroup generated by $H_j$. Its index is at most $K^r$. Also $`\|f_j-1_{B'_j}\|_1\to0`$ by (F) and (G). For instance, off the exceptional set in (G) the rounding agrees with rounding $f_j$ at $1/2$.

Pass to a subsequence with one fixed index $q$ and one fixed subset $B$ of $G_q$ giving these sets by pullback. Its density is $\rho$. The reduction of a uniform solution to $G_q$ is uniform on solutions there. Indeed, a Bézout vector for the coefficients allows any solution to be lifted by adding multiples of $q$ and the fibers have equal size. Thus $T(1_B)=0$ by (E), so $B$ is free. For each frequency of $G_q$ the coefficient of $f_j$ at its pullback differs from that of $1_B$ by at most the $L^1$ error. Summing over these $q$ frequencies gives the claimed norm bound. If $q=1$, lift to $G_2$. This proves the lemma.

## The limit and its slope

Write $w$ for the infimum on the right of (B). If it is finite the lemma applied to a minimizing sequence makes it a minimum. For $h\ge0$ the functions $F(P,h)$ are convex and nonincreasing in $h$, between zero and one, and nonincreasing in $P$. Their limit is convex and nonincreasing and has $V(0)=\rho$ by (C). Put $`s=-V'_+(0)\in[0,\infty]`$. Testing any optimal indicator gives $s\le w$.

By (D),

```math
 0\le D_n\le n(\rho-V(1/n))+2/n.
```

If $\liminf D_n$ is finite, choose a subsequence tending to it, and on that subsequence choose maximizers $f_n$ for the second program in $D_n$. They satisfy

```math
 W(f_n)\le D_n,\qquad
 T(f_n)\le 1/P_n,\qquad
 U_n-D_n/n\le\mu f_n\le\rho+n^{-2}.
```

The first inequality uses the same weight in the first program. Since $P_n\to\infty$, the lemma gives $`w\le\liminf D_n`$. This inequality also holds when the lower limit is infinite. We obtain

```math
 w\le\liminf D_n\le\limsup D_n\le s\le w,
```

which proves all the limit assertions. The final assertion of Theorem A follows directly from the lemma by taking a bounded subsequence if there is one.

## Several forbidden equations

The same conclusions hold when the set must avoid each of a nonempty finite list of primitive equations, each involving at least three nonzero coefficients. Here each equation is forbidden on its own. Use the sum of the separate $T$ values and the common free density supremum. To verify this, let the number of equations be $s$. Take the largest of the $s$ penalties at tolerance $\varepsilon/s$. Intersect the sets from the $s$ removal applications, losing at most $\varepsilon$ in total. In the model at tolerance $\varepsilon/s$ use the largest arity, coefficient bound, absolute right side and sum of absolute Bézout coefficients in the list. The same smoothing and the same rational replacements then control every count separately. This proves (C) and (D) for the modified programs. The rounding lemma uses (E) for each equation, and all further arguments are unchanged.

See the [source comparison](criterion-sources.md) and [check record](criterion-checks.md) for the scope of the result and its verification.
