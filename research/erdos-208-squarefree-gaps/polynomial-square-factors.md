# Height bound for polynomial constructions of squarefree gaps

**Scope:** Partial result on a construction route for [Erdős #208](https://www.erdosproblems.com/208). Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Suppose a polynomial $F(T)$ with integer coefficients is used to produce a run of $H$ non-squarefree integers at $F(t)+1,\ldots,F(t)+H$. A variable square divisor at offset $i$ can be imposed identically by requiring $(b_iT-a_i)^2$ to divide $F(T)+i$, with $\gcd(a_i,b_i)=1$ and $b_i>0$. A finite pattern can always be imposed this way. However, imposing a positive proportion of the offsets forces coefficient height exponential in $H^2$. The same lower bound then applies to the size of at least one output in any collection of more distinct integer inputs than the degree.

## Cubic divisibility between critical values

For $F\in\mathbb Z[T]$ and rational critical points $r,s$, suppose $F(r),F(s)$ are integers. At any prime $p$ for which $r,s$ are $p$-integral, the following holds whenever $r\ne s$:

```math
v_p\bigl(2(F(s)-F(r))\bigr)\ge3v_p(s-r).
```

In fact the polynomial

```math
2(F(Y)-F(X))-(Y-X)(F'(X)+F'(Y))
```

is divisible by $(Y-X)^3$ in $\mathbb Z[X,Y]$. Expanding $F(X+U)$ by the binomial theorem shows that the coefficients of degrees zero, one and two in $U=Y-X$ vanish. Substitution of the critical points gives the inequality. In particular, among distinct integer critical values in an interval of length $H$, the number arising from integer critical points is at most $\lfloor(2H)^{1/3}\rfloor+1$. Two points producing different values have integer distance at most $(2H)^{1/3}$.

## Rational critical points and leading coefficient

Take $m$ distinct integer offsets in an interval of length $H$, with a rational critical point $a_i/b_i$ in lowest terms for each offset. Write $d=\deg F$, and let $A$ be its leading coefficient. The critical points are distinct, and the product of their primitive linear factors divides $F'$ over the integers by Gauss's lemma. Therefore

```math
\prod_{i=1}^m b_i\ \,\bigm|\, dA.
```

For every prime $p\le m$ with $p^3>2H$, at most $p$ of the $m$ points have $p\nmid b_i$. Indeed, two of those points with the same reduction modulo $p$ would have distinct critical values differing by a nonzero integer of absolute value at most $H$, but the cubic divisibility would force $p^3$ to divide twice that difference. Thus at least $m-p$ denominators are divisible by $p$, independently for every such prime. It follows that

```math
\log |dA| \ge
\sum_{(2H)^{1/3}\lt p\le m}(m-p)\log p
= (1/2+o(1))m^2
\qquad(m\gg H).
```

Here $m\gg H$ means $m\ge cH$ for a fixed $c>0$. The exact inequality holds for any $m$. For the asymptotic, the omitted small primes contribute at most $O(mH^{1/3})=o(m^2)$, and the prime number theorem gives $\sum_{p\le m}(m-p)\log p\sim m^2/2$ by partial summation. In a squarefree-gap construction where prime squares of size at most $BH$ provide the fixed witnesses and the rational linear factors supply the rest, the [uniform small-prime sieve bound](crt-difference-colouring.md#application-to-squarefree-gaps) forces $m\ge(6/\pi^2-o(1))H$.

If $t_0<\cdots<t_d$ are distinct integers with $|F(t_i)|\le X$, Lagrange interpolation yields

```math
|A|\le X\sum_{i=0}^d\frac1{i!(d-i)!}=X\frac{2^d}{d!}.
```

Indeed, each denominator is the product of differences between distinct integer inputs and hence is at least $i!(d-i)!$ in absolute value. Combining the bounds shows that a polynomial with $m\gg H$ of these critical values can have at most $d$ integer inputs producing outputs with $|F(t)|\le\exp(o(H^2))$. The factor $d!/(2^d d)$ is bounded below by an absolute positive constant for all $d\ge1$. This does not exclude one early output for each $H$.


## Quadratic and cubic critical factors

Let $F\in\mathbb Z[T]$ be nonconstant of degree $d$, and suppose $G_i^2\mid F+c_i$ for $m$ distinct integer offsets $c_i$ in an interval of length $H$. Here $G_i$ is a positive-degree primitive irreducible integer polynomial. Put $`A_i=\mathop{\mathrm{lc}}(G_i)`$ and $`D_i=\mathop{\mathrm{disc}}(G_i)`$, with $D_i=1$ in degree one.

Fix an odd prime $p$ with $p^3>H$. For each $i$ with $p\nmid A_iD_i$, reduce $G_i$ modulo $p$ and choose one monic irreducible factor $\phi_i$ of the reduction. The $\phi_i$ are distinct. Indeed, suppose $\phi_i=\phi_j=\phi$ and take any monic lift $\Phi$ of $\phi$. In the ring

```math
R=(\mathbb Z/p^3\mathbb Z)[T]/(\Phi)
```

the class of $T$ modulo $p$ is a common simple root. Each root lifts separately to a root $r$ of $G_i$ and a root $s$ of $G_j$ in $R$. At each lifting step the derivative is a unit modulo $p$, so one solves a linear equation over the residue field. Now $F(r)=-c_i$, $F(s)=-c_j$, and $F'(r)=F'(s)=0$. Since $r\equiv s\pmod{pR}$, the cubic identity gives $2(c_i-c_j)=0$ in $R$. Division by two is valid and the constants inject in $R$ because $\Phi$ is monic. Thus $p^3\mid c_i-c_j$, which is impossible.

Write $N_s(p)$ for the number of monic irreducible polynomials over $\mathbb F_p$ of degrees one through $s$. If every $G_i$ has degree at most $s$, then at least $m-N_s(p)$ of the $A_iD_i$ are divisible by $p$. Also, if $M(G)$ denotes Mahler measure, the root product for the discriminant gives

```math
|A_i D_i|\le 2^{s(s-1)}M(G_i)^{2s-1}.
```

Indeed, each root difference is at most twice the product of the two root absolute values truncated below at one. The distinct $G_i$ divide $F'$ over the integers by Gauss's lemma. Mahler measure is multiplicative, and an integer polynomial has measure at least one. Jensen's formula and the mean-square coefficient identity give $`M(F')\le\|F'\|_2\le d^{3/2}\|F\|_\infty`$, where the norms are on coefficients. Consequently for every finite set $\mathcal P$ of odd primes exceeding $H^{1/3}$,

```math
(2s-1)\log(d^{3/2}\|F\|_\infty)+ms(s-1)\log 2
\ \ge\ \sum_{p\in\mathcal P}\bigl(m-N_s(p)\bigr)\log p .
```

For $s=2$ and $m\asymp H$, take the primes through $\sqrt{2m}$. The exact value $N_2(p)=(p^2+p)/2$ and the prime number theorem give

```math
\log(d^{3/2}\|F\|_\infty)
   \ge (2\sqrt{2}/9-o(1))m^{3/2}.
```

In detail, partial summation gives $m\sqrt{2m}-(2m)^{3/2}/6+o(m^{3/2})$ for the sum. The excluded primes up to $H^{1/3}$ and the linear term in $N_2$ contribute $o(m^{3/2})$. This argument also applies to a positive proportion of quadratic or linear factors among factors of arbitrary degree by keeping only that subfamily. For example, if $d\le(3-\delta)m$ for a fixed $\delta>0$, at least $\delta m/2$ of the distinct factors have degree at most two, since $\sum_i\deg G_i\le d-1$.

For $s=3$ take the primes through $(3m)^{1/3}$. Now $N_3(p)=p^3/3+p^2/2+p/6$, so for $\beta=m/H$ bounded away from $1/3$ on the upper side the right hand side is

```math
H^{4/3}\int_1^{(3\beta)^{1/3}}(\beta-u^3/3)\,du+o(H^{4/3}).
```

The integral is positive. This gives $`\log(d^{3/2}\|F\|_\infty)\gg H^{4/3}`$, in particular if the cubics and lower-degree factors supply all the offsets remaining after the small-square sieve.

Both bounds apply to every integer translate of $F$. If $F$ takes values of absolute value at most $X$ on $d+1$ consecutive integer inputs, translate the first to zero and write the Newton expansion. The Newton coefficients are at most $2^jX$ at index $j$, and the sum of the absolute monomial coefficients of $\binom{T}{j}$ is one, as seen by evaluation at $T=-1$. Thus the translated coefficient height is at most $(2^{d+1}-1)X$. For $d=O(H)$, each bound rules out such a block of small inputs in the range $X=\exp(O(H\log H))$. A single early output and factors of unrestricted degree are outside this obstruction.

The [extension-ring diagnostic](check_algebraic_critical_factors.py) tests simple-root lifting, the exact cubic valuation, and the small-degree irreducible-polynomial counts with finite arithmetic.

## Existence without a height bound

Take distinct positive indices $i=1,\ldots,m$, and let $D=\mathop{\mathrm{lcm}}(1,\ldots,m)$. Set $L_i(T)=DiT-1$. The ideals generated by the $L_i$ in $\mathbb Z[T]$ are pairwise comaximal. Modulo $L_i$, the coefficient ring is $\mathbb Z[1/(Di)]$ and $L_j$ evaluates to $(j-i)/i$, a unit because all prime factors of $|j-i|$ and $i$ divide $D$. Their squares are still pairwise comaximal, so the Chinese remainder theorem for rings gives $F$ with $F\equiv-c_i\pmod{L_i^2}$ for any given integer offsets $c_i$. Adding an integer multiple of $\prod_i L_i^2$ makes the leading coefficient positive if needed. For all sufficiently large positive integers $t$ each $F(t)+c_i$ is positive and divisible by a square of absolute value greater than one. This gives polynomial families for every finite pattern. The height lower bound shows that a fixed family cannot supply more than its degree's worth of outputs in the much smaller range $\exp(O(H\log H))$.

## Integer-valued polynomials of degree below twice the number of offsets

Let $F\in\mathbb Q[T]$ be integer-valued at every integer, with $m$ distinct integer critical values in an interval of length $H$, each arising at a rational critical point. Suppose $m\ge cH$ and $d=\deg F\le(2-\delta)m$ for fixed $c,\delta>0$. The leading coefficient $A$ then still satisfies

```math
\log\lvert A\rvert\ge (\delta^2/8-o(1))m^2.
```

Indeed $d! F$ is an integer polynomial, by the Newton expansion in the integer-valued basis $\binom{T}{j}$ for $0\le j\le d$. Also $d\ge m+1$ because $F'$ has $m$ distinct roots. For primes $d/2\lt p\le m$ and large $m$, one has $v_p(d!)=1$ and $p^2>H$. If two critical points are $p$-integral and have the same reduction modulo $p$, the cubic divisibility applied to $d!F$ forces their original critical values to differ by a nonzero multiple of $p^2$. That is impossible for values at distance at most $H$. Thus at least $m-p$ denominators are divisible by each such prime. Gauss's lemma for the derivative of $d!F$ now gives
```math
\log\lvert d\,d! A\rvert
\ge \sum_{d/2\lt p\le m}(m-p)\log p
= \tfrac12(m-d/2)^2+o(m^2).
```
The estimate follows by partial summation from the prime number theorem, uniformly for the indicated range of $d/m$. Removing $`\log(d\,d!)=O(m\log m)`$ proves the claimed bound. Interpolation again limits the number of inputs with outputs in the first-moment range to at most $d$.

## Realizing one specified CRT representative

Suppose primes $p_i$ are distinct and all lie in a dyadic interval $[P,2P)$. Fix integer offsets $c_i$. An integer $n$ is a CRT representative for $n\equiv-c_i\pmod{p_i^2}$ for all $i$ if and only if there is an integer polynomial $F$ with $F(0)=n$ and $(DT-p_i)^2\mid F(T)+c_i$ for all $i$, where $D$ is the least common multiple of the positive differences between the $p_i$ (take $D=1$ for a single prime).

The forward construction uses that no $p_i$ divides $D$, since each nonzero difference between primes has absolute value less than $P$. Put $L_i=DT-p_i$. The quotient by $L_i$ is $\mathbb Z[1/D]$: a Bézout identity between $D$ and $p_i$ makes $D$ a unit in the quotient, in which $T=p_i/D$. The image of $L_j$ is $p_i-p_j$, also a unit. Thus the ideals generated by $L_i^2$ are pairwise comaximal, and some integer polynomial $F_0$ satisfies the required square congruences. Its constant term $F_0(0)$ satisfies the same prime-square CRT conditions as $n$, by direct evaluation. Adding
```math
\frac{n-F_0(0)}{\prod_i p_i^2}\prod_i L_i(T)^2
```
preserves the congruences and makes the constant term $n$. Conversely, evaluating at zero immediately gives the prime-square congruences.

Consequently, rational critical interpolation at these variable factors already accommodates every single CRT representative, and the extra freedom in the polynomial does not locate an early one. Higher-degree square factors and the unrestricted squarefree-gap conjecture remain open.

The [diagnostic](check_polynomial.py) checks the cubic valuation identity, square divisors and prescribed constant term with exact rational and integer arithmetic.

## Rational interpolation on a consecutive grid

Rational functions allow many rational critical points with prescribed integer critical values without the polynomial leading coefficient obstruction. A natural way to construct one is to prescribe integer values on $0,\ldots,m-1$, let $V$ be the polynomial of degree at most $m-1$ interpolating those values, and set

```math
U(x)=\prod_{i=0}^{m-1}(x-i),\qquad R(x)=V(x)-\frac{U(x)}{U'(x)}V'(x).
```

The rational function $R$ has $R(i)=V(i)$ and $R'(i)=0$, since $U/U'$ vanishes and has derivative one at $i$. For an integer $t$ outside the grid, take any distinct primes $p>m$ each dividing some $t-i$, and write $P$ for their product. If $R(t)$ is an integer, each such $p$ gives $p^{2v_p(t-i)}\mid R(t)-V(i)$, and

```math
P\mid V(t)-R(t).
```

For the square divisibility, $V$ is integer-valued by the Newton binomial expansion, with coefficient denominators dividing $(m-1)!$. The prime $p$ divides exactly one $t-i$, so $U'(t)$ is a unit modulo $p$. The numerator of $R(x)-V(i)$ has a double root at $i$ and has $p$-integral coefficients. Evaluation proves the divisibility. For the second assertion write $g=\gcd(U(t),U'(t))$. The reduced numerator of $U(t)/U'(t)$ is divisible by $P$. Multiplying by $V'(t)$ cannot cancel these primes, since the derivative's denominator is prime to $P$. The resulting difference is an integer. In particular, if $|R(t)|+|V(t)|<P$, then $R(t)=V(t)$ and $V'(t)=0$. A nonzero rational correction cannot produce a small integer output in this size range.

There is also a restriction on the input when the rational correction is nonzero. Suppose $m\asymp H$, $|V(i)|\le H$ on the grid, and $D=\deg V\le(1-\eta)m$ for some fixed $\eta>0$. Then every integral value $R(t)$ off the grid with $V'(t)\ne0$ has $|t|=O_\eta(m)$. To prove this, put $g=\gcd(U(t),U'(t))$. For each prime $p$, at most one $t-i$ has valuation exceeding $\log m/\log p$. If the greatest valuation among the factors is unique, the corresponding term of $U'(t)=\sum_i\prod_{j\ne i}(t-j)$ has strictly smaller valuation than all the others, so that greatest valuation is removed from the gcd. If it is tied, every valuation is at most $\log m/\log p$. Thus

```math
\log g\le\sum_{p^j\le m}\log p\,\#\{0\le i\lt m:p^j\mid t-i\}\le \log(m!)+O(m).
```

The bound $`\#\{i\}\le\lfloor m/p^j\rfloor+1`$ in fact gives $g\mid m!\mathop{\mathrm{lcm}}(1,\ldots,m)$, and the Chebyshev bound over prime powers gives the logarithmic estimate. Reflect the grid if necessary and take $t\ge2m$, since smaller absolute inputs already satisfy the bound. The terms of $U'(t)$ have the same sign and $|U'(t)|\ge m(t/2)^{m-1}$. The denominator of $V'(t)$ divides $Q_D=\mathop{\mathrm{lcm}}(1,\ldots,D)$. Indeed, differentiate the polynomial identity for the coefficient of $z^j$ in $(1+z)^x$, giving the coefficient of $(1+z)^x\log(1+z)$ for the derivative of $\binom{x}{j}$. At integer $t$ each shifted binomial coefficient is integral.

The Newton coefficients of $V$ satisfy $|\Delta^j V(0)|\le 2^j H$. For $t\ge2m$, the derivative of $\binom{t}{j}$ is at most $j\binom{t}{j}/(t-m)$. Summing the Newton terms and using $Q_D=\exp(O(D))$ gives $|Q_D V'(t)|\le H\exp(O(m)) D t^{D-1}/D!$. Since $V(t)-R(t)$ is integral, the reduced denominator $U'(t)/g$ divides $Q_D V'(t)$, a nonzero integer. Therefore

```math
t^{m-D}\le \exp(O(m))\frac{m!}{D!}\le\exp(O(m))m^{m-D},
```

which proves $t=O_\eta(m)$. The primes above $m$ among the divisors of the $t-i$ are then at most $O_\eta(m/\log m)$ in number. In particular, the direct construction $V(x)=-x$ cannot furnish a positive proportion of the needed distinct large primes by this mechanism. The cases of a stationary interpolating polynomial or a degree approaching $m$ remain outside this bound.

If $D\le(m-1)/3$, the bounded integer data on the grid force $D\le1$ for large $H$. For a nonconstant $V$, let $s=\lfloor(m-1)/D\rfloor$. The highest finite difference of step $s$ equals $s^D\Delta_1^D V(0)$, a nonzero integer multiple of $s^D$. Its absolute value is at most $2^DH$ since all the inputs are on the grid. With $s\ge3$, this first gives $D=O(\log H)$, then $s\gg H/\log H$. Now $(s/2)^D\le H$ precludes $D\ge2$. Thus a stationary point in this degree range is possible only for a constant interpolant, which supplies a single critical value.

The same [diagnostic](check_polynomial.py) checks the exact gcd divisor bound, derivative denominator, and prime-square witnesses for this rational construction.
