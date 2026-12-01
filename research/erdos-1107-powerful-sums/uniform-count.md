# Uniform multiplicities and positive representations in intervals

**Partial theorem.** For each $r\ge3$ choose one diagonal form $F$ with positive $r$-full coefficients in $s=r+1$ variables as below. For all $q\ge1$ and all integers $a$, the number $R_q(a)$ of solutions in $(\mathbb Z/q\mathbb Z)^s$ to $F(\mathbf x)\equiv a\pmod q$ satisfies

```math
R_q(a)\ge c_r q^{s-1}, \qquad c_r>0.
```

The constant works even when $a=0$ and $q$ has arbitrarily many prime factors. For all $r\ge4$ take the [fixed form constructed here](local-form.md). For $r=3$ take the sum of four pure cubes.

### Multiplication of local factors

At a prime $p$ dividing the degree or any coefficient, put $e=v_p(r)$ and $h_0=2e+1$. For each $p$-adic target the local construction gives a solution at which one partial derivative has valuation exactly $e$. For the cubic at $p=3$, every residue modulo 9 is a sum of four entries in $`\{0,1,-1\}`$ with a nonzero entry: use signed representatives from $-4$ through 4 and use $1-1$ for zero. Cubing on the 3-adic principal units has image $1+9\mathbb Z_3$, so the chosen unit coordinate can correct the error. For the cubic at $p\ne3$, the Cauchy–Davenport argument of the local construction applies.

For $h\ge h_0$, keep the other $s-1$ coordinates in their prescribed classes modulo $p^{h_0}$ but let them vary independently modulo $p^h$. Hensel's lemma in the distinguished coordinate gives a lift for each choice, since the error is divisible by $p^{2e+1}$. The count divided by $p^{h(s-1)}$ is at least $p^{-h_0(s-1)}$. For $h<h_0$ a single solution already gives this bound. This argument handles any finite list of primes, uniformly in the target.

At a prime dividing neither degree nor coefficients, let $N_p(a)$ count all solutions modulo $p$. Every solution except the zero vector has a unit derivative. Each such solution has exactly $p^{(s-1)(h-1)}$ lifts to the prescribed target modulo $p^h$. It suffices to bound $(N_p(a)-1)/p^{s-1}$ from below.

For $r\ge4$, the complete sums in the [local proof](local-form.md) give

```math
\frac{N_p(a)-1}{p^{s-1}}\ge 1-(r-1)^s p^{1-s/2}-p^{1-s}.
```

Here $s\ge5$, so the deficits are summable over primes. Use Hensel's finite-prime bound wherever the right side is below $1/2$.

For four cubes one needs a separate estimate. Write $S(t)=\sum_x\exp(2\pi i t x^3/p)$, the sum over the prime field, and $p\ne3$. At $a=0$ the equation can be written as equality of two sums of two cubes, since cubing is odd. If $f(y)$ counts pairs with sum of cubes $y$, then $N_p(0)=\sum_y f(y)^2\ge p^3$ by Cauchy–Schwarz.

For $a\ne0$ the value $S(t)$ is constant on each multiplicative coset of the nonzero cubes. There are $d=\gcd(3,p-1)$ cosets. The sum of $\exp(-2\pi i ta/p)$ over any such coset has absolute value at most $(1+(d-1)\sqrt p)/d$ by multiplicative characters. Additive orthogonality and $|S(t)|\le2\sqrt p$ for $t\ne0$ therefore give

```math
|N_p(a)-p^3|
\le 16p(1+2\sqrt p).
```

After division by $p^3$ the error is $O(p^{-3/2})$, uniformly for every nonzero target modulo $p$. Combined with the lower bound at zero, this is a summable uniform deficit. The Chinese remainder theorem multiplies prime-power counts. A product of the finite positive lower bounds and the remaining factors with summable deficits is positive, proving the theorem.

### Counting actual positive tuples

Write $F(\mathbf x)=\sum c_i x_i^r$. Define the positive-orthant volume

```math
V_r=\frac{\Gamma(1+1/r)^s}{\Gamma(1+s/r)}
       \prod_{i=1}^s c_i^{-1/r}.
```

Changing variables $y_i=c_i x_i^r$ gives this volume below $F=1$ by the simplex beta integral. Let $T(X,H;q,a)$ be the number of positive integer tuples with $X<F(\mathbf x)\le X+H$ and $F(\mathbf x)\equiv a\pmod q$. Uniformly for $1\le q\le X^{1/r}$ and $0<H\le X$,

```math
T(X,H;q,a)=\frac{R_q(a)}{q^s}
\left[V_r\big((X+H)^{s/r}-X^{s/r}\big)
       +O_r\big(q X^{(s-1)/r}\big)\right].
```

Indeed, partition the positive orthant into half-open boxes with side $q$, starting at zero. Each box contains exactly one positive lattice point from each fixed vector residue class. The norm $(\sum c_i|x_i|^r)^{1/r}$ changes by at most $q(\sum c_i)^{1/r}$ across a box. The inner and outer parallel norm balls therefore bound the volume counted by that residue class, with boundary error $O_r(qX^{(s-1)/r})$ before dividing by $q^s$. Subtract the two counts and sum over vector residue classes.

In particular, if $K_r q X^{1-1/r}\le H\le X$ for a sufficiently large constant $K_r$, then

```math
T(X,H;q,a)\gg_r \frac{H X^{1/r}}q .
```

This supplies positive tuples in specified intervals and progressions, with multiplicity. At $H=1$ the error exceeds the main term. A count for each target still requires control of how the tuples are distributed inside these intervals.
