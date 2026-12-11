# Sharp divisor bounds for extremal sets closed under common division

## The result

In the [all-length problem of Erdős and Graham](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=33), let $f(x)$ be the maximum size of a subset of the positive integers up to $x$ avoiding

```math
 \frac1a=\frac1{b_1}+\cdots+\frac1{b_k},\qquad k\ge 2,
```

where all denominators are distinct members of the subset. [Della Pietra](https://github.com/donalddellapietra/erdos-301-proof/blob/789c6f045dbc81da3811031247d186a7128dafce/README.md#what-this-settles-and-what-it-does-not) asks whether the infimum of finite divisor bounds gives the true density. We show that it gives both the upper limit and the density outside a small exceptional set. In particular, no uniform asymptotic upper coefficient can beat that infimum.

**Theorem.** Let an admissibility condition on finite sets of positive integers allow the empty set and be preserved by taking subsets and dividing all members by a common positive divisor. Write $f(x)$ for the largest size of an admissible set in $[1,x]$. Let $C$ be the infimum over positive integers $M$ of the finite divisor bounds $B_M$ defined in (1). Then

```math
 \limsup_{n\to\infty}\frac{f(n)}{n}=C,\qquad
 \lim_{N\to\infty}\frac1{\log N}\sum_{n\le N}\frac{|f(n)/n-C|}{n}=0 .
```

There is an explicit nonincreasing function $B(x)$ tending to $C$, computed at each $x$ from finite optimizations, such that

```math
 \sum_{n\ge2}\frac{|f(n)/n-B(n)|}{n\log n}\ll 1 .
```

The implied constant is absolute. Hence $`\sum_{n\ge2}(C-f(n)/n)_+/(n\log n)`$ is finite, where $`r_+=\max(r,0)`$. For each $`\varepsilon\gt0`$, the sum of $`1/(n\log n)`$ over all $`n\ge2`$ with $`|f(n)/n-C|\ge\varepsilon`$ is finite.

The reciprocal condition satisfies both hypotheses since multiplying all reciprocals by the same number preserves equality. The theorem applies equally to avoiding all integer dilates of any collection of finite patterns. The ordinary limit need not exist in this generality. Indeed, taking singleton patterns forbids the multiples of a set of integers, and sets of multiples can lack natural density. See the [source notes](prior-art.md). For the reciprocal problem the ordinary limit remains unresolved here.

Sections 1–3 give a short proof of the upper limit and logarithmic mean. Sections 4–6 prove the stronger summability statement.

## 1. The finite bounds

Write $`g_M^*(t)`$ for the maximum admissible size among divisors of $M$ up to $t$. All counts vanish below 1. For any such maximum $g$ write $`\Delta g(a)=g(a)-g(a-1)`$. These differences are zero or one by heredity. Define

```math
 D_M=\prod_{p^e\parallel M}\frac{1-p^{-1}}{1-p^{-e-1}},
 \qquad B_M=D_M\sum_{a\mid M}\frac{\Delta g_M^*(a)}a .
 \tag{1}
```

Write each integer uniquely as $ba$ with $`a\mid M`$ and $`v_p(b)`$ a multiple of $e+1$ for each exact prime power $`p^e\parallel M`$. This is division with remainder on exponents. The possible bases $b$ have natural density $D_M$. Indeed, a finite specification of valuations has density the product of the individual factors $`(1-1/p)p^{-v_p(b)}`$ by the Chinese remainder theorem. Omitting valuations at least $K$ costs at most $`\sum_{p\mid M}p^{-K}`$ in upper density, so geometric summation gives the product.

For each fixed base, divide the part of an admissible set lying over it by $b$. The size is at most $`g_M^*(x/b)`$. Summing and expanding the differences gives

```math
 f(x)\le\sum_b g_M^*(x/b)
       =\sum_{a\mid M}\Delta g_M^*(a)\,\#\{b\le x/a\}
       =(B_M+o(1))x ,
```

with $b$ restricted to possible bases. This proves $`\limsup f(x)/x\le C`$.

## 2. Comparing two cutoffs

For $`y\ge1`$ let $S_y$ consist of integers with all prime factors at most $y$ and $R_y$ of those with all prime factors greater than $y$. Both include 1. Put

```math
 d_y=\prod_{p\le y}(1-1/p),\qquad
 g_y(t)=\max\{|A|:A\subseteq S_y\cap[1,t],\ A\text{ admissible}\}.
```

Split off the $R_y$ part of each integer. As before,

```math
 f(x)\le F_y(x):=\sum_{b\in R_y}g_y(x/b),\qquad
 \lim_{x\to\infty}\frac{F_y(x)}x
 =c_y:=d_y\int_1^\infty g_y(t)\frac{dt}{t^2}
 =d_y\sum_{a\in S_y}\frac{\Delta g_y(a)}a .
 \tag{2}
```

Indeed $R_y$ has density $d_y$ by periodicity. In the expansion by differences the normalized term for $a$ is bounded by $1/a$, summable on $S_y$ with sum $`1/d_y`$. Integrating the steps gives the integral identity. For fixed $y$ take $`M=(\prod_{p\le y}p)^k`$. Then $`D_M\to d_y`$ and the differences on each fixed initial interval eventually coincide with those in (2). The same summable bound shows $`B_M\to c_y`$, hence $`C\le\inf_y c_y`$.

For $`1\le y\le z`$, splitting only the primes between the two cutoffs gives

```math
 W_{y,z}(t):=\sum_{b\in R_y\cap S_z}g_y(t/b)\ \ge\ g_z(t).
```

Integrate this nonnegative difference using $`\sum_{b\in R_y\cap S_z}1/b=d_y/d_z`$. For $`t\le z`$ we have $`W_{y,z}(t)=F_y(t)`$ and $`g_z(t)=f(t)`$. Consequently

```math
 c_y-c_z
 =d_z\int_1^\infty (W_{y,z}(t)-g_z(t))\frac{dt}{t^2}
 \ \ge\ d_z\int_1^z (F_y(t)-f(t))\frac{dt}{t^2}.
 \tag{3}
```

## 3. The logarithmic mean

We use $`d_z^{-1}\ll\log z`$ for $`z\ge2`$. From the prime factorization of $`\lfloor z\rfloor!`$ and $`\lfloor z/p\rfloor\ge z/(2p)`$ we have $`\sum_{p\le z}(\log p)/p\le2\log z`$. Changing exponent 1 to $`s=1+1/\log z`$ in the reciprocal product changes its logarithm by at most

```math
 \sum_{p\le z}\frac{1-p^{1-s}}{p-1}\le4 .
```

The product at $s$ is at most $`\sum_{n\ge1}n^{-s}\le1+\log z`$, as required.

By (3) the $c_y$ decrease to a limit $`c\ge C`$. For fixed $y$, (2) gives logarithmic mean zero for $`|F_y(t)/t-c_y|`$. By the triangle inequality, (3) and the product bound,

```math
 \limsup_{z\to\infty}\frac1{\log z}
 \int_1^z |f(t)/t-c|\frac{dt}t \ll c_y-c .
```

Let $y$ tend to infinity. The mean tends to zero, so $`\limsup f(x)/x\ge c`$. Section 1 forces equality throughout. On $`[n,n+1)`$, $`f(t)=f(n)`$ and $`|f(t)/t-f(n)/n|\le1/n`$. The difference between the integral and the corresponding harmonic sum is bounded, giving both claims.

## 4. Introducing one prime at a time

For a prime $p$ the notation $p-1$ on a cutoff means that $p$ has yet to be included. Define

```math
 h_p(t)=\sum_{j\ge0}g_{p-1}(t/p^j)-g_p(t),\qquad
 H_p(u)=e^{-u}h_p(e^u).
```

By (3), $`h_p\ge0`$, it vanishes below $p$, and

```math
 d_p\int_{\log p}^\infty H_p(u)\,du=c_{p-1}-c_p.
 \tag{4}
```

Throughout the proof $d_p$ means the entire product over primes up to $p$. Separating the powers of $p$ from $R_{p-1}$ shows that $`F_{p-1}(x)-F_p(x)=\sum_{b\in R_p}h_p(x/b)`$. At the first cutoff $`F_1(x)=c_1\lfloor x\rfloor`$, with $c_1$ equal to zero or one. At cutoff $x$ we have $`F_x(x)=f(x)`$. Telescoping at $`x=e^X`$ gives

```math
 \frac{f(e^X)}{e^X}
 = c_1 e^{-X}\lfloor e^X\rfloor
   -\sum_p\sum_{b\in R_p}\frac{H_p(X-\log b)}b .
 \tag{5}
```

The comparison function replaces the discrete sums over $b$ by integration at density $d_p$,

```math
 B(e^X)=c_1-\sum_{p\le e^X}d_p\int_{\log p}^X H_p(u)\,du .
 \tag{6}
```

For any fixed argument only finitely many step functions $h_p$ on bounded intervals are needed. In the original $t$ variable their weight is $`dt/t^2`$, so (6) is rational at integer arguments. By (4) and monotone convergence $`B(x)\downarrow C`$.

We need a uniform estimate for substituting an integral for the rough multiples of a single point $u$. For $`X\ge2`$ put

```math
 K_p(X,u)=X\sum_{\substack{b\in R_p\\ X-u\le\log b\le X+1/X-u}}\frac1b .
```

**Lemma.** For all $`u\ge\lambda:=\log p`$,

```math
 \int_2^\infty |K_p(X,u)-d_p\mathbf{1}_{X\ge u}|\,\frac{dX}X \ll d_p .
 \tag{7}
```

### The shorter range

First suppose $`X\le 2u+100\lambda`$.

The comparison term costs at most $`d_p\log(102)`$. For a fixed $b$, write $`s=u+\log b`$. In the sum we need $`X\le s\le X+1/X`$. Hence $`X\ge s/2`$ and the possible $X$ have total length at most $2/s$. After cancellation of the factor $X$ in $K_p$ the cost is at most

```math
 \frac2u\sum_{\substack{b\in R_p\\ b\le T}}\frac1b
 \ \le\ \frac{2d_p}{u d_T}\ \ll\ d_p,
 \qquad T=\exp(u+100\lambda+1).
```

Here we bounded the sum by the Euler product over primes in $`(p,T]`$ and used Section 3.

## 5. The remaining range in (7)

Now $`X\gt 2u+100\lambda`$. Put $`Y=X-u`$ and $`L=e^Y`$, so $`Y\ge X/2`$ and $`Y\gt100\lambda`$. We prove that the number of members of $R_p$ in $`[L,Le^{1/X}]`$, an interval of length $w$, is

```math
 d_p w\big(1+O(e^{-A})\big)+O(L^{1/2}),
 \qquad A=\lfloor Y/(12\lambda)\rfloor .
 \tag{8}
```

Here is the elementary sieve argument, included for uniformity in both parameters. Group the primes $`q\le p`$ by

```math
 P_j=\{q:p^{2^{-j-1}}\lt q\le p^{2^{-j}}\},
 \quad j=0,1,\ldots .
```

Use only nonempty groups. In each group $`\sum 1/q\le4`$ by the logarithmically weighted prime estimate in Section 3 at $`z=p^{2^{-j}}`$. Thus $`v_j=\prod_{q\in P_j}(1-1/q)\ge e^{-8}`$.

For an integer in the interval, let $m_j$ count its distinct prime divisors in $P_j$. Write

```math
 r_j=2(A+j),\qquad
 U_j=\sum_{k=0}^{r_j}(-1)^k\binom{m_j}k,\qquad
 E_j=\binom{m_j}{r_j+1}.
```

The alternating binomial identity gives $`0\le U_j-\mathbf{1}_{m_j=0}\le E_j`$. Indeed for $`m_j\ge1`$ the sum is $`\binom{m_j-1}{r_j}`$. Telescoping products yields

```math
 \prod_j U_j-\sum_j E_j\prod_{i\ne j}U_i
 \ \le\ \mathbf{1}_{b\in R_p}\ \le\ \prod_j U_j ,
```

where $b$ denotes the integer being tested. Expanding either bound gives divisibility indicators for squarefree moduli at most

```math
 p^{1+\sum_{j\ge0} r_j 2^{-j}}
 =p^{4A+5}\le L^{1/2}.
```

Each modulus occurs at most once in each bound. In a correction term exactly one group exceeds its cap, identifying that term uniquely. Thus summing over the interval and replacing each count of multiples of $d$ by $w/d$ costs $`O(L^{1/2})`$ in total.

After replacement and division by $w$ the sums equal expectations in the model where primes independently divide with probabilities $1/q$. There $`\mathbb E E_j\le 4^{r_j+1}/(r_j+1)!`$, by expanding the binomial coefficient. Therefore $`\sum_j\mathbb E E_j/v_j\ll e^{-A}`$ by factorial decay. By independence across groups and $`v_j\le\mathbb E U_j\le v_j+\mathbb E E_j`$, the two bounds differ from $`\prod v_j=d_p`$ by $`O(d_p e^{-A})`$. This proves (8).

Since $`1/b`$ in the interval lies between $`e^{-1/X}/L`$ and $`1/L`$, (8) implies

```math
 |K_p(X,u)-d_p|
 \ll d_p(X^{-1}+e^{-X/(24\lambda)})+X e^{-X/4}.
```

Upon integration against $`dX/X`$ the first two terms cost $`O(d_p)`$ since $`X\gt100\lambda`$. The last costs $`O(e^{-25\lambda})=O(d_p)`$, using even $`d_p\ge1/p`$. This proves the lemma.

## 6. Summing the errors

Put $`Q(X)=f(e^X)e^{-X}`$. Between $X$ and $`X+1/X`$, for $`X\ge2`$, this function changes by $`O(1/X)`$ since $f$ has jumps of at most one at integers and $`f(x)\le x`$. Thus replacing $Q(X)$ by its average over that interval costs a bounded amount in absolute integral against $`dX/X`$. The floor in the first term of (5) contributes only $`O(e^{-X})`$ to the error there.

For each prime the average of its subtracted term in (5) is exactly

```math
 \int_{\log p}^\infty H_p(u) K_p(X,u)\,du
```

by translation of the integration variable. The matching term in (6) has kernel $`d_p\mathbf{1}_{X\ge u}`$. The triangle inequality, Tonelli's theorem for the resulting nonnegative integrands, (7) and (4) now give

```math
 \int_2^\infty |Q(X)-B(e^X)|\frac{dX}X
 \ll 1+\sum_p d_p\int_{\log p}^\infty H_p(u)\,du
 =1+c_1-C\le 2 .
```

Change variables to $`x=e^X`$. On $`[n,n+1)`$ the ratio $`f(x)/x`$ differs from $`f(n)/n`$ by at most $1/n$ and $B(x)$ differs from $B(n)$ by at most $`B(n)-B(n+1)`$. These errors are summable with weight $`1/(n\log n)`$, the latter by telescoping. Since the integral of $`dx/(x\log x)`$ on that unit interval is comparable to the weight, this proves the asserted series bound. Finally $`B(n)\ge C`$ bounds the negative deviation, and the upper limit already proved excludes all sufficiently large positive deviations of any fixed size.
