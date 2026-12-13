# Balanced prime partitions and the diameter of admissible tuples

[Erdős 467](https://www.erdosproblems.com/467) · [Erdős 1204](https://www.erdosproblems.com/1204) · [Issue #1119](https://github.com/1337isnot1337/solved-conjectures/issues/1119)

For two disjoint prime covers there is a tradeoff between **missing** points at one scale and **packing** points avoiding residue classes at a smaller scale. Here every assigned residue is arbitrary. We impose conditions on the prime partition.

Call a finite set of integers admissible if it omits a class modulo every prime. Write $D(h)$ for the largest size of such a set in $[1,h]$, and $A(k)$ for the least diameter of an admissible set of size $k$. Put

```math
 K=\limsup_{h\to\infty}\frac{D(h)\log h}{h},
 \qquad b=2\sqrt{e^\gamma/\pi},\qquad
 J=\log(1+\sqrt2).
```

Here $\gamma$ is Euler's constant. The prediction $A(k)\sim k\log k$ is equivalent to $K=1$. Indeed $D(h)\ge(1+o(1))h/\log h$ by taking the primes in $(2h/\log h,h]$, and $A(k)\le h-1$ precisely when $D(h)\ge k$.

## The tradeoff

For each large integer $X$, partition the primes up to $X$ into $R,B$. Write $T=\log X$ and for either colour $C$ put

```math
 V_C(y)=\prod_{p\le y,\ p\in C}(1-1/p).
```

Assume along the sequence of $X$ considered that

```math
 \sum_{X^\alpha\lt p\le X^\beta,\ p\in C}\frac1p
 =\frac12\log(\beta/\alpha)+o(1)
 \quad (0\lt\alpha\lt\beta\le1\ \text{fixed})
 \tag{1}
```

and that for some fixed $\theta\lt1$ the following bound holds uniformly for both colours,

```math
 \frac{V_C(y)}{V_C(X)}\ll
 \left(\frac T{\log(2y)}\right)^\theta
 \qquad(1\le y\le X).
 \tag{2}
```

For example, a fixed partition of relative prime densities one half satisfies both. Partial summation gives (1) with $X$ replaced by any real parameter tending to infinity. In particular $V_C(\sqrt t)/V_C(t)\to\sqrt2$. Iterating the bound $2^{3/4}$ for this ratio at large $t$ gives (2) with exponent $3/4$, rounding to the next square-root step and absorbing bounded scales into the constant.

Choose one arbitrary residue per prime and write $E_C$ for the number of integers of $[1,X]$ missed by colour $C$.

**Theorem.** Under (1) and (2),

```math
 \liminf_{X\to\infty}
 \left(\frac{E_R}{X V_R(X)}+\frac{E_B}{X V_B(X)}\right)
 \ge bJ\max(0,1-\pi K/4).
 \tag{3}
```

Consequently, if these partitions allow two full covers for arbitrarily large $X$, then

```math
 K\ge4/\pi,\qquad
 \liminf_{k\to\infty}\frac{A(k)}{k\log k}\le\pi/4 .
```

The same conclusion follows if both normalized miss counts tend to zero. Inverting the diameter bound uses $D(h)\asymp h/\log h$, with the upper bound from an ordinary one-dimensional upper sieve.

Conversely, if $A(k)\sim k\log k$, then for partitions satisfying (1) and (2) we must miss $\gg X/T^\theta$ colour hits. In the frequent case $V_C(X)\asymp T^{-1/2}$ for both colours, this improves to $\gg X/\sqrt T$. For example, take the two reduced classes modulo three and place the prime three on either side. **Conditionally on the tuple prediction**, the prime cutoff for this fixed partition has order $X\sqrt T$. Each extra prime above $X$ repairs at most one miss. For the other direction, random independent residues up to $X$ leave $O(X/\sqrt T)$ misses in expectation, and the prime number theorem in progressions supplies enough extra primes of each colour.

We prove (3) without assuming either conjecture. Neither (1) nor (2) is part of the original two-colour problem.

## Half-dimensional estimates with moving prime sets

We include the comparison argument because (1) allows colourings changing with $X$ and requires no error rate. Use the classical half-dimensional sieve functions $F,f$ as in [Balog and Wooley, equations (1.4)–(1.7)](https://www.math.purdue.edu/~twooley/publ/2000SUM2S.pdf#page=2). For the scaled functions $U(s)=\sqrt s F(s)$ and $L(s)=\sqrt s f(s)$ we have

```math
 \begin{aligned}
 U(s)&=b &&(0\lt s\le2),&
 U'(s)&=\frac{L(s-1)}{2\sqrt{s(s-1)}} &&(s\gt2),
 \\ L(s)&=0 &&(0\lt s\le1),&
 L'(s)&=\frac{U(s-1)}{2\sqrt{s(s-1)}} &&(s\gt1).
 \end{aligned}
```

Both unscaled functions equal $1+O(e^{-s})$ as $s\to\infty$. In particular $L(2)=bJ$ by integration.

Let $S(Y,z)$ count integers in any interval of $Y$ consecutive integers avoiding one specified class at every $p\in C$ up to $z$. The classes are arbitrary and may change from one application to the next. Along any sequence with $Y\le X$, $z\le X$,

```math
 \log Y/T\to a\gt0,\qquad s_Y=\log Y/\log z\to s\gt0,
```

we claim that under (1) alone,

```math
 L(s)-o(1)\le R(Y,z):=\sqrt{s_Y}\frac{S(Y,z)}{Y V_C(z)}
 \le U(s)+o(1).
 \tag{4}
```

For $s\le1$ the lower bound is automatic. For $s\lt2$ the upper bound follows from the one at $2$ by sifting only to $\sqrt Y$. Indeed (1) and the convergence of the prime square sum give

```math
 \frac{V_C(X^\alpha)}{V_C(X^\beta)}
   =\sqrt{\beta/\alpha}+o(1)
 \tag{5}
```

uniformly when $\alpha,\beta$ range over compact subintervals of $(0,1]$. For uniformity, bound the monotone products between values on a finite mesh. Formula (5) also holds for the moving exponents in (4).

### Comparing the upper and lower errors

At large fixed $s$, the fundamental lemma of the sieve bounds both errors in (4) by $O(\sqrt s e^{-s})$ in the limit. Use [Ford, Theorem 3.6](https://ford126.web.illinois.edu/sieve2023.pdf) at level $\lfloor\sqrt Y\rfloor$ with local densities $1/p$ on $C$ and zero elsewhere. The remainder is at most one per squarefree modulus, so its sum is $o(Y V_C(z))$, and the sieve parameter tends to $s/2$. The exponential decay in that theorem is faster than $e^{-s}$ for sufficiently large $s$. The same upper sieve with fixed parameter gives $S(Y,Y)\ll Y V_C(Y)$ for every colouring, by first sifting to $Y^{1/8}$ and using Mertens. It also bounds $R(Y,z)$ on compact $s$-ranges away from zero.

Let $M$ be the supremum, over the sequences above and over their fixed limits $s\ge2$, of

```math
 e^{(s-2)/2}\limsup (R(Y,z)-U(s))_+ ,
```

where $w_+=\max(w,0)$. This is finite by the preceding bounds. The upper error at any fixed $s\gt0$ is therefore at most $M g(s)$ in the limit, where $g(s)=\exp(-\max(s-2,0)/2)$, including $s\lt2$ by (5).

We spell out the comparison by the least prime whose class is hit. Fix $s\gt1$ and a large constant $H\gt s$. Start at $Y^{1/H}$ and sieve further to $z$. For a new prime $p$ the points in its class form a progression of length $h_p=Y/p+O(1)$. In its index the primes below $p$ of the same colour still exclude one class each. Hence

```math
 S(Y,z)=S(Y,Y^{1/H})-
 \sum_{Y^{1/H}\lt p\le z,\ p\in C} S_p(h_p,p^-).
 \tag{6}
```

Here $p^-$ means to omit $p$ itself. With $t=\log Y/\log p$ the new parameter is $t-1+o(1)$. All new lengths have logarithm bounded below by a positive constant times $T$ because $s\gt1$ is fixed. By (5), in the normalization of $R(Y,z)$ the multiplier of the normalized count in a summand is

```math
 \frac{1+o(1)}p\sqrt{\frac{t}{t-1}}.
```

The errors are uniform for fixed $s,H$. Excluding $p$ from the product costs a factor $1+O(1/p)$. By (1), summing with weight $1/p$ on this compact range of $t$ converges to integration against $dt/(2t)$. This holds for every continuous integrand by finite subdivision, including at moving endpoints by (5). The limiting kernel for (6) is thus

```math
 k(t)=\frac{1}{2\sqrt{t(t-1)}}.
```

In using bounds for the summands, a continuous bound valid along all convergent sequences of parameters is uniform up to $o(1)$ on the compact range. Otherwise a violating subsequence has a further subsequence with converging length exponent and parameter. The start term similarly has limiting multiplier one on $R(Y,Y^{1/H})$.

For the lower estimate subtract the upper estimates in (6) and compare with $L(s)=L(H)-\int_s^H k(t)U(t-1)dt$. Send $H$ to infinity, using the vanishing large-parameter error. This yields

```math
 \limsup (L(s)-R(Y,z))_+\le
 M\int_s^\infty k(t)g(t-1)\,dt .
 \tag{7}
```

The right side is continuous down to $s=1$, where the bound holds by nonnegativity. For $s\ge2$ repeat (6), subtracting the lower estimate (7) and comparing with the equation for $U$. This gives

```math
 \limsup(R(Y,z)-U(s))_+
 \le M\int_s^\infty k(u)\int_{u-1}^\infty k(t)g(t-1)\,dt\,du .
 \tag{8}
```

At an endpoint tending to one from below the lower comparison still holds, since $L$ is continuous and vanishes there.

Multiply the double integral by $e^{(s-2)/2}$. Shift both integration variables down by $s-2$. The kernel is decreasing and the shifted exponential factor is bounded by $e^{(3-t)/2}$ in the new variable $t$. Reversing integration order gives the upper bound

```math
 \begin{aligned}
 \int_1^\infty k(t)e^{(3-t)/2}\int_2^{t+1}k(u)\,du\,dt
 &\le \frac{e}{4\sqrt2}\int_0^\infty e^{-w/2}\sqrt{\frac{w}{w+1}}\,dw
 \\ &\le \frac{e}{2\sqrt2}\lt1 .
 \end{aligned}
```

Indeed the inner integral is at most $(t-1)/(2\sqrt2)$ and $w=t-1$. Thus (8) implies $M=0$ and (7) now proves the lower bound too. This proves (4).

## Intersecting extremal sets

For a colour $C$, let $D_C(h)$ be the maximum size of a subset of $[1,h]$ omitting at least one class at each prime of $C$. The index $X$ on this quantity is suppressed. Only primes at most $h$ can matter. Put

```math
 m_C(h)=\frac{D_C(h)}{hV_C(h)}.
```

At $h=\lfloor X^\alpha\rfloor$ for fixed $0\lt\alpha\le1$, (4) at $s=1$ gives $m_C(h)\le b+o(1)$. The estimate is uniform over the choices of forbidden classes.

There is also a joint restriction. Take maximizing sets for the two colours. Let $\ell=\lfloor h/\log h\rfloor$ and independently translate each set by a uniform shift from $1-h$ through $\ell-1$. For each point of $[1,\ell]$, the probability that both translates contain it is $D_R(h)D_B(h)/(h+\ell-1)^2$. Their intersection in this interval is admissible, because each prime has one of the two colours up to $X$, and primes above $X$ see fewer points than classes. Consequently

```math
 D(\ell)\ge\ell\frac{D_R(h)D_B(h)}{(h+\ell-1)^2}.
```

Since $V_R(h)V_B(h)\sim e^{-\gamma}/\log h$, this implies $m_R(h)m_B(h)\le e^\gamma K+o(1)$. Expanding $(b-m_R(h))(b-m_B(h))\ge-o(1)$ gives

```math
 m_R(h)+m_B(h)\le b(1+\pi K/4)+o(1).
 \tag{9}
```

## Accounting for the final primes

After sifting to $\sqrt X$, (4) at $s=2$ and (5) leave at least $(bJ-o(1))X V_C(X)$ points unhit in colour $C$. Sieve the remaining primes of $C$ in increasing order. For $p\gt2\sqrt X$ at most $D_C(\lceil X/p\rceil)$ points can be newly hit, since the surviving indices in its progression omit a class at each prime of $C$ up to its length. Primes in $(\sqrt X,2\sqrt X]$ contribute $o(X V_C(X))$ in total. Indeed an upper sieve in each progression with the primes up to $X^{1/4}$ costs $O((X/p)V_C(\sqrt X))$ by the fixed-parameter bound and Mertens, and the reciprocal sum here tends to zero.

For $p\gt X^{1-\eta}$, with $0\lt\eta\lt1/2$, use $D_C(h)\ll hV_C(h)$ and (2). Grouping by $2^j\le X/p\lt2^{j+1}$ and using the prime-counting upper bound, their total contribution divided by $X V_C(X)$ is

```math
 \ll \frac1T\sum_{0\le j\le\eta T/\log 2}
       \left(\frac{T}{1+j}\right)^\theta
 \ll \eta^{1-\theta}+o(1).
 \tag{10}
```

We may take $0\lt\theta\lt1$ by increasing it if needed.

For the other primes, partition $[\eta,1/2]$ into intervals $[a,d]$ of mesh at most $\Delta\lt\eta/2$, counting boundary points only once. For those with $\log(X/p)/T$ in such an interval use the **same** length $h=\lfloor X^{a-\Delta}\rfloor$ for both colours. Subdivide each progression into blocks of length $h$ and possibly a shorter final block. At most $D_C(h)$ new hits are possible per block. The total for this progression is at most

```math
 (1+o(1))\frac Xp \frac{D_C(h)}h ,
```

since $X/p\ge X^\Delta h$. Divide by $X V_C(X)$, sum over this range of primes of $C$ and use (1) and (5). We obtain at most

```math
 \frac{m_C(h)}{2\sqrt{a-\Delta}}\int_a^d\frac{dt}{1-t}+o(1).
```

The sum of these bounds over the two colours uses (9) even if the two sets of primes have wholly different behaviour in short intervals. First let $X$ go to infinity with the subdivision fixed, then $\Delta$ go to zero and finally $\eta$ go to zero. By (10) the combined normalized contribution of the final primes has upper limit at most

```math
 b(1+\pi K/4)\int_0^{1/2}\frac{dt}{2\sqrt t(1-t)}
 = b(1+\pi K/4)J .
```

Subtract this from $2bJ$ and use nonnegativity. This proves (3).

## A uniform consequence

If both normalized misses tend to zero for **every** large $X$ in such a family, the diameter conclusion strengthens to

```math
 \limsup_{k\to\infty}\frac{A(k)}{k\log k}\le\pi/4 .
```

Indeed for each fixed $0\lt\alpha\lt1/2$ we must have $m_R(h),m_B(h)\to b$ at $h=\lfloor X^\alpha\rfloor$. Otherwise for some $\varepsilon\gt0$ one value is below $b-\varepsilon$ along a subsequence. For a short interval $[\alpha+\delta,\alpha+2\delta]\subset(0,1/2)$ use that fixed $h$ for its progression blocks. Its upper estimate for that colour uses $(b-\varepsilon)/\sqrt\alpha$ in place of $b/\sqrt t$, a strict saving throughout the interval for sufficiently small fixed $\delta$. On the rest use the individual bound $b+o(1)$ as above. The normalized contribution for this colour has upper limit strictly below $bJ$, contradicting vanishing misses.

Take $X=h^4$ for every integer $h$. The intersection bound now gives $D(\lfloor h/\log h\rfloor)\ge(4/\pi-o(1))h/(\log h)^2$. The arguments $\lfloor h/\log h\rfloor$ attain every sufficiently large integer since the function increases to infinity with derivative less than one. Inverting gives the stated upper limit.

## Scope and provenance

[Erdős and Graham, printed p. 93](https://fanchung.ucsd.edu/ron/papers/80_11_number_theory.pdf#page=89) pose the split sieve problem. [Erdős, 1980 survey, p. 108, item 5](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=20) attributes the diameter problem to Elliott. We follow [Bloom's statement](https://www.erdosproblems.com/1204) for the normalization of the known bounds. [Granville, Corollary 3](https://arxiv.org/abs/2010.01211) obtains even denser admissible sets conditional on infinitely many Siegel zeros. No zero hypothesis is used here.

The [middle-prime argument](middle-interval.md) permits every partition and assumes common affine classes on a band. The present argument permits every choice of residues and assumes (1) and (2). It does not decide either unrestricted question.
