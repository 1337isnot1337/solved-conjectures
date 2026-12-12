# A sharp obstruction with arbitrary residues at both ends

[Erdős 467](https://www.erdosproblems.com/467) · [Issue #1119](https://github.com/1337isnot1337/solved-conjectures/issues/1119) · [Smooth split](smooth-split.md) · [Monochromatic factors](https://github.com/1337isnot1337/solved-conjectures/blob/a098e59d6834ae1c8eca73dd7a97631290502cd7/research/erdos-467-two-prime-covers/monochromatic-factors.md) · [Fixed affine forms](https://github.com/1337isnot1337/solved-conjectures/blob/a098e59d6834ae1c8eca73dd7a97631290502cd7/research/erdos-467-two-prime-covers/fixed-affine.md)

Partition the primes up to $X$ into two colours and choose one class at each prime. Count a miss for every pair $(n,C)$ with $1\le n\le X$ and no hit of colour $C$ at $n$. An integer can contribute twice. We take $X$ integral and put

```math
 T=\log X,\qquad L=\log T,\qquad U=L/\log L .
```

**Theorem.** Fix a positive integer $B$. There are constants $\delta,c\gt0$ depending only on $B$ with the following property. Set

```math
 Z=X^\delta,\qquad H=\exp(\exp(cU)).
```

For each colour $C$ require its classes at $Z\lt p\le X/H$ to be the roots modulo $p$ of a common primitive form $a_C n+b_C$, where

```math
 1\le a_C\le B,\qquad
 \min_{1\le n\le X}|a_C n+b_C|\le\sqrt X .
```

Allow **arbitrary** classes at every other prime. Both forms, the colouring and all the classes may depend on $X$. Then the minimum number of misses is

```math
 \asymp_B \frac{XU}{T}.
```

In particular the theorem allows unrelated integer centres anywhere in the interval, or fixed primitive affine forms. Under this restriction on the middle primes, the least prime cutoff needed to cover $[1,X]$ twice in the prescribed colours has order $XU$, allowing all primes above $X$ arbitrary classes.

The original [Erdős–Graham question, printed p. 93](https://fanchung.ucsd.edu/ron/papers/80_11_number_theory.pdf#page=89), allows arbitrary middle classes too. It remains open. The same obstruction applies at the strict endpoints of that question, since discarding one point saves at most two misses.

## Upper bound and plan for the lower bound

Use the [smooth split](smooth-split.md) at $z=X^{1/(3U)}\lt Z$. Give primes up to $z$ independent uniform blue classes and all remaining primes the red zero class. The expected blue misses are $O(XU/T)$ by Mertens. Every red miss is $z$-smooth, giving at most $XT^{-3+o(1)}$ by the smooth-number bound there. Extra primes above $X$ each fix one miss, so the prime number theorem gives the claimed upper cutoff. The matching lower cutoff follows from the lower bound for misses and the same one-point capacity. A system using fewer primes can always be extended at unused primes.

For a set of primes $A$ write

```math
 W_A(t)=\prod_{p\in A,\ p\le t}(1-1/p)^{-1}.
```

For opposite colours $A,C$, Mertens gives $W_A(t)W_C(t)\asymp\log(2t)$ for $1\le t\le X$. Let $M_C$ count points missed by $C$ **before** using primes above $X/H$.

We first bound how many of these points the largest primes could repair. We then construct many points by making $|a_C n+b_C|$ mainly out of primes of $A$. The small primes of $C$ can prescribe nonzero classes for this product. To sieve them, two factors provide distribution for characters of small conductor, and two other factors provide it for the remaining conductors. No distribution of either colour in arithmetic progressions is assumed.

## Capacity of the largest primes

For any $p\gt X/H$ of colour $C$, its class intersects the interval in $h\asymp X/p$ points. If it is empty we discard it. In the index along the progression, one class is excluded by each prime of $C$ up to $h$, since $p\gt h$ for large $X$. A one-dimensional upper sieve leaves

```math
 \ll \frac{h}{W_C(h)}
 \ll \frac{h W_A(H)}{\log(2h)}
```

possibilities. Indeed for large $h$ sieve up to $h^{1/8}$ at level $\lfloor h^{1/2}\rfloor$ with remainder at most one per squarefree modulus. Mertens bounds the ratio of the products at $h$ and $h^{1/8}$, and the level error is absorbed. Bounded $h$ costs an absolute constant. Here $h\le H+1$.

There are $\ll X/(2^j T)$ primes with $2^j\le X/p\lt 2^{j+1}$ since $\log H=o(T)$. Summing the last bound over these ranges gives a total repair capacity of at most

```math
 C_0 \frac XT W_A(H)(1+\log\log H)
 \tag{1}
```

with an absolute $C_0$.

## A product sieve

Take a fixed integer $P\ge\max(101,B)$ and

```math
 Q=B!\left(\prod_{p\le P}p\right)^2.
```

Let $F$ be any subset of the primes in $(P,Z]$ and let $b_p'$ be a unit at each $p\in F$. Let $q_1,q_2,x_1,x_2$ be independent uniform choices from four sets of integers coprime to every prime of $F$. Assume the following.

* Each $q_i$ is chosen from at least half the primes in some reduced class modulo $Q$ in a dyadic interval $[Y_i,2Y_i)$ with $\exp(\sqrt T)\le Y_i\le X$.
* Each $x_i$ is chosen from at least $N_i/T^3$ integers in $[N_i,2N_i)$ with $X^{1/20}\le N_i\le X$.

For a sufficiently small fixed $\delta\gt0$, uniformly in these data,

```math
 \Pr(q_1q_2x_1x_2\not\equiv b_p'\pmod p
        \text{ for every }p\in F)
 \ge \tfrac12\sigma,\qquad
 \sigma=\prod_{p\in F}\left(1-\frac1{p-1}\right).
 \tag{2}
```

**Proof.** Work with normalized counting measure on $G=\prod_{p\in F}(\mathbb Z/p\mathbb Z)^\times$. Write $g$ for the indicator of the required avoidance and set $D=\lfloor X^{1/100}\rfloor$. The fundamental lemma supplies a pointwise minorant

```math
 w(t)=\sum_{d\mid \prod_{p\in F}p,\ d\le D}
 \lambda_d [t\equiv b_p'\pmod p\ \text{for all }p\mid d],
 \qquad |\lambda_d|\le1,\qquad \mathbb E_G w\ge0.99\sigma .
```

Use [Ford, *Sieve Methods*, Theorem 3.6(a)](https://ford126.web.illinois.edu/sieve2023.pdf) on the product of the primes where the forbidden congruence holds. The local densities are $1/(p-1)$ on $F$ and zero elsewhere, bounded by $\min(2/p,1/2)$. Thus the constants in the sieve condition are absolute. Choose $\delta$ so that $\log D/\log Z$ is sufficiently large. The upper sieve used for (1) follows from the same theorem.

Each character $\chi$ of $G$ has squarefree conductor $e$ given by the product of the primes where its component is nonprincipal. It corresponds to a primitive character modulo $e$. For $e\gt1$, the product formula for the Fourier coefficient of $g$ and the nonnegativity of $g-w$ give

```math
 |\widehat w(\chi)|
 \le \sigma\left(\prod_{p\mid e}\frac1{p-2}+0.01\right)
 \le 0.021\sigma .
 \tag{3}
```

Indeed a nonprincipal component sums to zero over all units, leaving just the negative of its value at the forbidden unit. Also only the terms with $e\mid d$ can contribute to $\widehat w(\chi)$. Hence the coefficient vanishes for $e\gt D$ and otherwise

```math
 |\widehat w(\chi)|\le\sum_{e\mid d}\frac1{\varphi(d)}
 \ll \frac T{\varphi(e)}\ll\frac{T^2}{e},
 \tag{4}
```

where $d$ ranges over the support above. We used the Euler product over primes up to $Z$ and Mertens.

For $e\le T^{20}$ and each $i$ we have

```math
 \sum_{\chi:\ e\le T^{20}}|\mathbb E\chi(q_i)|^2\le3 .
```

To see this, first use all the primes in the specified interval and class. The characters have norm one for the resulting probability measure. Two distinct ones have inner product $O(T^{-100})$ since their quotient is nonprincipal on the units modulo the least common multiple of their conductors, coprime to $Q$. The prime number theorem in progressions with logarithmically bounded modulus applies uniformly here. Indeed $QT^{40}\le(\log Y_i)^{81}$ for large $X$. One may use [Ford, Theorem 3.4](https://ford126.web.illinois.edu/sieve2023.pdf) with an arbitrarily large logarithmic saving and sum the individual errors over the classes. There are $O(T^{40})$ characters, so the Gram matrix has norm at most $1+o(1)$ by the row sums. Apply the resulting Bessel bound to the indicator of the chosen subset divided by its relative density. Its squared norm is at most two.

For the other conductors, the [multiplicative large sieve, Theorem 18.2](https://kskedlaya.org/ant/chapter-18.html) gives

```math
 \sum_{\chi:\ e\le D}|\mathbb E\chi(x_i)|^2
 \ll (N_i+D^2)\frac{T^3}{N_i}\ll T^3 .
```

Indeed the characters in this sum are distinct as primitive characters, and we use the normalized indicator of the set of choices of $x_i$.

Expand $w$ at the random product. Independence gives four character averages at each frequency, all of modulus at most one. For $1\lt e\le T^{20}$ use (3) and Cauchy–Schwarz on the two prime averages. The total absolute contribution is at most $3\cdot0.021\sigma$. For $T^{20}\lt e\le D$ use (4) and Cauchy–Schwarz on the other two averages. The contribution is $O(T^{-15})=o(\sigma)$ since $\sigma\gg1/T$. The constant coefficient is at least $0.99\sigma$, proving (2).

## Producing misses from one colour

We give one construction with parameters $v,d$, where $v$ is either a sufficiently large fixed constant or $U/1000$, and $0\lt d\le1/v$ with $dT\ge 2\sqrt T$. Fix opposite colours $A,C$. Suppose we have five disjoint pools of primes of $A$.

1. Three pools $\mathcal X_1,\mathcal X_2,\mathcal R$ each have reciprocal sum at least two and lie in $[X^{1/v},X^{1/32}]$.
2. Two pools supply $q_1,q_2$. Each consists of the primes of $A$ in a family of disjoint dyadic intervals $[Y,2Y)\subset[X^d,X^{1/32}]$, with $\sum_Y 1/\log Y\ge1$ in each family. In each interval $A$ contains at least half the primes in some reduced class modulo $Q$.

For the residue adjustment we require either of these options.

* There is a fixed bound $K$ such that every unit class modulo $Q$ has a representative $f\le K$ made only of primes of $A$ exceeding $P$.
* In every interval for $q_1$, at least half of the primes in **each** reduced class modulo $Q$ belong to $A$. Here we use $K=f=1$.

We claim that these hypotheses imply

```math
 M_C\gg_{B,K} d^2(2v)^{-12v}\frac XT W_A(X).
 \tag{5}
```

We take $P$ fixed in terms of $B$ throughout.

### Prime products

Put $\rho=(2v)^{-4v}$. For any of the first three pools and $X^{1/20}\le t\le X$, there are

```math
 \gg \rho\, t/T
 \tag{6}
```

positive integers up to $t$ supported on the pool. Indeed all its primes lie in $(t^{1/(2v)},t]$ and their reciprocal sum exceeds $3/2$. Use [Matomäki and Shao, *When the sieve works II*, Theorem 1.1](https://arxiv.org/abs/1509.02371) with parameters $1,2v$ and tolerance $1/2$, followed by Mertens. Their parameter bound $2v\le(\log t)/(1000\log\log t)$ holds for large $X$ and their constant is at least $\rho$ for sufficiently large $v$.

For each $\mathcal X_i$ use products in the complete dyadic intervals $[N,2N)\subset[X^{1/20},X^{1/10}]$. Their reciprocal sum is $\gg\rho$ by (6) and partial summation. Explicitly, integrate the counting function against $dt/t^2$ from $X^{1/15}$ to $X^{1/11}$, subtracting the at most $2X^{1/20}$ products below the first full interval. The integral of the subtraction is negligible. In each interval keep the largest residue class modulo $Q$ and discard the interval if that class has fewer than $N/T^3$ products. All products are units modulo $Q$. The class restriction costs at most $\varphi(Q)$ and the discarded weight after restriction is $O(T^{-2})=o(\rho)$. Thus, writing $s_i(N)$ for the retained size,

```math
 \sum_N s_i(N)/N\gg_B\rho .
 \tag{7}
```

### Residues and small factors

Write $a=a_C$, $b=b_C$. Choose a sign $\tau$ so that $\tau(an+b)$ has maximum at least $(X-1)/2$ on the interval. Its minimum is at most $\sqrt X$. Consequently every integer $y$ with $\sqrt X\lt y\le X/3$ and $\tau y\equiv b\pmod a$ determines one point $n$ by $an+b=\tau y$.

Choose $n_0$ avoiding the classes of $C$ at primes up to $P$, with $an_0+b$ a unit at all these primes except possibly two. At an odd prime not dividing $a$ this excludes at most two classes, and at a divisor of $a$ primitivity gives the unit automatically. If parity forces an even value, $a$ is odd and we can prescribe valuation exactly one by lifting modulo four. Otherwise choose an odd value. Thus for $e_0=2$ in the even case and $e_0=1$ otherwise we have a unit

```math
 u_0=\tau(an_0+b)/e_0\pmod Q .
```

Take $y=e_0 m f q_1q_2x_1x_2r$ with the product after $e_0$ congruent to $u_0$ modulo $Q$. This enforces $\tau y\equiv b\pmod a$ and $n\equiv n_0\pmod p$ at every $p\le P$, since $a\prod_{p\le P}p$ divides $Q$.

At $P\lt p\le Z$ of colour $C$, the class for $n$ forbids a single class for $y$. Let $F$ be the primes here whose forbidden class for $y$ is nonzero. Allow $m\le X^{1/10}$ supported on primes of $A\cup F$ in $(P,X^{d/10}]$. Then

```math
 \sum_m\frac1m\gg_B W_A(X^{d/10})W_F(X^{d/10}).
 \tag{8}
```

Indeed with weights $1/m$ and without the size bound, the normalized mean of $\log m$ is at most

```math
 \sum_{p\le X^{d/10}}\frac{\log p}{p-1}
 \le (d/10)T+O(1).
```

Markov's inequality gives (8) after removing the fixed Euler factors up to $P$.

### Counting the products

Fix $m$, the two intervals for $x_i$ with left endpoints $N_i$, and the two intervals for $q_i$ with left endpoints $Y_i$. Use (6) for $r$ from $\mathcal R$ with

```math
 t=\frac{X}{100K m N_1N_2Y_1Y_2}\ge X^{1/2}.
```

For each $r$, fix a qualifying class of $q_2$ modulo $Q$. In the first residue option also fix a qualifying class of $q_1$ and then choose $f$ to enforce $u_0$. In the second option choose the class of $q_1$ to enforce $u_0$. Both $x_i$ already have fixed classes. Each $q_i$ now has $\gg_B Y_i/\log Y_i$ choices by the prime number theorem in fixed progressions.

We have $y\le 32Kt m N_1N_2Y_1Y_2\le X/3$. No prime of $C$ above $P$ with forbidden class zero up to $X/H$ divides $y$. Primes of $F$ dividing $m$ are harmless as well. At each remaining prime of $F$ we forbid a unit class for $q_1q_2x_1x_2$ by dividing by $e_0mfr$. Apply (2) to these remaining primes. All four variables consist only of primes of $A$. The retained proportion is $\gg1/W_F(Z)$ since removing primes increases the sieve product and

```math
 \prod_{p\in F}(1-1/(p-1))\asymp \prod_{p\in F}(1-1/p).
```

Thus the number of tuples obtained for the fixed $m$ and intervals is at least a constant depending only on $B,K$ times

```math
 \frac{\rho X}{T W_F(Z)m}
 \prod_{i=1}^2\frac{s_i(N_i)}{N_i\log Y_i}.
```

For a given $y$ and $f$ all remaining factors are recovered by unique factorization. The five pools are disjoint and above the prime factors allowed for $m$. The intervals for each factor are disjoint. This bounds the multiplicity by $K$. Summing by (7), (8) and the hypothesis on the $Y_i$, we obtain at least

```math
 \gg_{B,K}\frac{\rho^3 X}T
 W_A(X^{d/10})\frac{W_F(X^{d/10})}{W_F(Z)}
 \gg_{B,K} \frac{\rho^3 X}T d^2 W_A(X)
```

distinct values, using Mertens twice. Discarding $y\le\sqrt X$ is negligible for the stated parameters. Each remaining value gives a distinct miss, proving (5).

## Finding the pools uniformly

Put $\Phi=\varphi(Q)$. For a dyadic interval $[Y,2Y)$ call $1/\log Y$ its weight. Within $[X^\alpha,X^\beta]$ the sum of weights of complete dyadic intervals is

```math
 \frac{\log(\beta/\alpha)}{\log 2}+o(1)
```

whenever $\alpha T\to\infty$ and $0\lt\alpha\lt\beta\le1$, by the harmonic sum. If a colour has at least half of one reduced class in an interval, its reciprocal prime sum there is at least $1/(6\Phi\log Y)$ for large $Y$.

**First application.** For every unit modulo $Q$ fix one prime representative exceeding $P$. The two subgroups generated by the representatives of each colour have union the full unit group. One subgroup is the full group, since the product of an element exclusive to each of two proper subgroups would belong to neither. This colour has the first residue option with a fixed $K$ independent of the partition. The group is finite, so nonnegative powers suffice and there are only finitely many colourings of the representatives.

Choose a sufficiently large fixed $v_0$ so that the band $[X^{1/v_0},X^{1/32}]$ has weight greater than $1000\Phi$ for all large $X$. Mark each interval where that generating colour has at least half of some reduced class. In every unmarked interval the other colour has at least half of every reduced class. Use whichever family has at least half the total weight, and call the associated colour $J$. This supplies either the first or the second residue option. Split the family into five parts each of weight at least $20\Phi$, possible since individual weights tend to zero. Three parts give the first three pools with reciprocal sum at least two, and two give the prime variables. With $v=v_0$ and $d=1/v_0$, (5) gives a fixed $\kappa\gt0$ such that for the opposite colour $I$,

```math
 M_I\ge \kappa\frac XT W_J(X).
 \tag{9}
```

**Second application.** Choose a small fixed $\lambda\gt0$ as specified below. Suppose

```math
 W_J(X)/W_J(H)\le\lambda U .
 \tag{10}
```

Then $\sum_{p\in J,\ H\lt p\le X}1/p\le\log(\lambda U)$. Set $v=U/1000$ and $d=v^{-100\Phi}$. We have $dT\ge2\sqrt T$ for large $X$, and $H\lt X^d$ since $\log H=T^{o(1)}$.

In $[X^{1/v},X^{1/32}]$ the primes of $I$ have reciprocal sum at least

```math
 \log(v/32)-\log(\lambda U)+o(1)
 =\log(1/(32000\lambda))+o(1).
```

Choose $\lambda$ small enough that this exceeds nine. We can select three disjoint pools with reciprocal sums at least two, since each summand tends to zero.

Use the lower band $[X^d,X^{1/(2v)}]$ for the two prime variables. Its weight is $((100\Phi-1)\log v-\log 2)/\log 2+o(1)$. The weight of intervals where $I$ fails to occupy half of every reduced class is at most $6\Phi\log(\lambda U)$, by charging those intervals to $J$. The remaining weight tends to infinity. Split it into two families of weight at least one each, using the second residue option. Hence (5) yields

```math
 M_J\gg_B T^{-1/8}\frac XT W_I(X),
 \tag{11}
```

since $d^2(2v)^{-12v}=T^{-0.012+o(1)}$.

## Conclusion

Choose $c\gt0$ so small that $2 C_0 c\le\kappa\lambda/2$. If (10) fails, (1) repairs at most half the lower bound in (9) for large $X$, leaving $\gg_B XU/T$ misses. If (10) holds, Mertens gives

```math
 \frac{W_I(X)}{W_I(H)}
 \gg \frac{T}{\lambda U\log H}=T^{1-o(1)} .
```

Then (11) exceeds (1) for colour $J$ by a factor tending to infinity and leaves more than $XU/T$ misses. This proves the theorem.

The argument is a written partial result. The [one-colour construction](https://github.com/1337isnot1337/solved-conjectures/blob/a098e59d6834ae1c8eca73dd7a97631290502cd7/research/erdos-467-two-prime-covers/one-prime-class.md) only requires a single cover and is compatible with the obstruction here. The twofold uncoloured question [Erdős 689](https://www.erdosproblems.com/689) does not impose the prime partition.
