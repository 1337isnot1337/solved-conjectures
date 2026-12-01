# Short inverse sums for the square moduli in the counting argument

The sieve for a balanced divisor leads to a reciprocal with an arbitrary translate modulo $a^2$. This lemma gives a power saving on a short interval when the prime factors of $a$ satisfy scale conditions. Both the arbitrary translate and the square on the modulus matter here.

**Lemma.** Fix $\sigma,\eta>0$ with $\eta<1$. Suppose $X^\sigma\le P\le X$, $a\le X$ is squarefree, all primes dividing $a$ are at most $P^{1-\eta}$, and some prime $q\mid a$ is at least $X^\sigma$. For an interval $I$ of $N$ consecutive integers with $P^{1-\eta/2}\le N\le2P$, any integer $C$, and any $A$ coprime to $q$,

```math
 \left|\sum_{n\in I,\ (n+C,a)=1}
       e_{a^2}\big(A(n+C)^{-1}\big)\right|
       \ll_{\sigma,\eta} N X^{-\gamma}
```

for some $\gamma=\gamma(\sigma,\eta)>0$. Here $e_m(t)=\exp(2\pi i t/m)$ and the inverse is modulo $a^2$. All constants are uniform in the coefficients and translates.

## Differencing each block twice

Write $a=q b_1\cdots b_s$ with coprime blocks $b_i\le P^{1-\eta}$. Greedily group primes until the next one would exceed this bound. Each pair of successive completed groups has product greater than $P^{1-\eta}$, giving $s\le 2\log a/((1-\eta)\log P)+1$. Thus $s$ is bounded in terms of the fixed parameters. The Chinese remainder theorem factors the summand over these squared moduli. On each component it is a reciprocal phase times the indicator that the denominator is a unit. The coefficient of the phase at $q^2$ is a unit at $q$.

We use the following form of van der Corput differencing. For an interval $J$ of length at most $N$, a $b$-periodic weight $w$ of modulus at most one, a sequence $z$ of modulus at most one on $J$ and zero off $J$, and $bH\le N$,

```math
 \left|\frac1N\sum_n w(n)z(n)\right|^2
 \ll \frac1H+\frac1H\sum_{h=1}^{H}
       \frac1N\left|\sum_n z(n+bh)\overline{z(n)}\right|.
```

Indeed average shifts by $b,2b,\ldots,Hb$ of the finite sum, pull the periodic weight outside the shift sum, and apply Cauchy–Schwarz on the enlarged interval of length at most $2N$. Expansion gives the stated inequality. In particular the periodic weight disappears before the correlations on the right are formed.

Take $H=\lfloor X^\nu\rfloor$ with $0<\nu<\min(\sigma\eta/4,\sigma/2)$, so every $b_iH\le N$. For block $b=b_i$ first apply the inequality with shift multiple $b$ and weight one. Before this operation the local phase at $b^2$ is a signed sum $F(n)$ of translated reciprocal terms, up to a constant coefficient. On its unit domain

```math
 F(n+bh)-F(n)\equiv bh F'(n)\pmod{b^2}.
```

This identity follows by expanding each inverse, and shows that the new local exponential factor is periodic modulo $b$. Its unit indicators are also periodic modulo $b$, since shifting by $bh$ preserves each denominator modulo $b$. Apply the inequality a second time with this whole local factor as the weight $w$. This removes $b^2$ entirely. All other components undergo another ordinary difference. Previous interval restrictions give intersections of intervals, to which the same inequality applies. Repeat for every block. The final $q^2$ phase has undergone $r=2s$ differences with shifts $b_1h_1,b_1h_2,\ldots,b_sh_r$, including the original translate $C$. If $s=0$, use the final estimate directly.

## The terminal prime square

Apart from $O_r(H^r(H^{-1}+q^{-1}))$ choices of the $r$ shift parameters, all $2^r$ subset sums of these shifts are distinct modulo $q$. Indeed each potential collision is a nonzero signed linear relation involving some $h_j$ with coefficient $\pm b_i$ coprime to $q$. Fix the remaining variables and count the at most $1+H/q$ choices for this one. There are only boundedly many possible relations.

For a good tuple the remaining exponential modulo $q^2$ has phase $A'F(n)$, with $A'$ a unit, and

```math
 F(n)=\sum_{j=1}^{2^r}\frac{\epsilon_j}{n+c_j},\qquad
 \epsilon_j\in\{-1,1\},
```

where the $c_j$ are distinct modulo $q$. Inputs at poles modulo $q$ are excluded. Every complete Fourier coefficient of this sequence is $O_r(q)$. To see this add an arbitrary linear phase $vn$ and sum by writing $n=u+qj$. The inner sum over $j\pmod q$ vanishes unless $A'F'(u)+v=0\pmod q$. This rational function is nonzero because each double pole has a nonzero coefficient and all poles are distinct. Clearing denominators gives at most $2^{r+1}$ roots. Each surviving class contributes at most $q$.

Split an interval into periods modulo $q^2$ and one incomplete interval. Fourier completion on the latter costs $O(\log(2q))$ times the largest complete coefficient, by summing the geometric series bounds for the interval transform. This gives an absolute bound $O_r(N/q+q\log(2q))$ for the final sum. It is $O_{\sigma,\eta}(N X^{-c})$ for some $c>0$, since $q\ge X^\sigma$ and $q/N\le P^{-\eta/2}$. On exceptional shift tuples use the bound $N$.

Iterating the displayed differencing inequality and applying convexity to the averages bounds the $2^r$-th power of the original normalized sum by $O_r(H^{-1})$ plus a constant times the mean absolute final normalized sum. Both terms save a fixed power of $X$. The bound on $r$ in terms of $\sigma,\eta$ gives the lemma.

This estimate will be used only for low frequencies coprime to the terminal prime. A complete-box bound alone loses cancellation once $P$ falls below $a$. Bourgain and Garaev's short linear Kloosterman estimate in Theorem 5 concerns an initial interval of reciprocals. Here the block argument handles the arbitrary translated interval under the stated factor restrictions. [Completed box method](quarter-power-prime.md) · [Bourgain–Garaev, Theorem 5](https://arxiv.org/pdf/1309.1124#page=4)
