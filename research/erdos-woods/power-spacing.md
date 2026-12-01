# A uniform spacing bound for common rational powers

Let $`N<N'`$ and $`h\ge1`$ be positive integers. If both $`N'/N`$ and $`(N'+h)/(N+h)`$ are rational $`m`$-th powers for the same integer $`m\ge3`$, then

```math
N\ll h^{10},\qquad
m\ll \log(2h)\log(2+\log(2h)).
```

The constants are absolute and effective. The two-ratio assertion holds for arbitrary positive starts. In a sufficiently long Erdős–Woods match, **at most one** ratio in the entire block can be a rational $`m`$-th power, simultaneously for every $`m\ge3`$. At distances one through three this exclusion holds in any matching block, regardless of its length. The argument sharpens the [qualitative spacing result](common-powers.md).

## The small solution and its coefficients

Write $`N=a_0 u^m`$, $`N+h=b_0 v^m`$ with $`a_0,b_0`$ free of $`m`$-th powers. There are analogous expressions with the same coefficients and primed variables at $`N'`$. Set $`g=\gcd(a_0,b_0)`$, $`a=a_0/g`$, $`b=b_0/g`$. For each variable pair divide both variables by their own gcd $`s`$. Its primitive coordinates $`(U,V)`$ satisfy

```math
0\lt b V^m-a U^m=\frac{h}{g s^m}\le h,\qquad g s^m\le h.
```

The resulting two slopes are distinct, since the ratios $`N/(N+h)`$ and $`N'/(N'+h)`$ are distinct. Evertse's large-solution theorem for binomial Thue inequalities implies that at least one of the two primitive pairs has $`\max(aU^m,bV^m)<\mu_m h^{\alpha_m}`$. The constants in its stated formula have $`\alpha_3=9`$, $`\alpha_m\le5`$ for $`m\ge4`$, and $`\mu_m\ll m^6`$. For the last estimate, the quantity called $`T_m`$ there is at most $`m^2`$, and its exponent for $`m\ge4`$ is at most three. In particular, with $`A=\max(a,b)`$,

```math
A\le\mu_m h^{\alpha_m},\qquad
N\le h\mu_m h^{\alpha_m}.
```

The second inequality follows by restoring $`g s^m\le h`$ to the small primitive pair. Either original pair is at least as large as the smaller start $`N`$. [Evertse's bound as stated by Bennett, Pink and Rábai, Lemma 2.2](https://personal.math.ubc.ca/~bennett/BePiRa-PMD-2013.pdf)

## Bounding the variable exponent

At least one primitive pair has $`M=\max(U,V)\ge2`$, because the two slopes differ. Select such a pair and divide its binomial difference by the term involving the variable $`M`$. Its absolute value after division is at most $`h/M^m`$ and is positive. It has the form $`|c z^m-1|`$, where $`c`$ is $`a/b`$ or $`b/a`$, and $`z`$ is the other variable divided by $`M`$. The rational logarithmic heights are at most $`\log A`$ and $`\log M`$. Matveev's logarithmic-form estimate gives

```math
m\log M\le \log h+C\log(2m)\log(2A)\log M
```

with an absolute effective $`C`$. A coefficient ratio equal to one can simply be omitted. Dividing by $`\log M\ge\log2`$ and using the small-solution bound on $`A`$ gives, with $`L=\log(2h)`$,

```math
m\ll L\log(2m)+(\log(2m))^2.
```

For sufficiently large $`m`$ the last term can be absorbed, and monotonicity of $`m/\log(2m)`$ then gives $`m\ll L\log(2+L)`$. For $`m=3`$ the earlier bound on $`N`$ already gives $`N\ll h^{10}`$. For all $`m\ge4`$ it gives $`N\ll m^6h^6\ll h^{10}`$, after adjusting the absolute constant. [Matveev's estimate as stated by Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/2006/163-3/p05)

## Consequences for the unrestricted conjecture

In a matching block beginning at $`x<y`$ of length $`k`$, Balasubramanian, Shorey and Waldschmidt's estimate in the smaller start gives $`\log k\ll\sqrt{\log x\log\log x}`$ for sufficiently large $`x`$, with the harmless indexing shift of one. Thus $`x/k^{10}\to\infty`$ along any sequence of matching blocks with $`k\to\infty`$. Bounded $`x`$ cannot give unbounded $`k`$, since some prime power occurs in a sufficiently long block and [multiplicatively dependent aligned terms are excluded](../../docs/erdos-woods-research.md). Two $`m`$-th-power ratios, even at opposite ends, would require $`x\le N\ll k^{10}`$ with an absolute constant. This proves the one-position assertion uniformly in $`m`$. [Balasubramanian, Shorey and Waldschmidt, inequality (1.2)](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ActaMathHungar54-1989.pdf)

Equivalently, let $`c_i`$ be the gcd of the absolute nonzero prime valuations of $`(y+i)/(x+i)`$. For any two positions in a sufficiently long matching block, $`\gcd(c_i,c_j)\le2`$. After deleting the at most $`4\pi(k)`$ positions with any changed valuation at a prime up to $`k`$, the remaining ratios have pairwise disjoint prime supports. For every odd prime $`\ell`$, all but at most one of those remaining ratios have a private valuation nonzero modulo $`\ell`$. In particular the rank of the classes of all ratios modulo rational $`\ell`$-th powers is at least $`k-4\pi(k)-1`$. [Small-prime deletion argument](common-powers.md)

## Distances one through three, including the three-term problem

Suppose $`h\le3`$ and the radicals match at the two tested positions. Here $`s=1`$ at both pairs since $`s^m\mid h`$. If $`g>1`$, the normalized signed difference is one, and Bennett's uniqueness theorem forbids two positive solutions. Hence $`g=1`$. In the case $`a=b`$ the equation reduces to $`a(V^m-U^m)=h`$, impossible since $`V>U\ge1`$ and $`2^m-1>3`$.

For $`a\ne b`$, Theorem 1.4 of Bennett, Pink and Rábai lists the exceptional coefficient pairs for the absolute inequality with bound three. Up to interchange, they are $`(1,2),(1,3),(2,5)`$. In every listed cubic case one of the two solutions is $`(1,1)`$. For the possible higher-degree exceptions, their proof in Section 3 shows there is at most one solution with the variable attached to the smaller coefficient at least two. A solution with that variable one must have both variables one, since the larger coefficient is at least two and $`m\ge3`$. Thus in every case two solutions force $`(1,1)`$ to occur. It is the smaller solution because both original coordinates increase strictly between the two rows. The smaller terms are consequently exactly $`a,b`$ in increasing order.

The first two coefficient pairs include the term one, which cannot match the radical of a larger integer. In the last case the terms are $`2,5`$. The larger pair would have to be $`2^r,5^t`$ with $`5^t=2^r+3`$ and $`r\ge2`$. For $`r=2`$ the right side is seven, and for $`r\ge3`$ it is three modulo eight whereas powers of five are one or five modulo eight. This excludes the last case. In particular the three-term problem permits at most one rational $`m`$-th-power ratio for each $`m\ge3`$, as well as at most one square by the [Pell argument](pell-squareclasses.md). [Bennett, Pink and Rábai, Theorem 1.4 and start of Section 3](https://personal.math.ubc.ca/~bennett/BePiRa-PMD-2013.pdf)

All these constraints allow ratios whose nonzero prime valuations already have gcd one. The matching hypotheses have yet to force a repetition of a higher power or any other contradiction.
