# Consecutive sums and a question of Erdős on reciprocal growth

**Theorem.** There is a strictly increasing sequence $`A=(a_n)`$ of positive integers in which no term is the sum of two or more consecutive terms, and for all sufficiently large real $x$,

```math
 H_A(x):=\sum_{a_n < x}\frac{1}{a_n}
 \asymp \log\log x\,\log^* x.
```

Here $`\log^* x`$ is the number of iterations of the base-two logarithm needed to reach a value at most two. All unmarked logarithms are natural.

In [*Some of my forgotten problems in number theory*, pp. 42–43](https://hrj.episciences.org/125/pdf#page=9), Erdős gives the condition (19), notes that one can achieve a lower bound of order $`\log\log x`$ in (20), and suggests at the top of p. 43 that this may be best possible. The theorem disproves that suggestion. The quotient by $`\log\log x`$ tends to infinity along the full real axis. The sequence still has logarithmic density zero. Both zero-density questions in [Erdős problem 839](https://www.erdosproblems.com/839) are separate.

The construction puts many dense intervals into a single stage. Each interval uses a periodic set with a few points deleted. A sum of consecutive terms in a periodic set has a divisor restriction depending on its length. As a result, one can protect a distant interval against all such sums while keeping most of that interval. We count the extra sums caused by deletions and joins separately.

## 1. Divisors in a short multiplicative interval

For $R$ large let $`\mathcal D_R`$ consist of the integers divisible by at least one integer $r$ in $`[R/2,2R]`$. This is a periodic set. Write $d$ for the fraction of a period occupied by a periodic set. We need only the elementary bound

```math
 d(\mathcal D_R)\ll\frac{1}{\log\log R}.
 \qquad (1)
```

Here is a proof to make the dependence on $R$ clear. Put $`y=R^{1/4}`$, $`L=\sum_{p\le y}1/p`$, and let $W(n)$ count distinct primes up to $y$ dividing $n$. We have $`L\ge \log\log y-O(1)`$ by expanding the finite Euler product, which dominates the harmonic sum through $y$, and taking logarithms.

On a uniform residue class modulo the product of these primes, $W$ has mean $L$ and variance at most $L$ by independence. Thus the integers with $`W(n)>3L/2`$ have density $`O(1/L)`$. For the remaining integers use the union bound over divisors $r$ in the specified interval. Conditional on $`r\mid n`$, write $n=rm$. In computing natural densities, $m$ is uniform modulo the same prime product. Hence the remaining density is at most

```math
 \sum_{R/2\le r\le 2R}\frac{1}{r}
 \mathbb P_m\big(W(rm)\le 3L/2\big).
```

Since $`1/r\le 2/R`$, this is bounded by an absolute constant times the corresponding probability with $r$ uniform in the interval, independently of $m$. For this $r$ we have $`\mathbb E(W(r)-L)^2\le L+O(y^2/R)`$. Indeed, expand the square and use $`\mathbb P(q\mid r)=1/q+O(1/R)`$ for each prime and each product of two distinct primes. The expected number of primes counted in both $W(r)$ and $W(m)$ is at most $`\sum_{p\le y}1/p^2+O(L/R)=O(1)`$. Except with probability $`O(1/L)`$, both counts are at least $`7L/8`$ and their overlap is at most $`L/8`$, by Chebyshev's and Markov's inequalities. Then $`W(rm)\ge 13L/8`$. This proves (1).

For integers $`q\ge1`$ and $e$, the set of $n$ with $`qn-e\in\mathcal D_R`$ has density at most $`q\,d(\mathcal D_R)`$. Modulo a period each congruence has at most $q$ preimages.

## 2. Consecutive sums of a periodic set

Let $P$ be a nonempty periodic subset of the integers of period $Q$ containing $h$ points per period. List it in increasing order as $`(b_j)_{j\in\mathbb Z}`$. Then $`b_{j+h}=b_j+Q`$, so $`c_j=h b_j-Qj`$ is integral and $h$-periodic. Write $`C=\sum_{j=0}^{h-1}c_j`$. If $`n=b_j+\cdots+b_{j+r-1}`$, then

```math
 2h^2n
 =r\big(hQ(2j+r-1)+2C\big)+e(j,r),
 \qquad
 e(j,r)=2h\sum_{t=0}^{r-1}c_{j+t}-2rC.
 \qquad (2)
```

The error is periodic in each argument with period $h$. Thus all such $n$ with $`R/2\le r\le 2R`$ lie in a union of at most $`h^2`$ sets of the form $`2h^2n-e\in\mathcal D_R`$. By (1) the union has density

```math
 \ll \frac{Q^4}{\log\log R}.
 \qquad (3)
```

A period for this union is the least common multiple of the positive integers through $`\lfloor 2R\rfloor`$. In particular there is no additional period cost from the old $Q$.

## 3. Choosing the intervals

Put $`T_0=2`$ and $`T_{n+1}=2^{T_n}`$. For a sufficiently large fixed integer $b$ put

```math
 d_1=1,\qquad d_i=T_{b+6i}\quad (i\ge2),
 \qquad Q_i=(2d_i)!.
```

Starting with $`P_1=\mathbb Z`$, we choose periodic sets $P_i$ of periods $Q_i$ and densities at least $`3/4`$. For each $`j\lt i`$ exclude from $P_i$ the union described after (2) for $P_j$ and $`R=d_i/d_j`$. Take all integers outside these exclusions. Each period divides $Q_i$, and the total excluded density is at most

```math
 \ll \frac{i\,((2d_{i-1})!)^4}{\log\log(d_i/d_{i-1})}.
```

This is uniformly below $`1/4`$ on increasing $b$. Indeed for $`s=b+6i`$, $`d_{i-1}\le T_{s-6}`$, the numerator is at most $`T_{s-3}`$ for large $s$ by $`m!\le m^m`$, and the denominator is at least a constant times $`T_{s-2}`$. These inequalities also cover $i=2$.

For any positive integer $X$ let $`I_i=[d_iX,2d_iX)\cap\mathbb Z`$. If a sum of $r$ consecutive members of $P_j$ lying in $I_j$ belongs to $I_i$ with $`j\lt i`$, then

```math
 \frac{d_i}{2d_j}\le r\le\frac{2d_i}{d_j}.
```

Consequently the sum cannot lie in $P_i$. This exclusion is independent of $X$.

## 4. Extending an arbitrary prefix

Call a finite or infinite increasing list admissible if none of its terms equals a sum of two or more consecutive terms. Suppose a finite admissible list $F$ has sum less than $X$. Append selected points in the first $k$ intervals in order. Write $`D=d_k`$ and $`H=2D`$. We prove that if

```math
 X\ge 2^{100D^3},
 \qquad (4)
```

then we can retain at least $`d_iX/2`$ points in each $I_i$ and keep the list admissible. The sum of the extended list will be less than $`X^3`$.

When handling $I_i$, start with $`P_i\cap I_i`$. First delete all sums of consecutive terms of the list built so far. If any candidates remain, fix the least one $u$ and further delete $u$ plus the sum of any nonempty suffix of that earlier list. This keeps $u$. Append all surviving candidates in order. The second deletion suffices because a sum in $I_i$ cannot use two terms from $I_i$, and a consecutive sum using just one new term and some earlier terms must use $u$. Positivity protects every earlier term. The intervals are disjoint and ordered because $`d_{i+1}>2d_i`$.

To bound the first deletion, note that a sum below $HX$ uses at most $H$ terms from the current stage. Write $`B=|F|<\sqrt{2X}`$ and let $E_j$ count all deletions from $`P_j\cap I_j`$.

* A sum wholly in $F$ is less than $X$. A sum crossing from $F$ into the stage is specified by a suffix of $F$ and at most $H$ new terms, giving at most $BH$ possibilities.
* Within the stage, at most $`kH^2`$ consecutive blocks of length at most $H$ cross a boundary between earlier intervals. At each boundary specify the number of terms taken on either side.
* Inside an earlier interval $I_j$, any sum of terms still consecutive in $P_j$ is already excluded by Section 3. Otherwise the block straddles a deleted point of $P_j$. At most $`H^2`$ blocks of length at most $H$ straddle any particular deleted point, again by choosing the counts to its left and right.

The second deletion costs at most $`B+H`$ points, since an earlier suffix contains only stage terms or contains a suffix of $F$ and the entire stage so far. Thus

```math
 E_i\le BH+H^2\left(k+\sum_{j\lt i}E_j\right)+B+H.
```

In particular $`1+B+\sum_{j\le i}E_j\le(10H^3)^i(1+B)`$ by induction, since $`k\le D`$. Under (4) this is below $`X/8`$ for $`i\le k`$. For example $`D\log_2(80D^3)+5\le 50D^3`$. Also $`Q_i\le(2D)!\le X/8`$. Counting whole periods gives at least $`3d_iX/4-Q_i`$ initial candidates. This proves the promised retention and in particular ensures the first deletion never empties an interval. The new total is below $`X+(2DX)^2\lt X^3`$.

## 5. One infinite sequence and all cutoffs

Set $`X_t=2^{3^t}`$. Start from the empty list at the first integer $t$ with $`3^t\ge100`$. At each stage take $X=X_t$ and

```math
 k(t)=\max\{k:100d_k^3\le 3^t\}.
```

The next scale is $`X_{t+1}=X_t^3`$, so Section 4 applies indefinitely. Every forbidden relation would already occur in a finite prefix. Each interval contributes between $`1/4`$ and $1$ to the reciprocal sum.

For large $t$ and $`X_t\le x\lt X_{t+1}`$, we have $`\log\log x\asymp t`$. Also $`k(t)=O(\log^* x)`$ since $`d_{k(t)}\le X_t`$. For the other direction set $`u=\lfloor t/2\rfloor`$ and $`m=k(u)`$. By maximality, $`3^u<100d_{m+1}^3`$. Thus

```math
 x\lt X_{t+1}\le 2^{9(3^u)^2}
 \le 2^{90000d_{m+1}^6}
 \le T_{b+6(m+1)+2}
```

for large $t$, giving $`\log^* x=O(m)`$. The completed stages from $u$ through $`t-1`$ contribute at least $`(t-u)m/4`$, and all stages through $t$ contribute at most $`(t+1)k(t)`$. These bounds give the theorem, including cutoffs in the gaps.

The [source audit and verification notes](reciprocal-sources.md) separate the question after (20) from the two density questions.
