# One intersection digit for the two leading powers

Let $`q=p^m`$ with $`p\ge5`$ prime and $`m\ge2`$. Consider the graph on two copies of $`\mathbb F_q^4`$ with

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y).
```

Here $`g`$ can be any function. This is the [proper odd extension problem following Theorem 1 of Hughes](https://mathdiscoveries.org/static/papers/generalized-quadrangle-c8-lift/2026-12-13-v8/generalized-quadrangle-c8-lift-2026-12-13-v8-paper.pdf#page=2).

Assume no simple eight-cycle exists. Let $`d=(p-1)/2`$ and $`L=(q-1)/2`$. As in the [common final run argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/reverse.md), subtract a reference column and choose an output Frobenius rotation for which the largest ordinary point exponent $`N`$ has top digit greater than $`d`$. Let $`D`$ be the largest ordinary direction exponent of the coefficient of $`x^N`$. Both powers are strictly between $`L`$ and $`q-1`$.

Read from the most significant position until just before a digit in either power is below $`d`$. Denote the length of this common run by $`s\ge1`$, put $`P=p^s`$, $`Q=q/P`$ and write

```math
N=nQ+N_0,\qquad D=m'Q+D_0,\qquad
0\le N_0,D_0\lt Q.
```

The quoted argument and [its companion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/covered.md) give $`n,m'\lt P-1`$. Each of their $`s`$ digits is at least $`d`$. Write the low-to-high digits as $`d+a_i,d+b_i`$.

**Theorem.** In this order the two digit lists must be

```math
(d+a,2d,\ldots,2d),\qquad (d+b,d,\ldots,d)
```

where $`a,b\gt0`$, $`a+b\le d`$. In addition

```math
R(a,b)=\frac{(2a+2b)!\,a!\,b!}{(2a)!\,(2b)!\,(a+b)!}
=(-1)^{ds}\quad\text{in }\mathbb F_p.
\tag{1}
```

**Corollary.** Every such graph contains a simple eight-cycle for every proper extension of characteristic five, seven, eleven or thirteen.

## 1. An identity allowing carries

For every even $`K`$ with

```math
2\max(N,D)-(q-1)\le K\le q-1
\tag{2}
```

we claim

```math
\sum_{\substack{0\le j\le K\\j\ \mathrm{odd}}}
\binom Nj\binom N{K-j}\binom Dj\binom D{K-j}
=(-1)^{K/2}\binom NK\binom D{K/2}.
\tag{3}
```

Indeed, use both totals equal to $`K`$ in the second path family of [the two-power argument, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md). The ordinary total degree first fixes the two point powers at $`N`$, then the two direction powers at $`D`$. The specified exponents fit because of (2), so a term undergoing reduction cannot contribute. We allow all internal carries. The pairing requires the total weight of terms with odd direction index to equal the weight of those where that odd index coincides with the point index. This is an ordinary equality of indices because both indices are between one and $`q-2`$.

We have $`\binom{2N}K=\binom{2D}K=0`$, as the tops are at least $`q`$ and after subtracting $`q`$ are less than $`K`$. The sum of the point weights over indices strictly between zero and $`K`$ is therefore $`-2\binom NK`$. The sum of odd direction weights is $`-(-1)^{K/2}\binom D{K/2}/2`$ by expanding $`(1-z)^D(1+z)^D`$. Their product gives (3).

We use multiples of $`Q`$. On the left the two coincident indices $`j,K-j`$ have low blocks at most $`\min(N_0,D_0)\le(Q-1)/2`$ by the digit rule and the definition of the common run. Their sum cannot carry across this boundary, so both are multiples of $`Q`$. On the right the low blocks of $`K,K/2`$ are zero as well.

## 2. All digits at full total

Take $`K=q-Q`$. The slack criterion for subtracting a further amount $`E\ge0`$ from this $`K`$ in (2) is

```math
2(q-1-N),\ 2(q-1-D)\ \ge\ Q-1+E .
\tag{4}
```

It holds for $`E=0`$ since each exponent has a nonmaximal digit in the run. In (3) the right side is zero since $`n\lt P-1`$. In the run every target digit is $`p-1`$, so the coincident indices have no carries, starting from the low block. Since $`p`$ is odd, the sum over odd indices is half the difference of two products. These use at each position the ordinary and alternating sums of the local weights on the left of (3), respectively. The two products are equal.

At one digit abbreviate its excesses by $`a,b`$, set $`c=a+b`$ and index its first split digit by $`j=d+t`$. The point weight is proportional to $`(-1)^t\binom{2a}{a+t}`$ by consecutive ratios. The same formula with $`b`$ gives the direction weight. The nonzero proportionality factors are the same for both sums. Thus, up to this common factor, the ordinary and alternating sums are

```math
S=\binom{2c}c,\qquad
A=(-1)^d\sum_t(-1)^t\binom{2a}{a+t}\binom{2b}{b+t}
=(-1)^d\frac{(2a)!(2b)!}{a!b!c!}.
\tag{5}
```

For completeness the alternating identity is integral. The sum without $`(-1)^d`$ is the constant term of $`(1+z)^a(1+1/z)^a(1-z)^b(1-1/z)^b`$. Integrating on the unit circle gives $`4^c(2/\pi)\int_0^{\pi/2}\cos^{2a}t\sin^{2b}t\,dt`$, which evaluates to the displayed factorial quotient by integration by parts. Its denominator is prime to $`p`$ because $`c\le2d`$.

Every alternating sum is nonzero, so each $`S`$ must be nonzero too. This forces $`a_i+b_i\le d`$ at every digit. Thus each position is either a pair $`(2d,d)`$ or $`(d,2d)`$ of actual digits, called regular below, or has both digits strictly below $`2d`$.

## 3. Only one position can differ

If two positions have both digits nonmaximal, reduce their target digits to $`p-2`$ and leave all others full. Condition (4) holds since each exponent has slack of at least one digit unit at both positions. At the changed positions each split digit is at most $`p-2`$, so a carry out is still impossible. The right side of (3) vanishes because the lower changed position in $`K/2`$ has digit $`p-1`$, above its direction digit. The local alternating sum at either changed position vanishes by reflection about an odd total.

The ordinary sum at a changed position is nonzero. Indeed the paired point polynomial

```math
\sum_j\binom{d+a}j\binom{d+a}{p-2-j}z^j
```

is proportional to $`z^{d-a-1}(1-z)^{2a}(1+z)`$. Its least degree is $`d-a-1`$, and the coefficients at $`(z-1)^u`$ for $`u\lt2a`$ vanish since they are $`\binom{d+a}u\binom{2d+2a-u}{p-2-u}`$. Symmetry gives the factor $`1+z`$. Multiplying by the analogous polynomial for $`b`$ and taking the coefficient of $`z^{p-2}`$ gives the local ordinary sum. Up to the nonzero scalars it is

```math
[z^{c+1}](1-z)^{2c}(1+z)^2
=(-1)^c\frac{2}{c+1}\binom{2c}c \ne0.
```

The ordinary product is therefore nonzero, a contradiction. At most one position is exceptional.

At any regular position the full-total local ordinary and alternating sums are $`1,(-1)^d`$, since only $`j=d`$ contributes. Reducing its total by two changes the only possible weights to

```math
\binom d2,\quad d^2,\quad\binom d2
\qquad(j=d-2,d-1,d).
```

No carry is possible there as both split digits are at most $`d`$. The ordinary sum becomes $`d(2d-1)=1`$ in the field, while the alternating sum becomes $`(-1)^d(-d)=(-1)^d/2`$. Hence the left side of (3) becomes one quarter of the original nonzero ordinary product.

If every position is regular, the top pair is $`(2d,d)`$ because the point digit there is large. Some lower pair is $`(d,2d)`$ since $`n\lt P-1`$. Reduce its total by two. Here (4) holds from the middle point digit there and the middle direction digit above. The right side of (3) is zero unless $`p=5`$ and this is the sole position with point digit $`d`$. In that exception the right side is $`(-1)^{2s-1}\binom41=1`$, different from $`1/4`$. Thus an exceptional position exists.

If a regular position is below the exception, reduce its total by two. Now (4) holds because both exponents have a nonmaximal digit higher up. The unchanged exception forces the right side of (3) to be zero, impossible. If a pair $`(d,2d)`$ occurs above the exception, then the top pair is $`(2d,d)`$ and the same reduction works at $`(d,2d)`$. We conclude that the exception is lowest and every position above it has pair $`(2d,d)`$. Formula (1) follows from (5) and equality of the two products at the full total.

## 4. Excluding a middle digit at the exception

Write $`a,b`$ for the two remaining excesses. When one is zero, (1) gives $`ds`$ even.

If $`a=0`$, the exception is below a regular position since the point digit at the top is large. Reduce the exceptional total by two, valid by the middle point digit there and the middle direction digit above it. Only $`j=d-1`$ at the exception gives odd global index among the possible $`d-2,d-1,d`$. Its weight is nonzero, whereas the right side of (3) is zero for $`p\ge7`$. For $`p=5`$ we get $`\binom21^2\binom{2+b}1^2=1`$ on the left and $`-(2+b)`$ on the right for $`b=0,1`$, again different.

Suppose $`b=0`$ and $`a\gt0`$. Then $`D_0\gt(Q-1)/2`$ because $`D\gt L`$ and all digits of $`m'`$ are $`d`$. Thus the top digit of $`N_0`$ is below $`d`$. At $`p=7`$, decrease the exceptional total by two, valid even if $`a=d-1`$ since $`2N_0\lt Q`$. Then (3) requires

```math
\binom{3+a}2^2\binom32^2=-\binom{3+a}4\binom32 ,
```

which fails at both $`a=1,2`$.

For all other primes use the first path family. Take the least point totals $`2a_i`$ on the common run and zero on the prefix. For the direction exponent use zero on the common run, the greatest totals $`2d`$ in the final run of $`D_0`$ and zero before that. As in [the reverse comparison, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/reverse.md), rotate the extracted identity so the common run is low. All positive point indices $`j,k`$ have $`j+k=X=\sum_i2a_i p^i\lt P`$, and the direction indices $`r,l`$ are multiples of $`P`$ with $`r+l=2h\lt q-1`$. The sum of the positive point weights is $`-2\binom nX\ne0`$. Write $`B`$ for the direction exponent in the high block after erasing its prefix, and $`c=h/P`$. Its full weights $`g_v=\binom Bv\binom B{2c-v}`$ sum to zero, since at least one retained digit exceeds $`d`$.

The normalized pairing in this case is $`1+[r\ \mathrm{even}]`$. Indeed for $`0\lt i\lt P`$ and $`z`$ a multiple of $`P`$, $`|z|\lt L`$, the field sum in [the integer formulas](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/medium.md) is

```math
I(i,z)=(-1)^i\binom{(P-1)/2}i-[z\le0] .
```

The sum of products gives $`[r\gt h]+[l\gt h]+[r=h]=1`$. The product of sums gives the even indicator since $`r/2,l/2`$ are multiples of $`P`$ for even indices. Thus the required zero moment reads

```math
0=-2g_0+\left(\tfrac12(-1)^c\binom Bc-2g_0\right).
```

The middle binomial is nonzero, hence $`g_0\ne0`$. The greatest totals force every retained digit of $`B`$ to be maximal. Now $`(-1)^c\binom Bc=g_0=1`$, requiring $`1=8`$ in the field, already excluded. This proves the theorem.

## 5. Four characteristics

For $`1\le b\le a`$ one has

```math
R(a,b)=\prod_{i=1}^b\frac{2a+2i-1}{2i-1}.
```

By symmetry use this order just to test (1). When $`b=1`$, $`R=2a+1`$ lies between $`3`$ and $`p-2`$, excluding both signs. For $`b\ge2`$, $`a+b\le d`$ gives no cases for $`p=5,7`$. For $`p=11`$ the pairs $`(2,2),(3,2)`$ give $`8,-1`$. For $`p=13`$ the pairs $`(2,2),(3,2),(4,2),(3,3)`$ give $`3,8,7,2`$.

In the surviving characteristic-eleven case decrease the exceptional digit of the total by two to eight. This meets (4) since both excesses are at most three. Here $`ds`$ is odd, $`d=5`$ and the exceptional split digit must be odd. Summing at $`j=1,3,5,7`$ gives $`2(8-2)=1`$ in the field. The right side of (3) is $`2`$ for point excess three and zero for point excess two. This proves the corollary.

These results do not by themselves settle the unrestricted higher-prime case, the full construction problem of Lazebnik and Wang, or [Erdős problem 572](https://www.erdosproblems.com/572).
