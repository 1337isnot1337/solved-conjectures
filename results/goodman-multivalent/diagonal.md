# Coefficients just above the degree in the Lyzzaik–Styer problem

[Goodman project](README.md) · [Inverse comparison](deletion.md) · [Sources](audit.md)

## Theorem

Let $`f=z+O(z^2)`$ be univalent in the unit disk and let $`P`$
be a polynomial of degree at most $`p\ge1`$. Write
$`P(f)=\sum b_n z^n`$. For each $`n=p+1,p+2,p+3`$,

```math
 |b_n|\le\sum_{k=1}^p C_{p,k}(n)|b_k|,
 \qquad
 C_{p,k}(n)=\frac{2k(n+p)!}{(p+k)!(p-k)!(n-p-1)!(n^2-k^2)}.
\tag{1}
```

There is also a range growing linearly with $`p`$ for the first
column, that is, the coefficient of $`b_1`$ when expressing $`b_n`$
as a linear combination of the initial coefficients. For every
fixed $`c\lt(3-\sqrt5)/2`$ and all sufficiently large $`p`$, this
multiplier has modulus at most $`C_{p,1}(n)`$ throughout
$`p\lt n\le(1+c)p`$. The finite criterion below is more precise.
All bounds are sharp at $`K=z/(1-z)^2`$. These statements concern
polynomial compositions and leave the [general multivalent
problem](audit.md) open.

## 1. Pairing from above

Rotate so $`a_2=[z^2]f=2A\ge0`$. Let $`H=-f^{-1}(-v)`$ and
$`D_{j,k}=[v^j]H^k`$. A superscript $`K`$ denotes the Koebe value.
As in [Section 4 of the linear bound](linear.md), the multiplier
of $`b_k`$ is $`(-1)^{p-k}J_{p,k}`$, where

```math
 J_{p,k}=[z^n]\sum_{j=k}^p(-1)^{p-j}D_{j,k} f^j
        =[z^n]\sum_{j=p+1}^n(-1)^{j-p-1}D_{j,k} f^j .
```

The second equality follows from $`H(-f(z))=-z`$ and $`n>k`$.
The Koebe value is $`C_{p,k}(n)`$ by the telescoping calculation
in the [earlier proof](https://github.com/1337isnot1337/solved-conjectures/blob/e9b836673b84184da19f6e468d6adcf34fb24ab0/research/goodman-multivalent/large-indices.md#1-alternating-weights).

Pair terms starting at $`j=p+1,p+3,\ldots`$. A final unpaired
positive term is bounded by its Koebe value by the inverse estimate
and Bieberbach. This alone proves the case $`n=p+1`$.
For each pair put

```math
 r=n-j,\quad L=j+1-k,\quad
 t=\frac{L-1}{2j+1},\quad M=1+2t,\quad N=\frac1{1-t}.
```

For $`1\le r\le j`$, a sufficient condition for the pair to be
bounded in modulus by its Koebe value is

```math
 \frac{j(j+1)r}{L(j+2-r)(j+1-r)}\frac{M+1/\sqrt r}{N}\le1 .
\tag{2}
```

To prove it, use $`u_i=([z^i]f)/i`$, so $`u_1=1`$, $`u_2=A`$
and $`|u_i|\le1`$. Put $`w(x)=\prod_i x_i`$, $`u(x)=\prod_i u_{x_i}`$
for any ordered composition $`x`$ of $`n`$. Write $`\xi_{j-k}=D_{j,k}/D^K_{j,k}`$
and $`d(v)=1-\Re v`$. For a unit number $`\eta`$ the loss of the
term of index $`j`$ from its Koebe value, after multiplication by
$`\eta`$ and taking real parts, is

```math
 D^K_{j,k}\sum_{x:\, \mathrm{length}(x)=j} w(x)d(\eta \xi_{L-1}u(x)).
```

For the pair we require that the loss for $`j+1`$ be at most this
quantity, for every $`\eta`$.

In a composition $`y`$ of length $`j+1`$, let $`a`$ parts be ones
and $`h`$ parts be twos. Its excess over the length is $`r-1`$,
so $`a\ge j+2-r\ge2`$ and $`h\le r-1`$. Merge two ones to make
a two, obtaining a composition $`x`$ of length $`j`$.
Then $`w(x)=2w(y)`$, $`u(x)=A u(y)`$. The
[deletion comparison](deletion.md) with the $`h`$ twos taken out
of $`u(y)`$ gives

```math
 d(\eta\xi_L u(y))\le
 (M+1/\sqrt{h+1})d(\eta\xi_{L-1}u(x)).
```

Group all permutations of the parts. For this fixed multiset of
$`y`$, the number of orders divided by the number for $`x`$ is
$`(j+1)(h+1)/(a(a-1))`$, by the multinomial formula. Distinct
multisets give distinct merged multisets. Also

```math
 \frac{D^K_{j+1,k}}{D^K_{j,k}}=\frac{2j}{L N}.
```

Thus the multiplier comparing the two groups of losses is at most

```math
 \frac{j(j+1)}{L N}\frac{(h+1)M+\sqrt{h+1}}{a(a-1)}.
```

Condition (2) bounds this by one. Any unused groups on the
positive side have nonnegative loss. This proves the criterion.

## 2. Consequences

When $`n=p+2`$ the only pair has $`r=1`$ and $`L=p+2-k\ge2`$.
Since $`(M+1)/N=2(1-t^2)\le2`$, (2) holds in every column.

For the first column, $`L=j`$ and $`t=(j-1)/(2j+1)`$.
If $`p\ge2`$ it suffices to test (2) at $`j=p+1`$.
Indeed for $`j\ge3`$ the parameter $`t`$ increases from a value
above $`1/4`$, so both $`M/N=1+t-2t^2`$ and $`1/N`$ decrease.
The factors $`j/(j+1-r)`$ and $`(j+1)/(j+2-r)`$ decrease weakly
with $`j`$ for fixed $`r\ge1`$. Decreasing $`r`$ can only help,
as $`rM+\sqrt r`$ increases with $`r`$.

At $`n=p+3`$ this tests $`r=2`$. For $`p\ge4`$ the largest ratio
occurs at $`j=5`$, where (2) has left side

```math
 \frac{6\cdot2}{5\cdot4}\frac7{11}
 \left(\frac{19}{11}+\frac1{\sqrt2}\right)\lt1.
```

For $`p=1,2,3`$ we have Bieberbach and the [quadratic](quadratic.md)
and [cubic](cubic.md) estimates. This proves the first column at
all three gaps for every degree. For the asymptotic first-column
assertion take $`0\lt c\lt(3-\sqrt5)/2`$ and
$`r=\lfloor cp\rfloor-1`$, $`j=p+1`$. The left side of (2)
tends to $`c/(1-c)^2\lt1`$, as required.

## 3. All columns at the three gaps

Use the [first-column recursion from the earlier handoff](https://github.com/1337isnot1337/solved-conjectures/blob/86f2dc9d568143fb8cb2a0231fbe38b17578133e/research/goodman-multivalent/first-column.md).
Here it is important that the gap does not increase. For
$`g=f^{-1}`$ and Taylor truncation $`T_p`$ through degree $`p`$, set

```math
 R_{p,k}=(-1)^{p-k+1}\left(z^k-(T_p(g^k))(f)\right).
```

It vanishes through degree $`p`$ and has coefficient $`J_{p,k}`$
at higher indices. For $`k\ge2`$ put $`l=p-k+1`$. By multiplying
$`g`$ and $`g^{k-1}`$ before truncation,

```math
 R_{p,k}=z^{k-1}R_{l,1}+
 \sum_{i=1}^l D_{i,1} f^i R_{p-i,k-1}.
```

Indeed only the first $`l`$ terms of $`g`$ contribute to the
truncated product. Subtracting and adding $`z^{k-1}(T_l g)(f)`$
gives the displayed signs.
At index $`p+s`$, the first term uses gap $`s`$ and each summand
uses gaps at most $`s`$ since $`f^i`$ starts at index $`i`$.
Induct on $`k`$ simultaneously for $`s=1,2,3`$ and all degrees.
Bieberbach, the inverse bound and the induction hypothesis majorize
every product by its Koebe counterpart. Those counterparts have
nonnegative coefficients and sum to $`R^K_{p,k}`$. This proves (1).

The initial coefficients can be prescribed independently since the
matrix of the powers through degree $`p`$ is triangular with diagonal
one. This gives sharpness separately for each column. No independent
review or Lean verification is claimed.
