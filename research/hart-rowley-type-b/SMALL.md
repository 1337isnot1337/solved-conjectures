# Exact signs with few transpositions and minority fixed points

Use $`P=P_{m,a,b}`$ as defined in the [class recurrence](README.md).
Assume $`a\ge b`$ by reversal and put $`p=m+b`$. We prove the following
parts of the induction on the rank $`n=2m+a+b`$.

* All $`n\lt 112`$.
* All $`p\le14`$, with no rank restriction.

When $`m=0`$ or $`b=0`$ use the boundary reductions in the class recurrence.
The remaining discussion has $`m,b\ge1`$.

## 1. A direct case and the finite part

If $`m=b=1`$ the domino in the tiling formula (2) has larger position
$`j\in\{1,\ldots,a+2\}`$. The only negative singleton can be at any
position from zero to $`a+2`$ except $`j-1,j`$. Consequently, with
$`S_j=\{0,\ldots,a+2\}\setminus\{j-1,j\}`$,

```math
 [q^k](1-q)P=\sum_{j=1}^{a+2}
       \big(\mathbf 1_{k\in S_j}-\mathbf 1_{k-2j\in S_j}\big).
```

For $`0\le k\le a+2`$ the positive count is at least $`a`$ and the
subtracted count is at most $`\lfloor (a+2)/2\rfloor\le a`$. Beyond
this range only the subtracted count can be nonzero.

[check_finite.py](check_finite.py) computes (1) directly in increasing
rank for all $`n\lt 112`$ and also for $`p\le14,\ a\lt 224`$. The latter
condition implies $`n\le251`$. Each child either occurs in the table for
one of the preceding two ranks or is the reversal of such a polynomial.
Indeed deleting a singleton cannot increase either the smaller or the
larger of the two fixed point counts. At each step we verify the degree,
endpoint positivity and class size, and scan the integer coefficients
through a weak rise and then a weak fall. If the scan stops early, the
check fails. There are 76,832 arrays including rank zero, containing
185,590,594 coefficients and accounting for 152,068 classes with
reversals included.

## 2. Controlling the right tail

It remains to take $`3\le p\le14`$ and $`a\ge224`$. Denote
$`c_k=[q^k]P`$, extended by zero, and $`\Delta c_k=c_k-c_{k-1}`$.
We first give an upper cutoff $`Z`$ such that $`\Delta c_k\le0`$
whenever $`k/a\ge Z`$.

In (2) fix the tiling and all the signs. The resulting summand is a
shifted product of intervals, symmetric and unimodal about its center.
Indeed multiplying by $`[h]`$ preserves symmetry with the center moved
by $`(h-1)/2`$. It preserves unimodality since the new first differences
are $`c_k-c_{k-h}`$. They are nonnegative when both indices are on the
rising side of a mode, nonincreasing as the indices straddle the mode,
and nonpositive when both are on the falling side.

If $`j`$ is the larger position of a domino, its interval contributes
$`j-1/2`$ to the center. This is $`1/2`$ plus the number of sites
remaining after that deletion. Each negative singleton contributes
the number of later positive singletons plus twice the number of
later dominoes, as in (1). Hence the center is at most

```math
 \frac m2+2\binom m2+ma+2mb+ab
       =(m+b)a+m^2-\frac m2+2mb.
```

In particular a domino and a negative singleton contribute one or two
according to which is deleted first. A symmetric unimodal sequence has
nonpositive first differences at indices at least its center plus
$`1/2`$. Summing gives the valid cutoff

```math
 Z=m+b+\frac{2m(m+2b)-m+1}{2\cdot224}.
```

For $`m=1,\ b\ge7`$ we use the sharper cutoff $`Z=b`$. Each of the three
branches of (1) is unimodal by induction and the interval observation.
For a finite unimodal distribution with mode $`M`$, mean $`u`$ and
variance $`W`$, one has $`(M-u)^2\le3W`$. Indeed its superlevel sets
are intervals containing $`M`$, giving a mixture of uniform laws on
such intervals. On $`[L,R]\cap\mathbb Z`$ the squared distance of the
mean to $`M`$ is at most $`(R-L)^2/4`$, bounded by three times the
variance $`((R-L+1)^2-1)/12`$. Apply convexity and total variance.

For the three branches let $`u`$ be the child mean plus respectively
$`0,a+2,n-3/2`$. Let $`W`$ be the child variance plus zero except
for the last branch where we add $`((2n-2)^2-1)/12`$. For each
$`7\le b\le13`$ the function `check_tail` in
[check_small.py](check_small.py) substitutes $`a=224+y`$ in the moment
formulas and checks that both $`ba-u`$ and $`(ba-u)^2-3W`$ have
nonnegative coefficients and positive constants. Thus every branch
mode is below $`ba`$.

## 3. Rational expansion with a variable positive fixed point count

We adapt the method of [the small-excess calculation for Kurşungöz](https://github.com/1337isnot1337/solved-conjectures/blob/cf249ff037cedc786a45d7a0e90f3eb0ade44dc9/research/kursungoz-generalized-q-bessel/SMALL.md)
to the signed recurrence. The variable called $`s`$ in the checker
is $`a`$ in this note. For fixed $`m,b`$ and arbitrary $`a\ge0`$ compute

```math
 (1-q)^m P_{m,a,b}(q)=
     \sum_{j,d} q^{ja}\binom{a+d}{d}R_{j,d}(q).
\tag{S1}
```

The initial entry for $`m=b=0`$ is $`R_{0,0}=1`$. Subtract the first
branch in (1) and sum over positive fixed point counts $`t=0,\ldots,a`$.
In each of the other two branches insert the child's (S1) at $`t`$.
The remaining factors are as follows, with $`w=q^t`$.

| Child parameters | Factor |
| --- | --- |
| $`m,b-1`$ | $`q^{2m} w`$ |
| $`m-1,b`$ | $`1-q^{2(2m+b)-2}w^2`$ |

The subtraction of the term at count $`-1`$ contributes zero. Multiply
the child term indexed by $`j,d`$ by each monomial $`f(q)w^\ell`$.
It suffices to multiply its rational part by $`f`$ and by the sum below,
where $`z=q^{j+\ell}`$.

```math
 \sum_{t=0}^a \binom{t+d}{d}z^t=
 \begin{cases}
  \displaystyle\binom{a+d+1}{d+1},&z=1,
  \\ \displaystyle(1-z)^{-d-1}-
     z^{a+1}\sum_{i=0}^d\binom{a+i}i(1-z)^{-(d-i+1)},&z\ne1 .
 \end{cases}
```

The second line subtracts the tail of the binomial series. At degree
$`a+1+r`$ that tail has coefficient
$`\sum_i\binom{a+i}i\binom{r+d-i}{d-i}=\binom{a+1+r+d}d`$.
This explains the indices and terms collected by `coeff`. By induction
$`j+\ell\le2m+b`$. All rational denominators come from powers of
$`1-q^h`$ with $`1\le h\le2m+b`$. As an extra check, after clearing
denominators the full formula (S1) is compared to (1) at
$`a=0,1,3,223`$ for each of the 90 pairs.

## 4. Rigorous bounds on coefficients

For difference order $`i=1,2`$ reduce $`(1-q)^{i-m}R_{j,d}=U/D`$.
The function `principal` supplies rational polynomials $`M,E`$ with

```math
 \left|[q^t]U/D-M(t)\right|\le E(t)\qquad(t\in\mathbb Z_{\ge0}).
\tag{S2}
```

Here are its operations.

1. Add the largest absolute coefficient of the polynomial part to the
   constant of $`E`$ and let $`U_*`$ be the remaining numerator.
2. For each exact root order $`h`$ occurring in $`D`$, take the full power
   $`f=\Phi_h^r`$ of the cyclotomic factor, using $`\Phi_1=1-q`$.
   Let $`B`$ be the residue of $`U_*(D/f)^{-1}`$ modulo $`f`$. The code
   checks exhaustion of $`D`$ and exact reconstruction
   $`U_*=\sum B(D/f)`$. Write $`B/f=A/(1-q^h)^r`$ by multiplying
   $`B`$ by $`((1-q^h)/\Phi_h)^r`$. Then $`\deg A\lt hr`$.
3. On residue class $`t\equiv l\bmod h`$, $`0\le l\lt h`$, the contribution
   is the polynomial
   $`\sum_{u=0}^{r-1}[q^{l+uh}]A(q)\binom{(t-l)/h-u+r-1}{r-1}`$.
   If $`(t-l)/h\lt u`$ the upper argument is an integer from zero to
   $`r-2`$, so the binomial polynomial gives zero, as required.
4. Keep the order-one contribution in $`M`$. For each other order add
   to each coefficient of $`E`$ the maximum absolute value of that
   coefficient over the $`h`$ residue polynomials. This gives (S2) for
   nonnegative arguments.

In the optional sharper second-difference test with $`p=3`$ and
$`5/4\le k/a\lt 2`$, the argument $`t=k-ja`$ is at least $`a/4`$ for
$`j=0,1`$, the only active indices. All discarded polynomial parts
have degree at most four, checked explicitly, so their error is zero.
The contribution from $`h=2`$ is retained exactly in $`M`$ using each
of the four possibilities for the parities of $`k,a`$. The test must
succeed for all four.

## 5. The sign test

Write $`z=k/a`$. Give the following labels to successive intervals
in increasing $`z`$, requiring that the labels be nondecreasing.

| Label | Inequality |
| --- | --- |
| 0 | $`\Delta c_k\ge0`$ |
| 1 | $`-\Delta^2c_k\ge0`$ |
| 2 | $`-\Delta c_k\ge0`$ |

The first differences are initially nonnegative, then nonincreasing,
then nonpositive. Any of the parts may be empty. This suffices for
unimodality. Label the right tail from Section 2 by 2.

For $`u\le z\lt u+1`$, with $`u`$ a nonnegative integer, use precisely
the indices $`j\le u`$ in (S1). For a requested sign $`\epsilon`$ and
difference order $`i`$, (S2) gives the lower bound

```math
 \sum_{j\le u,d}\binom{a+d}{d}
 \big(\epsilon M_{j,d}(k-ja)-E_{j,d}(k-ja)\big)
```

with the corresponding order-$`i`$ polynomials. In particular the
contribution starting at an integer endpoint is included on its right.

* On $`0\le z\le1/4`$ certify label 0. For $`k\lt 32`$ compute the
  coefficients of the rational functions exactly by series division.
  Check nonnegativity coefficientwise after substituting $`a=224+v`$.
  For $`k\ge32`$ substitute $`k=32+w,\ a=4(32+w)+v`$ in the lower
  bound and check coefficientwise nonnegativity in $`v,w`$.
* On $`1/4\le z\lt Z`$ split at integer boundaries. In each lower bound
  substitute $`k=az`$, then $`a=224+v`$. To certify a label on
  $`[l,h)`$ show every coefficient of $`v`$ is nonnegative there.
  For such a coefficient polynomial in $`z`$, substitute $`z=l+w`$
  and use Horner's rule from highest degree to lowest. If the
  previous lower bound is $`r`$ and the next coefficient is $`c`$,
  the new lower bound is $`c+\min(0,r)(h-l)`$. This is `good`.
  Test the allowed labels in order, using the optional sharper test
  for label 1 when applicable. If needed bisect, finishing the left
  interval before starting the right. Failure at depth seven would
  reject the certificate.

All 90 pairs with $`m,b\ge1,\ 3\le m+b\le14`$ pass. The rational
identities give signs on infinitely many profiles, with the finite
array computation used only in the ranges specified in Section 1.
