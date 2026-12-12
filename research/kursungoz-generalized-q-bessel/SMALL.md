# Exact signs for small excess

This proves the direct cases in the [coverage table](PROOF.md).
The [checker](check_small.py) uses integer and rational polynomials.
In this note $`s`$ is the number of fixed points and $`A`$ lists only the
nonsingleton lengths. Write $`n=\sum_{a\in A}a`$, $`p=n-|A|`$,
$`C_{A,s}=C_{A\cup 1^s}`$ and $`\Delta c_k=c_k-c_{k-1}`$ with zero
extension. The variable of the generating polynomials is $`q`$.

## 1. Elementary cases and finite checks

If $`p=0`$ then $`C_{A,s}=1`$. For $`p=1`$ the only shape gives
$`\sum_{j=1}^m[j]`$, with weakly decreasing coefficients, where
$`m=s+|A|`$. For $`p=2`$ the shapes $`(3)`$ and $`(2,2)`$ respectively give

```math
 \sum_{j=1}^m [j][j+1],\qquad
 \sum_{1\le j\lt k\le m}[j][k+1].
```

Indeed choose the positions of the nonsingletons in the order in (1)
of the main proof, numbering from the end. In both cases multiplying
by $`(1-q)^2`$ gives nonpositive coefficients at degrees $`1,\ldots,m`$.
In the first sum each positive term at such a degree $`2j+1`$ is offset
by the negative term from the first factor of index $`2j+1`$.
In the second sum each positive term at degree $`t=j+k+1\le m`$
can be paired injectively with the negative term from the pair
$`(j,t-1)`$ at degree $`t`$. All individual centers are below $`m`$,
so first differences are nonincreasing up to $`m`$ and nonpositive
thereafter.

For $`1\le p\le11`$, $`0\le s\le95`$ and for $`12\le p\le19`$,
$`0\le s\le25`$, the function $`\mathrm{finite}`$ checks the coefficient
arrays directly. This includes the finite ranges needed in the table
because $`n\ge p+1`$. Enumerate partitions of $`p`$ and add one to every
part to get the shapes. In order of increasing $`s`$ and then increasing
$`p`$ compute

```math
 C_{A,s}=C_{A,s-1}+
 \sum_{a\ {\rm distinct\ in}\ A}C_{A-a,s}\prod_{h=1}^{a-1}[s+n-h]
\tag{S1}
```

for nonempty $`A`$, starting with $`C_{A,-1}=0`$ and
$`C_{\varnothing,s}=1`$ for $`s\ge0`$. All children are available
by that order. The checker verifies the total at one, nonnegativity
and a weak rise followed by a weak fall, allowing either part to be
empty. It checks 67,816 profiles with 29,031,184 coefficients.

## 2. A rational formula for arbitrary $`s`$

Now take $`3\le p\le11`$ and $`s\ge96`$. For each shape compute finite
rational functions $`R_{j,d}(q)`$ such that

```math
 (1-q)^p C_{A,s}=\sum_{j,d}q^{js}\binom{s+d}{d}R_{j,d}(q).
\tag{S2}
```

This identity holds even for $`s\ge0`$. Start from $`R_{0,0}=1`$ for
the empty shape. Sum (S1), after subtracting its first term, from
singleton count $`0`$ to $`s`$. For a branch $`a`$ the extra factor after
cancelling the box denominators is

```math
 \prod_{h=1}^{a-1}(1-wq^{n-h})=\sum_\ell w^\ell F_\ell(q),
\qquad w=q^t,
```

where $`t`$ runs from zero to $`s`$. For each child term $`j,d`$ and
each $`\ell`$, multiply $`R_{j,d}^{\rm child}F_\ell`$ by

```math
 \sum_{t=0}^s \binom{t+d}d z^t
 =
 \begin{cases}
 \binom{s+d+1}{d+1}, &z=1,
 \\ (1-z)^{-d-1}-z^{s+1}\displaystyle\sum_{i=0}^d
 \binom{s+i}{i}(1-z)^{-(d-i+1)},&z=q^{j+\ell}\ne1.
 \end{cases}
```

Here $`z=q^{j+\ell}`$ in both cases. For the second line subtract
the tail starting at $`s+1`$ of the binomial series. The coefficient
identity follows by multiplying $`(1-u)^{-s-1}`$ and $`(1-u)^{-r-1}`$
at degree $`d`$ for the term $`t=s+1+r`$. Collect like indices in
(S2). This is the function $`\mathrm{coeff}`$. Since $`j+\ell\le p`$,
all denominator factors come from $`1-q^h`$ with $`1\le h\le p`$.
As an extra check, (S2) after clearing denominators agrees with the
direct arrays at $`s=0,1,3,95`$ for all 191 shapes.

### 2.1. The contribution from each root order

For first or second differences, $`i=1,2`$, reduce

```math
 \frac{R_{j,d}}{(1-q)^{p-i}}=\frac{P}{D}.
```

For every integer $`t\ge0`$ the function $`\mathrm{principal}`$ produces
polynomials $`M,E`$ satisfying

```math
 \left|[q^t]P/D-M(t)\right|\le E(t).
\tag{S3}
```

Here are the exact operations.

1. Divide out the polynomial part and add its largest absolute
   coefficient to $`E`$. Write $`P_*`$ for the remainder. Factor
   $`D`$ into powers of cyclotomic polynomials $`\Phi_h`$ for
   $`1\le h\le p`$, using $`\Phi_1=1-q`$. The denominators are normalized
   to have constant term one.
2. For each occurring factor $`f=\Phi_h^m`$ take the remainder
   $`b=P_*(D/f)^{-1}\bmod f`$. Inverses are over the rationals.
   The checker verifies $`\sum b(D/f)=P_*`$. Write
   $`b/f=A(q)/(1-q^h)^m`$ by multiplying both by
   $`((1-q^h)/\Phi_h)^m`$. Then $`\deg A\lt hm`$.
3. On residue class $`t\equiv l\bmod h`$, $`0\le l\lt h`$, the contribution
   is the polynomial

```math
 Q_l(t)=\sum_{i=0}^{m-1} [q^{l+ih}]A(q)\,
        \binom{(t-l)/h-i+m-1}{m-1}.
```

The binomial is interpreted as a polynomial. When $`(t-l)/h\lt i`$ its
upper argument is an integer between zero and $`m-2`$, giving zero as
required. For $`h=1`$ use this polynomial for $`M`$, or set $`M=0`$
if there is no such factor. For each $`h\gt 1`$ add to the coefficient
of $`t^k`$ in $`E`$ the maximum over residues of the absolute coefficient
of $`t^k`$ in $`Q_l`$. This proves (S3), since $`t`$ is nonnegative.
In particular the bound needs no enumeration of a common period.

## 3. Certifying the sign pattern

At index $`k`$ assign one of three labels in the following order.

| Label | Certified inequality |
| --- | --- |
| 0 | $`\Delta c_k\ge0`$ |
| 1 | $`-\Delta^2 c_k\ge0`$ |
| 2 | $`-\Delta c_k\ge0`$ |

Nondecreasing labels imply unimodality. The first differences start
nonnegative, cannot increase during label 1, and are nonpositive
during label 2. A missing label is allowed.

Write $`z=k/s`$. For $`l\le z\lt l+1`$ only terms $`j\le l`$ in (S2)
contribute. For each label construct the following polynomial lower
bound for its signed difference, using (S3) of the corresponding
order and $`\epsilon=1,-1,-1`$ respectively.

```math
 H(s,k)=\sum_{j\le l,d}\binom{s+d}d
  \left(\epsilon M_{j,d}(k-js)-E_{j,d}(k-js)\right).
\tag{S4}
```

For $`0\le k\le s/4`$ use label 0. For $`k\lt 24`$ evaluate exactly,
using only $`j=0`$ and formal series division through degree 23.
After setting $`s=96+v`$ the resulting first differences have
nonnegative coefficients in $`v`$. For $`k\ge24`$ the polynomial
(S4) has nonnegative coefficients upon setting
$`k=24+u,\ s=4(24+u)+v`$. This is the initial test in the checker.

At the other end every box product in (1) expanded down to the empty
shape is symmetric unimodal with center at most $`(ps+D_0(A))/2`$.
Indeed each fixed point adds $`p`$ to the maximum degree in the main
proof. Thus label 2 works when

```math
 z\ge z_*=\frac{96p+D_0(A)+1}{192}.
```

For the remaining range $`1/4\le z\lt z_*`$, intersect each unit
interval above with this range. In (S4) substitute
$`k=sz,\ s=96+v`$. For every coefficient $`R(z)`$ in powers of $`v`$
we check nonnegativity over a closed subinterval $`[L,U]`$. Write
$`R(L+x)=\sum b_j x^j`$. Starting at zero, in descending order
of $`j`$, replace the running lower bound $`r`$ by

```math
 b_j+\min(0,r)(U-L).
```

This is Horner evaluation with $`0\le x\le U-L`$. A nonnegative
final value for each coefficient proves the label. At an integer
break, use the test for the unit interval starting there. The bound
from the preceding unit interval need only be applied strictly
before the break.

The function $`\mathrm{prove}`$ tries the labels in order, beginning
at the last accepted label. If none passes, it bisects and processes
the left half before the right. It reports failure if depth six is
insufficient. The run certifies every interval of every shape,
finishing the proof for all $`s\ge96`$.
