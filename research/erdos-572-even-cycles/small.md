# Arbitrary columns at orders nine and twenty-seven

For $`q\in\{9,27\}`$ and **every** function $`g:\mathbb F_q^2\to\mathbb F_q`$, the graph defined on two copies of $`\mathbb F_q^4`$ by

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g(x,y)
```

contains a simple eight-cycle. These are two proper odd extensions in the [lift question](https://doi.org/10.5281/zenodo.25618738). We give a direct proof without a classification of planes or a search over functions.

## A degree bound for the column differences

We use the following elementary special case of the character method. For comparison, the general [degree bound for planar functions](https://arxiv.org/abs/2407.04570) gives $`m(p-1)/2+1`$ on taking the outer function to be the identity. Here we need one less for $`p=m=3`$. We include the proof also for $`m=2`$ in any odd characteristic.

**Lemma.** Let $`V=\mathbb F_p^m`$ with $`p`$ odd, and let $`f:V\to V`$ be such that $`x\mapsto f(x+h)-f(x)`$ is a permutation for every $`h\ne0`$. If $`m=2`$ or $`(p,m)=(3,3)`$, the reduced coordinate polynomials of $`f`$ have total degree at most $`D=m(p-1)/2`$.

Take $`\zeta`$ a primitive $`p`$-th root of unity and put $`\pi=\zeta-1`$. In $`\mathbb Z[\zeta]`$ reduction modulo $`\pi`$ gives $`\mathbb F_p`$, by setting $`\zeta=1`$ in the cyclotomic polynomial. Furthermore $`p/\pi^{p-1}`$ is integral and is $`-1`$ modulo $`\pi`$, by factoring $`p=\prod_{i=1}^{p-1}(1-\zeta^i)`$ and pairing inverse elements of $`\mathbb F_p^\times`$. Conjugation takes $`\pi`$ to $`-\zeta^{-1}\pi`$.

For $`a,b\in V`$ write

```math
W(a,b)=\sum_{x\in V}\zeta^{a\cdot f(x)+b\cdot x}.
```

For $`a\ne0`$ one has $`W\overline W=p^m`$, by grouping pairs of inputs by their difference. The terms for a nonzero difference sum to zero by the permutation hypothesis. Thus $`W`$ has exact $`\pi`$-order $`D`$, since conjugation preserves the order and the residue ring is a field. For $`a=0`$ the sum is zero or $`p^m`$. Define

```math
S(a,b)=W(a,b)/\pi^D\bmod\pi.
```

It vanishes for $`a=0`$. Otherwise $`S(a,b)^2=(-1)^{m-D}=1`$ in both cases of the lemma.

The total degree of $`S`$ is at most $`D`$. Indeed every finite difference in the joint variables $`(a,b)`$ multiplies each character summand by a multiple of $`\pi`$. Differences of order $`D+1`$ of $`S`$ therefore vanish. For a reduced polynomial over $`\mathbb F_p`$ this implies the asserted degree bound. If a highest-degree monomial had larger degree, taking as many unit differences in each coordinate as its exponent would give a nonzero constant, since each exponent is below $`p`$ and no other term survives.

### Independence of the frequency

Because $`S(0,b)=0`$, the degree in $`b`$ alone is at most $`D-1`$. If $`m=2`$, this is $`p-2`$. At each fixed $`a\ne0`$ the values on a line in the $`b`$ variable are $`\pm1`$ summing to zero in the field by the degree bound. Over the integers the sum of $`p`$ such signs is odd and has absolute value at most $`p`$. It must be $`p`$ or $`-p`$, so the signs are constant on the line.

Suppose $`p=m=3`$. Restrict to $`b=t v`$ for any fixed vector $`v`$. Write

```math
S(a,tv)=C(a)+B(a)t+L(a)t^2 .
```

Here $`L`$ is linear, $`B`$ has degree at most two and $`C`$ at most three. If $`L(a)=0`$, then $`B(a)=0`$, since a nonconstant affine polynomial over $`\mathbb F_3`$ takes all three values. If $`L`$ is not identically zero, make it the first coordinate of $`a`$. Since $`B`$ vanishes on that coordinate hyperplane, $`B=L H`$ with $`H`$ of degree at most one. Completing the square by translating $`t`$ gives a polynomial

```math
C'(a)+L(a)t^2,\qquad \deg C'\le3 .
```

For $`L(a)\ne0`$ the two values $`C'(a),C'(a)+L(a)`$ are both nonzero, forcing $`C'(a)=L(a)`$ in $`\mathbb F_3`$. Hence, in the reduced polynomial representation,

```math
C'(a)-L(a)=(1-L(a)^2)J(a_2,a_3).
```

Indeed the right hand side is the function supported on $`L=0`$ with the required restriction $`J`$. The degree bound on the left gives $`\deg J\le1`$. But $`J`$ must vanish at the origin and nowhere else in a two-dimensional vector space. This is impossible. Thus $`L=0`$ and $`B=0`$ on every line. This again proves independence of $`b`$.

### Returning to the input coordinates

Fourier inversion gives

```math
p^m\zeta^{a\cdot f(x)}
=\sum_b W(a,b)\zeta^{-b\cdot x}.
```

Take $`D+1`$ finite differences in $`x`$ with increments $`h_j`$. The right hand side is divisible by $`\pi^{2D+1}`$. After division by that power its residue is

```math
\sum_b S(a,0)\prod_{j=1}^{D+1}(-b\cdot h_j)=0.
```

The polynomial being summed has degree $`D+1<m(p-1)`$, so every monomial has an exponent below $`p-1`$ and sums to zero. The right hand side thus has order at least $`2D+2`$. On the left use $`\zeta^k\equiv 1+k\pi\pmod{\pi^2}`$ and the exact order $`2D`$ of $`p^m`$. All differences of order $`D+1`$ of $`a\cdot f`$ vanish over $`\mathbb F_p`$. This proves the lemma.

## Applying the lemma

Assume there is no eight-cycle. Fix a direction $`y_0`$ and replace the columns by $`f_y(x)=g(x,y)-g(x,y_0)`$ by changing the last point coordinate. For $`y\ne y_0`$ the map $`f_y(x+h)-f_y(x)`$ is injective for $`h\ne0`$. A collision at $`x,x+k`$ with $`k\ne0`$ would close the four steps $`h,k,-h,-k`$ along alternating directions $`y,y_0`$, giving a simple eight-cycle as in the [path argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/unrestricted.md).

Identify the additive group with $`V`$. For $`q=9,27`$ the lemma gives coordinate degrees at most two and three, respectively. Thus the reduced field powers of $`x`$ have ternary digit sum at most three. Indeed prime-field linear coordinates are combinations of the powers $`x^{3^i}`$, and carrying, including cyclic carrying in $`x^q=x`$, only decreases digit sum. The [leading digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md) requires an exponent with at least two ternary digits equal to two, a contradiction.

This settles only the two indicated orders of the lift question. The general odd extension problem and [Erdős problem 572](https://www.erdosproblems.com/572) remain open.
