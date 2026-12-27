# The exception set for three prescribed masses

The criterion at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/three-prescribed.md has a useful consequence when one varies the distinguished pair. In the positive projective mass plane the monomial tests leave only finitely many points, despite each individual test excluding curves.

**Corollary.** Fix $`N\ge3`$ and put $`H=3N(N-1)+1`$. For each positive projective triple $`[M_1:M_2:M_3]`$, prescribe those three masses in any common scale and take generic values for the other $`N-3`$ masses. Then the normalized signed planar equations have finitely many solutions, with the following possible exceptions.

The first possible exception is a triple on one of the curves

```math
  \frac1{\sqrt{M_k}}=\frac1{\sqrt{M_i}}+\frac1{\sqrt{M_j}},
  \qquad\text{or}\qquad
  M_k^2(M_i+M_j)^4=(M_iM_j)^3,
```

where $`i,j,k`$ are distinct.

The other possible exception is a triple belonging to an explicit set of at most $`8H^2+1`$ projective points, described below.

This says nothing about whether an exception actually supports an infinite fibre. The exceptional polynomial in the remaining masses may depend on the triple. The proof concerns generic choices in each slice.

## Intersections of failed tests

Normalize to $`(M_1,M_2,M_3)=(x,y,1)`$. The exponent set in $`B_N`$ has $`H`$ elements. Indeed with $`d=N-1`$, fixing the first exponent $`p\in[-d,d]`$ leaves $`2d+1-|p|`$ choices for the second, with the third then determined. In this normalization the test monomials are $`x^{2p}y^{2q}`$.

Say that an unordered pair $`ij`$ matches if $`M_i/M_j\in B_N`$. This is independent of orientation. Off the displayed curves, the criterion proves the conclusion unless, for every choice of base pair $`ij`$ with remaining label $`k`$, at least one of the following is true.

1. One of $`ik,jk`$ matches.
2. $`(M_i+M_j)/M_k\in B_N`$.

A matching pair imposes a monomial equation $`x^a y^b=1`$. The exponent vectors for the pairs $`13,23,12`$ reduce respectively to $`(1,0),(0,1),(1,1)`$ modulo 2. If two different pairs match, their exponent vectors are linearly independent and logarithms give $`x=y=1`$. Include that point.

If exactly one pair $`ij`$ matches, use it as the base pair. Its sum test must hold. For each of three choices of pair and $`H^2`$ choices of test monomials, impose the matching equation and that sum equation. On the matching line write $`x=\exp(bt)`$ and $`y=\exp(-at)`$. The sum equation becomes

```math
 \exp(\alpha t)+\exp(\beta t)=1.
```

At a solution both terms must be strictly less than 1. Thus the two exponents must have the same nonzero sign. In that case the sum is strictly monotone. Include these intersections, at most $`3H^2`$ points.

If no pair matches, all three sum tests must hold. Keep only the tests for $`12`$ and $`13`$. For each of $`H^2`$ choices of monomials, include the positive solutions of

```math
 x+y=x^{2p}y^{2q},\qquad x+1=x^{2r}y^{2s+1}.
```

It remains to show that each such system has at most five positive solutions.

## Two sum equations

Divide each equation by its right side. Write the exponent vectors on the left as $`A,B`$ for the first equation and $`C,D`$ for the second. Modulo 2 they are

```math
 A=(1,0),\quad B=(0,1),\qquad C=(1,1),\quad D=(0,1).
```

Both pairs are linearly independent. The first two monomials can therefore be used as positive coordinates by taking logarithms. On the first equation call them $`t,1-t`$, with $`0\lt t\lt1`$. Write $`C=aA+bB`$ and $`D=cA+dB`$ over the rationals. The second equation becomes

```math
 F(t)=t^a(1-t)^b+t^c(1-t)^d=1.
```

It cannot be an identity. In an identity, limits at 0 and 1 first force all four exponents to be nonnegative. In each of the pairs $`a,c`$ and $`b,d`$ exactly one exponent must vanish. Neither monomial can be constant, so after interchanging the terms the identity would be $`t^a+(1-t)^d=1`$ with $`a,d\gt0`$. As $`t`$ tends to zero, $`t^{a-1}`$ would tend to $`d`$, forcing $`a=d=1`$. Then $`C,D`$ would be $`A,B`$ in some order, contrary to their parities.

Consequently every root is isolated by real analyticity on $`0\lt t\lt1`$. The change of coordinates is invertible, so this also gives isolation in the positive quadrant. Theorem 1 of T. Y. Li, J. Maurice Rojas and Xiaoshen Wang, https://arxiv.org/pdf/math/0212178#page=2 , bounds the number of isolated positive solutions of two bivariate trinomials by five, including degenerate roots. Negative exponents can be cleared by a monomial in each equation. This contributes at most $`5H^2`$ more points, proving the bound.
