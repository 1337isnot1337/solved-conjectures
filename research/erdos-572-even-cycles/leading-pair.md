# Simultaneous restrictions on the two exponents

Consider the graph on two copies of $`\mathbb F_q^4`$ defined by

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g_y(x)
```

over $`F=\mathbb F_q`$, $`q=p^m>3`$ odd. Put $`P_i=p^i`$, $`d=(p-1)/2`$ and write exponents between zero and $`q-1`$ in base $`p`$, with the units digit first. Delete from $`g_y(x)`$ all terms with coefficient independent of $`y`$. This is just a change of the last point coordinate.

Assume there is no simple eight-cycle. Choose $`N`$ as in the [leading digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md), first maximizing the sum of digits among the remaining powers of $`x`$ and then maximizing the ordinary exponent. Let $`a(Y)`$ be its coefficient. For an exponent $`A`$ with digits $`a_i`$, use a weight $`w(A)=\sum_i\omega_i a_i`$ with

```math
\omega_i>0,\qquad \omega_{(i+1)\bmod m}<p\omega_i .
```

Pick $`A`$ of maximum weight in the reduced polynomial $`a(Y)`$, breaking ties by largest ordinary exponent.

**Theorem.** Each of $`N,A`$ has a digit greater than $`d+1`$ or at least two digits greater than $`d`$. Also $`A<q-1`$. The choice of weights in the direction variable is arbitrary subject to the displayed inequalities.

For example, equal weights show that degree at most $`(p+1)/2`$ in prime-field coordinates of $`y`$ suffices to force an eight-cycle, with the bound needed only for the coefficient of $`x^N`$. This increases the prime-field degree bound from the [ordinary-degree argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md). It also applies to polynomials of larger degree in which every exponent passes the small-digit test. The unrestricted question over proper odd extensions remains open.

## Proof

The leading digit theorem gives the assertion for $`N`$, including its existence. It also gives $`\sum_{Y\in F}a(Y)=0`$, so $`a`$ has degree at most $`q-2`$. Because it is nonconstant, $`A>0`$.

Use the first path list of the [direction-variable argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md). In its notation $`C`$ is nonsquare, $`s\ne0`$, $`t=C/s`$ and $`\tau=-t/(s-t)`$. Let the directions be $`M+Rs,M+Rt`$ and the steps $`\tau T,(1-\tau)T`$, starting from first coordinate $`U`$. Subtract the common displacement along $`M`$. The quadratic moment $`\mathcal H`$ vanishes for all $`U,T,M,R`$, including $`R=0`$, when all subtracted entries vanish.

For each $`K`$ satisfying (1) in that argument, take the coefficient of $`U^{2N-K}T^K`$ in the reduced polynomial of the moment. Only two copies of $`x^N`$ enter, by the same digit-sum and tie argument. For each positive $`T`$ exponent $`j`$, the corresponding factor in the moment is $`\binom Nj`$ times the list

```math
\tau^j\big(a(M+Rs)-a(M+Rt)\big)+a(M+Rt)-a(M).
\tag{1}
```

In particular every power of $`R`$ that occurs in a factor is positive.

Suppose the conclusion fails for $`A`$. Choose $`i`$ at its exceptional digit $`d+1`$ if present, or at any positive digit otherwise. Take the further reduced coefficient of

```math
M^{2A-2P_i} R^{2P_i}.
```

Both exponents have valid digits, with weights summing to $`2w(A)`$. Each copy of a monomial of $`a`$ splits its digits between $`M,R`$ without carries when the binomial coefficient is nonzero. In the product each carry strictly reduces the weight, even a carry from the last position to the first in reduction by $`X^q=X`$. Therefore both source monomials have maximum weight and there are no carries. The sum of their ordinary exponents is $`2A`$, forcing both to be $`A`$ by the tie rule. As both powers of $`R`$ are positive, they must be $`P_i,P_i`$.

Consequently in (1) each factor contributes the common nonzero multiplier $`a_i[Y^A]a(Y)`$ times the same list with $`a(Y)=Y^{P_i}`$, $`R=1`$ and $`M=0`$. This holds for **every** permitted $`K`$. After dividing out the square of the multiplier, these are exactly the identities ruled out in the direction-variable argument, starting at its inverse Frobenius step with $`h=i`$. That step and the subsequent contradiction require only the extracted identities. This proves the theorem.
