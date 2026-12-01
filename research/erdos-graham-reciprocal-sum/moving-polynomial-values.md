# Odd-degree polynomial representations of a denominator

Erdős worker 15, December 1, 2026. Let the strictly increasing positive integers $a_n$ satisfy both original assumptions of [Erdős problem 243](https://www.erdosproblems.com/243), including the rationality of the reciprocal sum. Fix an odd integer $d\ge3$. There exist $c>0$ and $N$ such that whenever $n\ge N$, $t\in\mathbb Q$, and $P\in\mathbb Q[X]$ has degree $d$ and $P(t)=a_n$, some coefficient of $P$ has rational height greater than $2^{cn}$. This holds also on Sylvester tails. The polynomial may change at every index.

Use the [quadratic update](recovering-the-critical-value.md)

```math
 Q_j(X)=(X-r_j/2)^2/r_j+b_j,\qquad
 a_{j+1}=Q_j(a_j),\qquad b_j=r_{j+1}-r_j/4 .
```

The $r_j$ tend to one, their absolute logarithmic heights are $o(j)$, and $\log a_j\sim\kappa2^j$ with $\kappa>0$. Call the coefficients of a fixed-degree family small if the maximum of their absolute logarithmic heights is $o(j)$ along the indices under discussion. Negating the theorem gives representations with small coefficients at an unbounded sequence of indices, by choosing their logarithmic height divided by $n$ successively smaller.

## A square equation at the last critical value

Suppose $P(t)=a_j$ with $P$ of fixed positive degree and small coefficients. Then for all sufficiently late such indices $P(X)-b_{j-1}$ has at most two distinct roots of odd multiplicity over the algebraic closure.

Indeed choose a positive common denominator for the coefficients and invert its prime divisors as well as the prime divisors of its product with the leading coefficient. Include the prime divisors of the numerators and denominators of $r_{j-1},r_j$ and the prime 2. Together with infinity these places constitute $S$. The product $Q_S$ of its finite primes has logarithm $o(j)$. The equation $P(t)=a_j$ gives $t\in\mathbb Z_S$ by division by the leading coefficient. Write $s=|S|$. Then $s\log(s+1)=o(j)$ because the product of $s-1$ distinct primes is at least $(s-1)!$. We have the equation over $\mathbb Z_S$

```math
 (P-b_{j-1})(t)=r_{j-1}^{-1}(a_{j-1}-r_{j-1}/2)^2 .
```

Here the twist is an $S$-unit. If there are three or more odd roots, Theorem 2.1(i), equation (2.8), of Bérczes et al. bounds $h(t)$ by $\exp(o(j))$. Indeed for bounded degree the logarithm of its right side is $O(s\log(s+1)+\log Q_S+1+h(P-b_{j-1}))$ over $\mathbb Q$ with a unit twist. Lemma 3.3 of the same paper bounds the coefficient height of the polynomial with its repeated roots removed. Yet $h(P(t))\le d h(t)+o(j)+O_d(1)$ and $h(a_j)\sim\kappa 2^j$. [Explicit integral-point bound and its hypotheses](https://arxiv.org/pdf/2310.09704#page=4)

## Lifting an odd-degree representation

For odd $d$ exactly one root has odd multiplicity. If $P_{j+1}(t_{j+1})=a_{j+1}$ is such a representation, write

```math
 P_{j+1}(X)-b_j=A(X)^2 L(X)
```

with $A$ monic of degree $(d-1)/2$ and $L$ rational linear. This factorization is rational by uniqueness of its monic factors grouped by multiplicity. The coefficients are still small. In fixed degree every root has logarithmic height bounded by a constant times one plus the coefficient height (use the local root bound after making the polynomial monic), and the coefficients of a monic factor are elementary symmetric functions of these roots.

Define polynomials and a rational parameter by

```math
 M_j(Y)=L^{-1}(Y^2/r_j),\qquad
 P_j(Y)=r_j/2+Y A(M_j(Y)),\qquad
 t_j=(a_j-r_j/2)/A(t_{j+1}) .
```

At late indices the denominator is nonzero because $a_{j+1}-b_j>0$. Direct substitution gives $M_j(t_j)=t_{j+1}$, $P_j(t_j)=a_j$ and the polynomial identities

```math
 Q_j\circ P_j=P_{j+1}\circ M_j,\qquad P_j(-Y)=r_j-P_j(Y).
```

Thus the predecessor again has degree $d$ and small coefficients. A fixed number of successive lifts preserves these estimates. All statements apply on subsequences, so after discarding finitely many exceptions one may lift twice.

## Incompatible critical values

Starting at index $n$, both $P_{n-1}$ and $P_{n-2}$ have the reflection symmetry just obtained. For each $j=n-1,n-2$, the fibers of $P_j$ over $b_{j-1}$ and $r_j-b_{j-1}$ each have only one odd-multiplicity root. The two values are distinct for late indices since they tend to $3/4$ and $1/4$. Each fiber contains at most $(d+1)/2$ distinct roots and accounts for at least $(d-1)/2$ zeros of the derivative, counted with multiplicity. These two fibers exhaust all $d-1$ derivative zeros. Since $d\ge3$, each fiber contains a critical point. The two displayed values are therefore exactly the finite critical values of $P_j$.

Take $j=n-2$. The finite critical values of $Q_j\circ P_j$ are $b_j$ and $Q_j(b_{j-1})$, because $Q_j$ identifies $b_{j-1}$ with $r_j-b_{j-1}$. They tend to $3/4$ and $13/16$. The equal polynomial $P_{j+1}\circ M_j$ also has $r_{j+1}-b_j$ as a critical value since $M_j$ is surjective over the algebraic closure. This third value tends to $1/4$, a contradiction.

The conclusion restricts which polynomial representations a rational reciprocal sequence can have. The original conjecture still requires proving that its moving quadratic updates eventually equal $X^2-X+1$.
