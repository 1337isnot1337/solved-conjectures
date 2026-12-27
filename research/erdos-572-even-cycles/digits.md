# A restriction on the leading powers in higher-degree lifts

Use the same graph and field $`F=\mathbb F_q`$, $`q=p^m>3`$ odd, as in the [quadratic-column theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/unrestricted.md). The equations are $`u+s=xy`$, $`v+t=xy^2`$, $`z+r=g_y(x)`$. We allow arbitrary functions and derive a necessary condition for absence of an eight-cycle.

Write the reduced polynomials

```math
g_y(x)=\sum_{n=0}^{q-1} a_n(y)x^n,\qquad
n=\sum_{i=0}^{m-1} n_iP_i,\qquad P_i=p^i,\quad 0\le n_i<p.
```

Let $`w(n)=\sum n_i`$. Ignore the terms with $`a_n`$ constant in $`y`$, since they can be absorbed in the last point coordinate. Choose $`N`$ of largest weight among the remaining exponents, breaking ties by largest ordinary exponent. Put $`d=(p-1)/2`$.

**Theorem.** If there is no eight-cycle, $`N`$ exists and has at least one digit greater than $`d+1`$ or at least two digits greater than $`d`$.

In particular all lifts with degree at most $`(p+1)/2`$ in the prime-field coordinates of $`x`$ have an eight-cycle, without a bound on the complexity in $`y`$. In characteristic three the theorem also rules out columns whose nonlinear powers are arbitrary combinations of Dembowski–Ostrom powers $`3^i+3^j`$ and [Coulter–Matthews powers, Theorem 4.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/a/6463/files/2017/08/planar-1vircig.pdf#page=8) $`(3^k+1)/2`$ with $`k`$ odd and $`\gcd(k,m)=1`$, including output Frobenius powers. For the latter take $`1\le k<2m`$, since adding $`2m`$ does not change the positive exponent modulo $`q-1`$. For $`k<m`$ there is just one ternary digit two and the others are ones or zeros. For $`k=m+r>m`$ the reduced exponent is $`(q-1)/2+(3^r+1)/2`$, with a two at position $`r`$, ones above it and zeros below. Frobenius rotates the digits. This statement concerns the displayed powers in the specified point coordinate. Arbitrary additive changes of the input need not preserve the hypothesis.

## Isolating a leading coefficient

Assume no eight-cycle. The alternating word in two directions shows that

```math
y\mapsto g_y(b+c)-g_y(b)-g_y(c)+g_y(0)
```

is a permutation for every $`b,c\ne0`$. Thus $`N`$ exists and $`w(N)\ge2`$. Summing over $`y`$ shows that $`\sum_y g_y(x)`$ is additive up to a constant. In particular the function $`a=a_N`$ has sum zero. Here the powers $`x^{P_i}`$ span the additive functions by degree and dimension.

Use the two path lists from the [quadratic-column proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/unrestricted.md) with initial first coordinate $`U`$ and step parameter $`T`$, including the common subtraction in the first list. For each, the last displacements have $`\mathcal H=0`$ on the whole grid $`U,T\in F`$, where

```math
\mathcal B(X,Y)=\sum_j X_jY_j+\left(\sum_jX_j\right)\left(\sum_jY_j\right),
\qquad \mathcal H(X)=\mathcal B(X,X).
```

For $`0<e\le N`$, the coefficient of $`U^{N-e}T^e`$ from the leading power is $`\binom Ne`$ times the list

```math
E_e(s)=\tau^e(a(M+s)-a(M+t))+a(M+t)-a(M),
\qquad
J_e(b)=\frac{a(M+b)-a(M-b)}{(2b)^e},
```

respectively. In the first list $`s\in F^\times`$, $`C`$ is a nonsquare, $`t=C/s`$, and $`\tau=-t/(s-t)`$. In the second $`b\in F^\times`$. There is no constant term in $`T`$.

Take an exponent $`K`$ such that $`K`$ and $`2N-K`$ are between zero and $`q-1`$ and their digit sums add to $`2w(N)`$. In the reduced coefficient of $`U^{2N-K}T^K`$ in either moment, only products of two terms from $`N`$ can occur, with no carries in the exponents of either variable. Indeed, expanding a power of a sum divides the base-$`p`$ digits between $`U,T`$ without carries whenever the binomial coefficient is nonzero. The combined weight is therefore at most $`2w(N)`$. Each carry reduces the weight by $`p-1`$, including cyclic carries from reducing $`X^q=X`$. Thus both source exponents have weight $`w(N)`$, and their ordinary sum is $`2N`$. By the tie rule they both equal $`N`$. This remains valid when the ordinary sum $`2N`$ exceeds $`q-1`$, as the variables are reduced separately.

## A digit that can be separated

Suppose every digit of $`N`$ is at most $`d`$ except possibly one digit equal to $`d+1`$. Choose this exception if present, or any positive digit $`N_i`$ otherwise. Use $`K=2P_i`$. Then the digits of $`2N-K`$ are $`2N_j`$ away from $`i`$ and $`2(N_i-1)`$ at $`i`$, all at most $`p-1`$. Both powers of $`T`$ in the product must equal $`P_i`$. The two selected moments therefore give $`\mathcal H(E_{P_i})=\mathcal H(J_{P_i})=0`$, as $`\binom N{P_i}=N_i\ne0`$.

Apply inverse Frobenius $`z\mapsto z^{p^{m-i}}`$ to the values. By the [two-moment lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/moments.md),

```math
a(Y)=\big(\gamma+\alpha Y+\beta Y^2\big)^{P_i}.
\tag{1}
```

If all digits are at most one, there are two distinct positive digits, and applying (1) to each puts $`a`$ in two spans meeting only in constants, a contradiction. Otherwise choose $`i`$ with $`N_i\ge2`$, still choosing the exception when present. In all further computations apply inverse Frobenius to the selected moment. The parameter $`\tau^{P_i}`$ then becomes $`\tau`$, and $`a`$ becomes $`\gamma+\alpha Y+\beta Y^2`$.

## Characteristic at least five

Use $`K=4P_i`$ in the first list. The digit criterion holds again. The two positive $`T`$ powers have indices $`P_i,3P_i`$ in either order or both $`2P_i`$. The first pair contributes nothing, since $`E_{P_i}`$ is constant across the list by (1) and $`\mathcal B`$ kills constant lists of length $`q-1`$ in either argument. Since $`\binom N{2P_i}=\binom{N_i}2\ne0`$ we get $`\mathcal H(E_{2P_i})=0`$.

After inverse Frobenius, for the linear function $`Y`$ this list is $`V_s=(s-t)(\tau^2-\tau)=C/(s-t)`$. The [diagonal calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/form.md) gives $`\mathcal H(V)=-C/8\ne0`$ by setting $`h=-C`$. For the full polynomial in (1) the list is $`(\alpha+2M\beta)V`$ plus a list independent of $`M`$ proportional to $`\beta`$. The coefficient of $`M^2`$ forces $`\beta=0`$, and then $`\alpha=0`$, the desired contradiction.

## Characteristic three

Here $`N_i=2`$. If $`N=2P_i`$, every remaining term has weight at most two, already ruled out by the quadratic-column theorem. Otherwise there is a digit $`N_j=1`$ with $`j\ne i`$. Use $`K=2P_i+2P_j`$ in the first list. Both factors have to take the $`P_j`$ digit. They split the two $`P_i`$ digits as $`0+2`$, $`1+1`$ or $`2+0`$. The digit criterion holds and the three binomial multipliers in these products are $`1,4,1`$. In characteristic three the identity is therefore

```math
\mathcal H(E_{P_j+P_i})-
\mathcal B(E_{P_j},E_{P_j+2P_i})=0 .
\tag{2}
```

After inverse Frobenius write $`P=3^{(j-i)\bmod m}`$, with $`3\le P\le q/3`$. As in the preceding case, it suffices to show that for the linear function $`Y`$ the left side is nonzero. For this function the three lists, for $`r=0,1,2`$, have entries

```math
V_r(s)=(s-t)(\tau^{P+r}-\tau).
```

Each sums to zero under $`s\mapsto-s`$. Direct multiplication gives

```math
V_1(s)^2-V_0(s)V_2(s)
=(s-t)^2\tau^{P+1}(1-\tau)^2
=-C\tau^P(1-\tau).
```

Write $`L=(q-1)/2`$. Since $`\tau=1/(1-s^2/C)`$, the number of occurrences of $`u\ne0,1`$ as $`\tau`$ is $`1-((u-1)/u)^L`$ in the field. Consequently

```math
\sum_{s\ne0}\tau^P(1-\tau)=
\sum_{u\in F} u^P(1-u)
-(-1)^L\sum_{u\in F}u^{P+L}(1-u)^{L+1}
=-\binom{L+1}{L-P}.
```

The first sum vanishes and the only contributing power in the second sum is $`u^{q-1}`$. In base three $`L`$ has all digits one. Passing to $`L+1`$ increases the units digit, and passing to $`L-P`$ clears a non-units digit. The displayed binomial coefficient is therefore nonzero. As before, the coefficient of $`M^2`$ in (2) forces $`\beta=0`$, and its constant value then forces $`\alpha=0`$. This proves the theorem.
