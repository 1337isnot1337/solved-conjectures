# Algebraic approximation of a normalized escape rate

[Issue 1377](https://github.com/1337isnot1337/solved-conjectures/issues/1377#issuecomment-7649813866) · [Integer coordinates](README.md#integer-coordinates) · [Order bound](escape-contact.md) · [Finite checks](check-escape.py)

**Partial result, 12 December 2026.** A rational reciprocal sum as in [Erdős 263(i)](https://www.erdosproblems.com/263) would force the weighted geometric mean of its unreduced tail numerators to be transcendental. We give a quantitative bound that also excludes extremely accurate algebraic approximations to this mean. The proof works for quadratics that change at every step, without any prescribed rate of convergence of the perturbation.

The restriction concerns a product computed from the hypothetical rational sum. I do not know how to show that this product violates the bound. The original problem remains open.

## Varying quadratics

For an algebraic number $`\alpha`$, let $`d(\alpha)`$ be its degree and $`H(\alpha)`$ the largest absolute coefficient of its primitive minimal polynomial over the integers. Put $`L(\alpha)=2+d(\alpha)+\log H(\alpha)`$. All logarithms are natural unless a base is shown.

**Theorem.** Let $`x_1`$ and $`r_n`$ for $`n\ge 1`$ be positive rational numbers with

```math
 9/10\le r_n\le 11/10\ \text{eventually},
 \qquad \log H(r_n)=O(n).
```

Set

```math
 f_n(z)=z+z^2/r_n,\qquad x_{n+1}=f_n(x_n),\qquad
 A=\lim_{n\to\infty} x_n^{1/2^n},
 \qquad \beta=A^2\prod_{n\ge1}r_n^{1/2^n}.
```

Then $`A`$ exists and exceeds one. There is a constant $`C`$ depending on the data, independent of $`\alpha`$, such that for every algebraic $`\alpha`$,

```math
 |\beta-\alpha|\ge \exp\big(-C L(\alpha)^8\log L(\alpha)\big). \tag{1}
```

In particular $`\beta`$ is transcendental. The ratios need not converge or come from integer denominators.

**Application.** Let $`b_n/A_0^{2^n}\to 1`$ for positive integers $`b_n`$ and a real number $`A_0\gt1`$. If $`\sum_{n\ge1}1/b_n=p/q`$ is rational, with $`p,q`$ positive integers, form the positive integers

```math
 D_n=q\prod_{j\lt n} b_j,\qquad
 C_n=D_n\sum_{j\ge n}1/b_j.
```

Then (1) holds for

```math
 \beta=\frac{A_0^2}{C_1}\prod_{n\ge1} C_n^{1/2^n}.
```

Indeed the [integer identities](README.md#integer-coordinates) give $`x_n=D_n/C_n=b_n-r_n`$ with $`r_n=C_{n+1}/C_n\to 1`$, $`\log C_n=o(n)`$ and $`x_{n+1}=f_n(x_n)`$. They use only $`b_{n+1}\sim b_n^2`$. Thus $`A=A_0`$, and substituting the ratios gives the stated expression by absolute convergence of the logarithms.

In particular at any **algebraic** base $`A_0\gt1`$ the mean $`B=\prod C_n^{1/2^n}`$ is transcendental. At base 2 estimate (1) holds for $`B`$ itself with a changed constant. Multiplying $`\alpha`$ by $`4/C_1`$ preserves its degree and changes $`\log H`$ by at most $`O(d(\alpha))`$, by a change of variables in the primitive polynomial. For example, $`B`$ cannot admit rational approximations $`a/b`$ with unbounded positive denominators and error below $`\exp(-(\log b)^9)`$.

The [earlier approximation criterion](algebraic-bases.md) assumes small heights of approximants to the individual perturbations on a whole tail. Algebraicity of the initial product alone would give no such height bound under repeated squaring.

## Functions at infinity

We have $`x_n\to\infty`$ since the increments are eventually bounded below by a positive constant. From

```math
 \log x_{n+1}=2\log x_n-\log r_n+\log(1+r_n/x_n)
```

the limit of $`2^{-n}\log x_n`$ exists by summing a geometric majorant. It is positive by comparison with $`x_{n+1}\ge x_n^2/2`$ starting once $`x_n\gt 2`$ and the bound on $`r_n`$ holds forever. In particular $`c2^n\le\log x_n\le c'2^n`$ for some positive $`c,c'`$ and all late $`n`$.

For late $`n`$ put $`z_0=z`$, $`z_{j+1}=f_{n+j}(z_j)`$ and use the Laurent series

```math
 g_n(z)=z\prod_{j\ge0}(1+r_{n+j}/z_j)^{1/2^{j+1}}.
```

On $`|z|\ge 8`$ the factors are given by logarithms near one. The inequality $`|z_{j+1}|\ge |z_j|^2/2`$ gives uniform convergence of the logarithmic sum and a uniform bound for $`g_n(z)/z`$. These functions have expansion $`z+O(1)`$. Directly,

```math
 g_{n+1}(f_n(z))=g_n(z)^2/r_n.
```

The real values at late orbit points are given by

```math
 g_n(x_n)= A^{2^n}\prod_{j\ge0}r_{n+j}^{1/2^{j+1}}
         =\frac{\beta^{K_n}}{R_n},\qquad
 K_n=2^{n-1},\quad R_n=\prod_{i=1}^{n-1} r_i^{2^{n-1-i}}. \tag{2}
```

For the first equality sum the logarithmic recurrence from index $`n`$ with weights $`2^{-j-1}`$. The second follows by cancelling the initial factors.

## Constructing an auxiliary polynomial

Let $`D`$ be a sufficiently large integer. The constants below are uniform in $`D`$ and late $`n`$. For $`0\le i,j\le D`$, consider the coefficients of $`z^i g_n(z)^j`$ in powers $`z^{i+j-m}`$ for $`0\le m\le M`$. Their absolute values are at most $`\exp(O(D+M))`$ by the circle of radius 8. They are rational, with a **common** positive denominator of logarithm at most

```math
 O\big(M(n+\log(2M))\big)\qquad(M\ge 1). \tag{3}
```

To see this, put $`u=1/z`$ and $`S_k=1/z_k`$. Then $`S_0=u`$ and

```math
 S_{k+1}=r_{n+k} S_k^2/(1+r_{n+k}S_k).
```

These series have order $`2^k`$. The coefficients are integer polynomials in the ratios. In the expansion of $`(g_n/z)^j`$, each occurrence of the indeterminate $`r_{n+k}`$ brings at least $`2^k`$ powers of $`u`$ when counting occurrences of that one indeterminate. Indeed $`S_k`$ is independent of it, so the property holds in $`S_{k+1}`$ and is preserved by subsequent products and geometric expansions. This also applies to the binomial expansion of the factor with index $`k`$. Thus the product of the denominators of $`r_{n+k}`$ raised to $`\lfloor M/2^k\rfloor`$ suffices for these substitutions. Its logarithm is $`O(Mn)`$. The binomial coefficients for exponents $`j/2^{k+1}`$ use an additional common denominator dividing $`M!\,2^{M(1+\lfloor\log_2 M\rfloor)}`$, since the sum of the binomial indices is at most $`M`$. This proves (3).

Take an integer polynomial $`Q_n(X,Y)`$ of degree at most $`D`$ in each variable that cancels the powers from $`z^{2D}`$ down to $`z^{-D^2+1}`$ in $`Q_n(z,g_n(z))`$. There are $`D^2+2D`$ equations and $`(D+1)^2`$ unknowns. We can take a nonzero vector with

```math
 \log\max|\text{coefficient of }Q_n|
 \le O(D^4(n+\log D)).
```

Indeed (3) with $`M=D^2+2D`$ clears the matrix with entries of logarithmic size $`O(D^2(n+\log D))`$. Choose a nonsingular minor of maximal rank, add one more column and take the signed maximal minors on those rows. All other rows are linear combinations.

The [uniform order bound](escape-contact.md) shows that the first nonzero term is $`a z^{-m}`$ with

```math
 D^2\le m\le 64(2D)^4,\qquad |a|\ge \exp(-O(D^4(n+\log D))).
```

Here we used (3) again through index $`64(2D)^4+2D`$. On $`|z|=8`$ the whole auxiliary function is bounded by $`\exp(O(D^4(n+\log D)))`$. By the Laurent coefficient estimate and a geometric series, at $`x_n\ge16`$ the terms after the first have total absolute value at most

```math
 \exp(O(D^4(n+\log D)))\,x_n^{-m-1}.
```

Choose $`n=\lceil\log_2(TD^4\log D)\rceil`$ with a sufficiently large fixed $`T`$. Then $`n=O(\log D)`$ and $`2^n\asymp D^4\log D`$. By taking $`T`$ large enough, the remainder is at most half the absolute value of the first term. We obtain, with fixed positive constants,

```math
 \exp(-C_1D^4 2^n)
 \le |Q_n(x_n,g_n(x_n))|
 \le \exp(-c_1 D^2 2^n). \tag{4}
```

## Comparing with algebraic points

The rational numbers $`R_n,x_n`$ have numerator and denominator of logarithmic size $`O(2^n)`$. For $`R_n`$ use (2) and $`\sum_i i2^{-i}\lt\infty`$. For $`x_n`$ use $`\log H(f_n(x_n))\le 2\log H(x_n)+\log H(r_n)+\log 2`$ and sum the same way.

Clear denominators to form

```math
 S(Y)=b\,Q_n(x_n,Y^{K_n}/R_n)\in\mathbb Z[Y].
```

Here $`b`$ can be the product of the denominator of $`x_n`$ and numerator of $`R_n`$, each raised to $`D`$. Thus $`1\le b\le\exp(O(D2^n))`$, the degree is at most $`DK_n`$ and the coefficients are bounded by $`\exp(O(D2^n))`$. On $`|Y-\beta|\le1`$ the same form of bound holds for $`S'`$. Equations (2) and (4) give

```math
 \exp(-C_1D^4 2^n)\le |S(\beta)|\le \exp(-c_2 D^2 2^n) \tag{5}
```

for some $`c_2\gt0`$ and large $`D`$.

If $`S(\alpha)\ne0`$, its resultant with the primitive minimal polynomial of $`\alpha`$ is a nonzero integer. The product formula for the resultant gives

```math
 |S(\alpha)|\ge\exp(-C_2 D\, L(\alpha) 2^n). \tag{6}
```

In detail, for leading coefficient $`a`$ and conjugates $`\alpha_i`$, including $`\alpha`$, one has $`|a|\prod_i\max(1,|\alpha_i|)\le (d+1)H(\alpha)`$, where $`d=d(\alpha)`$. Replace each factor $`Y-\alpha_i`$ with $`|\alpha_i|\le1`$ by $`1-\overline{\alpha_i}Y`$. This preserves the absolute value on the unit circle and gives a constant coefficient of the indicated magnitude. Bound it by the maximum on the circle. To get (6), bound each of the other $`d-1`$ values by the sum of the absolute coefficients of $`S`$ times $`\max(1,|\alpha_i|)^{\deg S}`$.

Take $`D=\lceil C_3 L(\alpha)\rceil`$ for a sufficiently large fixed $`C_3`$. The lower bound in (6) exceeds twice the upper bound in (5). If $`S(\alpha)=0`$ instead, use the lower bound in (5). In both cases $`|S(\alpha)-S(\beta)|\ge\exp(-O(D^4 2^n))`$. The derivative bound on the unit disk about $`\beta`$ now gives (1), since $`D^4 2^n=O(L(\alpha)^8\log L(\alpha))`$. Distances exceeding one already satisfy the claim.

## Scope and sources

The strategy of high-order cancellation followed by an arithmetic lower bound is Mahler's method. See [Miller, Theorem 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/19753F728388B12BDB00A0BC0B89A2DC/S1446788700024411a.pdf/transcendence_measures_by_a_method_of_mahler.pdf#page=3) for a quantitative result with a fixed power substitution. For a fixed polynomial see [Nguyen, Theorem 1.4](https://arxiv.org/pdf/2112.14937#page=3) on products of Böttcher values. In particular, when all $`r_n=1`$ the qualitative transcendence statement falls under the fixed-polynomial theory. The argument above treats an arbitrary sequence of changes under the displayed size hypotheses. It does not require an invariant curve classification.

The [source screen for 263](sources.md) and [claim receipt](https://github.com/1337isnot1337/solved-conjectures/issues/1377#issuecomment-7649813866) cover the original question. Additional bounded searches on 12 December used varying and non-autonomous Böttcher coordinates, transcendence measures, polynomial canonical heights and Mahler's method with changing functions. I found no matching quantitative statement for these varying quadratics. This is an author-checked research note, with no claim of independent review, priority or formal verification.
