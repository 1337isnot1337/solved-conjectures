# A degree-uniform steering radius for binary sums at a small Salem number

Let $`1\lt\beta\le 11/10`$ be a Salem number of degree $`d`$ and logarithmic Mahler measure $`H=\ln\beta`$. Put $`u=d-2=2s`$ and choose one $`z_j`$ from each conjugate pair on the unit circle. Write $`S_n(t)=\{\sum_{i=0}^{n-1}e_it^i:e_i\in\{0,1\}\}`$. For $`v\in\mathbb Z^s`$ put $`z^v=\prod_j z_j^{v_j}`$ and set

```math
 \Delta_4=\min_{0\lt\|v\|_1\le4}|1-(z^v)^3|,\qquad
 L=\left\lceil\frac{2000(s+1)^2}{\Delta_4}\right\rceil,\qquad
 \ln(2L)\le C d^2\bigl(\ln(2d)+dH\bigr).                              \tag{1}
```

There are absolute constants $`c,C>0`$. For $`n\ge C(H^{-1}+dL)`$, some translate of $`[-c\beta^n,c\beta^n]\times B_u(cn)`$ in $`\mathbb R\times\mathbb C^s`$ has the following property. Every point is approximated by the expanding and neutral conjugates of **one binary sum of width $`n`$**, with error at most $`C`$ in the real coordinate and $`CdL`$ in Euclidean norm on the other coordinates. Consequently, at every prime $`p`$ and every root $`x\in\mathbb F_p`$ of the minimal polynomial of $`\beta`$,

```math
 |S_n(\beta)|\ge c\beta^n\left(\frac{cn}{dL}\right)^u,\qquad
 |S_n(x)|\ge
 \frac{c\beta^n(cn/(dL))^u}{1+C\beta^n n^u/(pH^2)}.                  \tag{2}
```

Here $`B_u(r)`$ is a Euclidean ball of radius $`r`$. The onset, neutral error and real interval in this statement are explicit up to absolute constants. The [fixed-base counting theorem](many-distinct-binary-sums-at-every-prime-reduction-of-a-salem-number-below-the-square-root-of-two.md) treats the larger range $`1\lt\beta\lt\sqrt 2`$ with constants depending on the base.

## Two freely chosen signs give absolute drift

Write $`z=(z_1,\ldots,z_s)`$, with powers on this vector taken coordinatewise. Choose the least positive $`M\equiv2\bmod3`$ with $`(2-\beta^3)\beta^M\ge1+\beta`$. Then $`A=\beta^M\le5`$ and $`M\le(\ln5)/H`$. In each group $`i`$ use signs on the three sites $`3i,3i+1,3i+M`$, all distinct across the groups. With $`\rho=\beta^3`$ and $`R=\mathop{\mathrm{diag}}(z_1^3,\ldots,z_s^3)`$, the simultaneous Horner updates are

```math
 y'=\rho y+b_0+\beta b_1+A a,\qquad
 Z'=RZ+b_0\mathbf{1}+b_1z+a z^M,\qquad a,b_0,b_1\in\{-1,1\}.           \tag{3}
```

For any two low signs $`b_0,b_1`$ and any $`|y|\le A`$ we have $`|\rho y+b_0+\beta b_1|\le2A`$. Some high sign $`a`$ therefore keeps $`|y'|\le A`$.

For a real Euclidean unit vector $`w\in\mathbb C^s`$ put $`f_w(t)=\mathop{\mathrm{Re}}\sum_j\overline{w_j}t_j`$. On the torus with independent uniform coordinates its second moment is $`1/2`$ and its fourth moment is $`3/4-(3/8)\sum_j|w_j|^4\le3/4`$, by independence and the cosine moments. The sum of the absolute Fourier coefficients of $`f_w^k`$ is at most $`(\sum_j|w_j|)^k\le s^{k/2}`$. Every nonconstant mode at $`k=2,4`$ has index of one-norm at most four. The geometric sum along any $`L`$ consecutive iterates of $`R`$ changes these moments from their Haar averages by at most $`2s^{k/2}/(L\Delta_4)\le .001`$, for every starting torus point. For the empirical mean $`\mathbb E_L`$ on any such block, Hölder and Cauchy–Schwarz give

```math
 \frac{.499^{3/2}}{\sqrt{.751}}\le \mathbb E_L|f_w|
 \le\sqrt{.501}.                                                       \tag{4}
```

Use a block of $`L`$ updates from $`Z`$. Take $`w=R^LZ/\|Z\|`$ when $`Z\ne0`$, and take any unit vector at zero. Choose each low sign to minimize its contribution in direction $`w`$ at the **end** of the block, and choose each high sign to keep the real coordinate bounded. Each of the three families of contributions in (3) runs through one of the rotations in (4). The displacement $`U=Z_{\mathrm{end}}-R^LZ`$ has $`\|U\|\le K=3L\sqrt s`$ and $`\langle w,U\rangle\le-L/12`$, because twice the lower bound in (4) exceeds the upper bound by more than $`1/12`$. Expanding $`\|R^LZ+U\|^2`$ shows a decrease in norm of at least $`L/24`$ whenever $`\|Z\|\ge T=12K^2/L`$. Below $`T`$ a block increases the norm by at most $`K`$. The ball of radius $`T+K`$ is invariant at block endpoints.

Use $`N=\lfloor(n-M)/3\rfloor`$ groups. All occupied exponents are below $`n`$ and $`A\rho^N\ge\beta^{n-2}`$. For a target $`(\theta,\eta)`$ with $`|\theta|\le A\rho^N`$ and $`\|\eta\|\le N/100`$, start (3) at $`(-\rho^{-N}\theta,-R^{-N}\eta)`$. Use the first $`N\bmod L`$ steps with arbitrary low signs and real balancing. They add at most $`K`$ to the neutral norm. The remaining full blocks either enter the invariant ball or decrease the norm by $`\lfloor N/L\rfloor L/24`$ in total, which exceeds $`N/100+K`$ in the stated range after enlarging $`C`$. The final errors are at most $`A`$ and $`T+K`$. Replacing each occupied sign by its corresponding binary digit translates and halves the signed chart. Set all unused digits to zero. This gives the claimed translate since $`N\ge cn`$.

## Angular separation and finite reduction

The $`z_j`$ are multiplicatively independent modulo torsion. An automorphism of the normal closure sending one chosen $`z_j`$ to $`\beta`$ sends only its reciprocal to $`\beta^{-1}`$. Taking absolute values in any relation up to torsion forces the exponent of $`z_j`$ to vanish. In particular $`\Delta_4>0`$.

Adjoin $`1`$ to the cubes of all conjugates of $`\beta`$. The distinct products of two entries of this list, allowing repetitions, form the roots of a squarefree monic integer polynomial $`G`$ by Galois invariance and integrality. Its degree $`D`$ is at most $`(d+1)^2`$, and $`\ln M(G)\le6(d+1)H`$ by summing the positive logarithms over all ordered pairs. Split any product of at most four neutral factors into two groups of at most two. Move one group to the denominator using the reciprocal conjugates, and pad with $`1`$. Each monomial in (1) is thus the quotient of two distinct unit-circle roots $`r,r'`$ of $`G`$. The absolute Vandermonde determinant on all roots is at least one since its square is the absolute nonzero integer discriminant. Subtract the columns at $`r,r'`$. The resulting column has Euclidean norm at most $`D^{3/2}|r-r'|`$, and a column at any other root $`a`$ has norm at most $`\sqrt D\max(1,|a|)^{D-1}`$. Hadamard gives $`|r-r'|\ge D^{-(D+2)/2}M(G)^{1-D}`$. This proves (1).

Cover the chart by translates of the expanding interval and neutral error ball for each distinct endpoint. Dividing volumes proves the native bound in (2). For two distinct native endpoints reducing to the same residue, the norm of their difference is a nonzero integer divisible by $`p`$. Its contracting conjugate has modulus at most $`1/(1-\beta^{-1})\le2/H`$ and the neutral conjugates have modulus at most $`n`$. Their real separation is at least $`pH/(2n^u)`$. The real endpoints lie in an interval of length at most $`\beta^n/(\beta-1)\le\beta^n/H`$. Dividing the native count by the resulting maximum residue multiplicity proves the finite bound.
