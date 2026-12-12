# A spectral condition for odd Möbius ladders

Let $`X,Y`$ be finite probability spaces, and let $`W:X\times Y\to[0,C]`$
have all row and column means one. Set $`G=W-1`$. We use the operator
$`G:L^2(Y)\to L^2(X)`$ with the same kernel, with integration against
the probability measure on $`Y`$. Denote its singular values by $`s_i`$,
and put

```math
s=\|G\|_{\mathrm{op}},\qquad x=\sum_i s_i^4.
```

For $`k\ge 3`$ let $`H_k`$ have edges from row $i$ to columns
$`i-1,i,i+1`$ modulo $k$. Write $`t(H_k,W)`$ for the expectation of the
product of the edge weights on independent samples for the vertices.
For odd $k$ the edges with indices differing by one form a single cycle
of length $`2k`$ and the remaining edges join opposite vertices.

**Theorem.** If $`Cs\le 7/10`$, then for all odd $`k\ge 5`$,

```math
t(H_k,W)\ \ge\ (1+x)^{k-5}
\left((1+x)^5-\left(\tfrac{11}{8}\right)^5 x\right)\ \ge\ 1 .
```

The second inequality is strict unless $`W=1`$ almost everywhere.
For a biregular bipartite graph of density $p$ we take its adjacency
matrix divided by $p$ and $`C=1/p`$. Then $s$ is the second singular
value divided by the first, counting multiplicities and padding by zeros.
In the abelian case $`W(x,y)=1_A(x+y)/p`$, the nonconstant singular
values are $`|\widehat{1_A}(\chi)|/p`$ for nontrivial characters,
by applying the kernel to each character. Fourier coefficients here use
the uniform probability measure. Thus the hypothesis is precisely

```math
\max_{\chi\ne 1}|\widehat{1_A}(\chi)|\le \tfrac{7}{10}p^2 .
```

The conclusion for $`k=5`$ answers [Green 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9)
under this hypothesis, after a cyclic shift of the columns. The cases
of an empty set or a trivial group hold directly.

## 1. A more flexible test

Define

```math
M=
\begin{cases}
1 & (1\le C\le2),
\\ (C-1)(1+(C-2)s) & (C\ge 2),
\end{cases}
\qquad
a=\max_{0\le u\le s} u(1-u)^5,\qquad b=C^3s^4 M .
```

**Spectral estimate.** The theorem holds with $`11/8`$ replaced by
$`a^{1/5}+b^{1/5}`$ whenever the fifth power of that sum is at most five.
In particular, for any fixed $`c>0`$ with $`c^4(1+c)\lt5`$, the
inequality $`t(H_k,W)\ge1`$ holds for all sufficiently large $C$ with
$`Cs\le c`$. Indeed $`a\le c/C`$ and $`b\le c^4(1+c)`$ in that range.

We use the rung operator in [Peng and Wu, Sections 1 and 4](https://doi.org/10.5281/zenodo.25032663).
The improvement for growing $C$ comes from a bound on the centered
part of the operator. We vary only one copy of $G$ in that part and
interpolate between two norms. This keeps the other copy inside a
three-edge path average.

## 2. Separating the terms with one centered factor

Use the probability law $`d\pi(x,y)=W(x,y)\,d\mu(x)\,d\nu(y)`$, where
$`\mu,\nu`$ are the laws on $`X,Y`$. In formulas with coordinates
$`(x,y)`$, the letter $x$ denotes the row variable. On $`L^2(\pi)`$
let $T$ have kernel $`W(x,v)W(u,y)`$ between $`(x,y)`$ and $`(u,v)`$.
Expanding the cyclic trace with one factor $W$ per rung gives
$`t(H_k,W)=\mathrm{tr}(T^k)`$. The operator is real symmetric with
nonnegative kernel. Its largest eigenvalue $L$ dominates all eigenvalue
magnitudes by taking absolute values in the Rayleigh quotient. Moreover,

```math
L\ge\langle 1,T1\rangle_\pi
  =\mathrm{tr}((WW^*)^2)=1+\sum_i s_i^4.
```

Here $W$ maps constants identically and agrees with $G$ on the orthogonal
complement. It is a contraction by conditional Jensen and the column
mean condition, so $`s\le1`$.

Expand $T$ using $`W=1+G`$. Besides the positive constant kernel there
are the two terms $`G(x,v)+G(u,y)`$ and the operator $S$ with kernel
$`G(x,v)G(u,y)`$. Take a real singular expansion
$`G=\sum_i s_i f_i\otimes g_i`$ with positive $`s_i`$. On the rung space
write $`F_i(x,y)=f_i(x)`$, $`J_i(x,y)=g_i(y)`$. The two families are each
orthonormal and $`\langle F_i,J_j\rangle_\pi=s_i\delta_{ij}`$. Hence

```math
T\succeq S-B,\qquad
B=\frac12\sum_i s_i (F_i-J_i)(F_i-J_i)^* .
```

Indeed the two linear terms are the analogous positive sum using
$`F_i+J_i`$ minus $B$. The nonzero eigenvalues of $B$ are
$`s_i(1-s_i)`$ with zero values dropped. Thus, with Schatten norms
$`\|D\|_{S_j}^j=\mathrm{tr}(|D|^j)`$,

```math
\|B\|_{S_5}^5=\sum_i s_i^5(1-s_i)^5\le a\sum_i s_i^4 .
```

## 3. Interpolation of the two-factor term

For an arbitrary complex kernel $`H:X\times Y\to\mathbb C`$ define
$`\Phi(H)`$ on the rung space by the kernel $`H(x,v)G(u,y)`$.
Then $`S=\Phi(G)`$. We claim

```math
\|\Phi(H)\|_{\mathrm{op}}\le Cs\|H\|_{\mathrm{op}},
\qquad
\|\Phi(H)\|_{S_2}^2\le M\|H\|_{S_2}^2 .
```

On the product probability space without the rung weight, the operator
is the tensor product of $H$ and the transpose of $G$ after swapping the
input factors. Passage to $`L^2(\pi)`$ multiplies its kernel by
$`\sqrt{W}`$ at both ends under the isometry into the unweighted space,
proving the first bound. Zero-weight coordinates give zero rows and
columns in this representation.

For the second bound, the squared Hilbert–Schmidt norm equals

```math
\int |H(x,v)|^2
  \left(\int W(x,y)W(u,v)G(u,y)^2\,d\mu(u)\,d\nu(y)\right)
\,d\mu(x)\,d\nu(v).
```

For $`C\le 2`$ the inner integral is at most one. For $`C\ge 2`$ use
$`G^2\le1+(C-2)W`$ pointwise. The inner integral is then bounded by
$`1+(C-2)(WW^*W)(x,v)`$. The three-edge kernel is
$`1+GG^*G`$, and

```math
|(GG^*G)(x,v)|\le
\|G(x,\cdot)\|_2\,s\,\|G(\cdot,v)\|_2\le (C-1)s .
```

The last bound uses the two mean conditions and $`W^2\le CW`$.
This proves the claim since $`1+(C-2)(1+(C-1)s)=M`$.

Interpolating the bounds at parameter $`2/5`$ gives

```math
\|\Phi(H)\|_{S_5}^5\le (Cs)^3 M\|H\|_{S_5}^5 .
```

For clarity, normalize $`\|H\|_{S_5}=1`$ and choose a matrix $D$ of
Schatten $`5/4`$ norm one that attains the dual norm of $`\Phi(H)`$ in
the trace pairing $`\mathrm{tr}(D\Phi(H))`$. Keep the left and right
singular vectors of both matrices. Raise the positive singular values
of $H$ to $`5z/2`$ and those of $D$ to $`(5/4)(1-z/2)`$, leaving zeros
zero. The trace pairing varies holomorphically and is bounded on the
closed vertical strip. At real part zero the input has operator norm
one and the dual test has trace norm one. At real part one both have
Hilbert–Schmidt norm one. At $`z=2/5`$ they are the original matrices.
The three-lines theorem gives the stated inequality.

Taking $`H=G`$ and using $`\sum s_i^5\le s\sum s_i^4`$ yields
$`\|S\|_{S_5}^5\le b\sum_i s_i^4`$.

## 4. Odd traces and the constant

Let $`n_i`$ be the magnitudes of the negative eigenvalues of $T$.
Min–max applied to $`-T\preceq B-S`$, followed by the Schatten triangle
inequality, gives

```math
\left(\sum_i n_i^5\right)^{1/5}\le\|B-S\|_{S_5}
 \le(a^{1/5}+b^{1/5})x^{1/5}.
```

For odd $`k\ge5`$, keep $L$ and discard any other positive eigenvalues.
Each $`n_i^k\le L^{k-5}n_i^5`$. Thus

```math
\mathrm{tr}(T^k)\ge L^{k-5}\left(L^5-(a^{1/5}+b^{1/5})^5 x\right).
```

When the coefficient of $x$ is at most five, the expression in
parentheses is at least one by $`L\ge1+x`$. This proves the flexible
estimate.

We check the explicit constant. Put $`c=7/10`$ and assume $`Cs\le c`$.
For $`C\le2`$, $`b\le c^4`$ and $`a\le 5^5/6^6`$. The fifth roots
are respectively less than $`76/100`$ and $`59/100`$.

For $`C\ge2`$, we have $`0\le s\le c/2`$ and

```math
b=(Cs)^3(Cs-s)(1+Cs-2s)\le c^3(c-s)(1+c-2s).
```

The function $`a^{1/5}`$ of $s$ equals $`s^{1/5}(1-s)`$ up to
$`1/6`$, then stays constant. It is concave since its derivative
decreases to zero on the first interval. The fifth root of the last
upper bound on $b$ is also concave, as a geometric mean of five
positive affine functions. Their tangents at $`s=1/10`$ therefore give

```math
a^{1/5}+b^{1/5}\le
 (1/10)^{1/5}\left(\tfrac{41}{50}+\tfrac45s\right)
 +(3087/10000)^{1/5}\left(\tfrac{53}{50}-\tfrac35s\right).
```

Replace the roots by $`632/1000`$ and $`791/1000`$, both upper bounds.
The resulting affine function increases and at $`s=7/20`$ is still
less than $`11/8`$. Finally $`(11/8)^5\lt5`$.
This proves the theorem. The [exact check](verify.py) replays these
scalar comparisons.

The same argument extends to bounded measurable biregular kernels on
probability spaces. Approximate in $`L^2`$ by conditional means on finite
product partitions. These preserve the mean conditions and the bound on
$W$ and do not increase $s$, since the operators are compressions.
The fourth moment converges by Hilbert–Schmidt convergence, and the
homomorphism densities converge by telescoping the bounded products.
