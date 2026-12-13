# Bounding the contribution of derangement types

Use the [notation and two subset estimates](ALL-DEGREES.md). In this part $n\ge54$. We must bound $E_{\lambda,\nu}$ when $M>12$ through degree 180, or $M>m(n)$ from degree 181 on.

For $0\le i\le n$ let $A(n,i)$ be the sum, over all derangement types $\pi$ of size $n$, of the number of subsets of positions of weight $i$. The generating function is

```math
\sum_{n,i} A(n,i)X^nY^i
=\prod_{j\ge2}\frac1{1-X^j(1+Y^j)}.
\tag{D1}
```

Indeed a run of $k$ copies contributes $X^{jk}(1+Y^j)^k$. Write $B(n;l,h)=\sum_{i=l}^h A(n,i)$.

## A first-row bound

Transpose as necessary so that $\lambda=(L,\sigma)$ with $L=L_\lambda$. Thus $L\ge\sqrt n$. Write $n-L=qL+r_0$ with $0\le r_0\lt L$. The hook-length formula gives

```math
\frac{f^\lambda}{f^\sigma}
=\binom nL\prod_{i=1}^L
\frac{L-i+1}{L-i+1+\sigma'_i}
\ \ge
\ g(n,L):=\frac{\binom nL}{\binom{L+q}q}
\frac{L+q+1-r_0}{L+q+1}.
\tag{D2}
```

To maximize the product of the denominators, balance the heights $\sigma'_i$, including zero heights. If two heights differ by at least two, decrease the last occurrence of the maximum and increase the first occurrence of the minimum. The heights stay decreasing in the weak sense, and the two denominators become closer with fixed sum. Their product increases. Iteration terminates at $r_0$ heights $q+1$ followed by heights $q$, giving (D2). In particular

```math
g(n,n-d)=\binom nd\,\frac{n-2d+1}{n-d+1}
\qquad(0\le d\le n/2).
```

Since $b_\nu\le f^\nu$, deleting the bead which ends rightmost gives

```math
E_{\lambda,\nu}
\le \sum_\pi b_\lambda(\pi)/f^\lambda
\le\frac{B(n;L,\min(n,2L-1))}{g(n,L)}.
\tag{D3}
```

Here and below $\pi$ runs over derangement types of size $n$. Use the deleted positions for the subset in (D3). The same bound works with $\nu$ in place of $\lambda$.

If both longest sides exceed $3n/4$, then $M\le n/2$. Use the **retained** positions for each diagram and apply the binary-word bound (2) in the [main proof](ALL-DEGREES.md). This gives

```math
E_{\lambda,\nu}
\le\frac{\binom Md B(n;0,M)}
 {g(n,n-d)g(n,n-r)}
\le\frac{B(n;0,M)}{g(n,n-M)}.
\tag{D4}
```

For the second inequality choose disjoint sets of sizes $d,r$ to get $`\binom nd\binom nr\ge\binom nM\binom Md`$. The function $`c(u)=(n-2u+1)/(n-u+1)`$ is positive and log-concave on $[0,n/2]$, with $c(0)=1$. Thus $c(d)c(r)\ge c(M)$.

### Accounting for the initial column

For $54\le n\le180$ we tighten (D3). A reduced path starting at $(1^c)$ has at most $f^{\sigma/(1^c)}$ possible standard refinements for fixed strip lengths. Put $d=n-L$ and $h=L-1$, padding $\sigma$ with zeros to $h$ parts. For $0\le c\le\min(d,h)$,

```math
\frac{f^{\sigma/(1^c)}}{f^\sigma}
\le P_c:=\min\left(1,
\binom hc\prod_{a=0}^{c-1}\frac{d+ah}{h(d-a)}\right).
\tag{D3a}
```

To prove this, use the exponential specialization of Jacobi–Trudi, sending $`h_j`$ to $`1/j!`$ and a skew Schur function of degree $`k`$ to its standard tableau count divided by $`k!`$. The latter identity also follows by extracting the coefficient of a squarefree monomial in the determinant. With $`(x)_j=x(x-1)\cdots(x-j+1)`$, take $`x_i=\sigma_i+h-i`$. Multiplying row $`i`$ by $`x_i!`$ turns the ordinary determinant into that of $`(x_i)_{h-j}`$. The skew determinant increases the degrees in the first $`c`$ columns by one. Its ratio to the ordinary determinant is

```math
(d)_c\frac{f^{\sigma/(1^c)}}{f^\sigma}
=\sum_{1\le i_1\lt\cdots\lt i_c\le h}
\prod_{a=1}^c(\sigma_{i_a}+c-a).
\tag{D3b}
```

Indeed the ratio is $`(-1)^c`$ times the coefficient of $`(t)_{h-c}`$ in $`\prod_i(t-x_i)`$. For $`c>0`$ substitute the expansion of that polynomial at each $`x_i`$ to eliminate the column of degree $`h`$ and move the missing degree $`h-c`$ into place. For $`c=0`$ the ratio is one. Multiply the polynomial factors from the last index to the first. At index $`i`$, use $`(t-x_i)(t)_k=(t)_{k+1}+(k-x_i)(t)_k`$. If the term of unchanged degree is chosen precisely at indices $`i_1,\ldots,i_c`$, its multiplier at $`i_a`$ is $`-(\sigma_{i_a}+c-a)`$, giving (D3b).

The right side of (D3b) can only increase under averaging two adjacent unequal parts, now allowing real entries. Terms using just one of the pair have constant sum in pairs. Terms using both have two factors of fixed sum that move closer together, since the earlier part has the larger offset. Repeatedly averaging across the largest adjacent drop gives the constant vector $`d/h`$ in the limit. The entries stay weakly decreasing and each step reduces the sum of squares by half the squared drop. Evaluation at that vector proves (D3a), with the additional bound one by filling the column first.

Consequently we may replace the numerator in (D3) by

```math
\sum_{c=0}^{\min(d,h)}A(n,L+c)P_c.
\tag{D3c}
```

## A norm bound for shorter sides

Use the Hall inner product with the Schur basis orthonormal. Let $U_j$ add a ribbon of length $j$ with coefficient one. On the map from degree $a-j$ to degree $a$,

```math
\|U_j\|=\sqrt{j\lfloor a/j\rfloor}.
```

To see this, use $a$ beads with positions $\lambda_i+a-i$, including zero rows. At each shape put the sign of the permutation taking decreasing bead order to order by residue modulo $j$, with decreasing position within each residue. A $j$-move preserves the order within each residue. The quotient of the two signs is therefore $(-1)$ to the number of beads crossed. By Murnaghan–Nakayama, changing signs on the source and target bases turns $U_j$ into multiplication by $p_j$. The latter sends distinct orthonormalized power sums to orthogonal vectors of norms $`\sqrt{j(m_j+1)}`$, where $m_j$ counts the $j$-parts in the source. This proves the formula.

Let $D_j(0)=1$. For $a>0$ set $D_j(a)=0$ if $j>a$, and otherwise

```math
D_j(a)=D_{j+1}(a)+\sqrt{j\lfloor a/j\rfloor}\,D_j(a-j).
\tag{D5}
```

By separating a last part of size $j$, this sums products of operator norms over types with minimum part at least $j$. In particular $`\sum_\pi b_\lambda(\pi)\le D_2(n)`$ by applying the operators to the empty diagram and taking one coordinate.

The arithmetic mean of the hook lengths is

```math
u=\frac{\sum_i\lambda_i^2+\sum_i(\lambda'_i)^2}{2n}\le V:=\frac{L+n/L}{2}.
```

The formula follows by summing arms and legs. For the inequality, take the indicator of the diagram at a uniform point of the $L$ by $L$ square. Its conditional means given row and given column have orthogonal centered versions by independence of the coordinates. They are orthogonal projections of the centered indicator after subtracting its mean $n/L^2$. Thus the sum of their variances is at most the indicator variance. Substitution gives the inequality.

The arithmetic-geometric mean inequality and the hook-length formula now give

```math
E_{\lambda,\nu}\le D_2(n)V^n/n!.
\tag{D6}
```

## The effective bounds

Write $p_2(n)$ for the number of derangement types. The following simplifications are useful. If the weight of a subset of positions is at most $b$, it has at most $`\lfloor b/2\rfloor`$ members among at most $`\lfloor n/2\rfloor`$ positions. We can count the complement instead. Thus

```math
\begin{aligned}
B(n;l,h)&\le p_2(n)\Phi(n,\min(h,n-l)),
\\ \Phi(n,b)&=\sum_{i=0}^{\lfloor b/2\rfloor}\binom{\lfloor n/2\rfloor}i,\qquad
D_2(n)\le p_2(n)\sqrt{n!!}.
\end{aligned}
\tag{D7}
```

For the last inequality the squares of the successive operator norms, reading backward, are bounded by $n,n-2,n-4,\ldots$ until the product ends.

**Through 3600.** For each $n$ take the larger of the following two bounds.

* Maximize the smaller of (D3) and (D6) over $`\sqrt n\le L\le3n/4`$, using (D3c) in (D3) through degree 180. This handles any pair with either longest side at most $3n/4$.
* Maximize (D4) over the required $M$ up to $n/2$. This handles the remaining pairs.

The [integer check](VERIFICATION.md#derangement-estimates) bounds the sum of these costs from degree 54 through 180 by $95/1000$. From degree 181 through 3600 the cost at each degree is at most $8/(n(n-1))$. We continue with that bound in the infinite range.

**Beyond 3600.** Put $T=\sqrt n\ge60$. We use $p_2(n)\le\exp(2.57T)$. Indeed, for $t>0$ the logarithm of the ordinary partition generating function at $e^{-t}$ is

```math
\sum_{j\ge1}\frac1{j(e^{jt}-1)}
\le\frac{\pi^2}{6t}.
```

Bound the coefficient after multiplying by $e^{nt}$ and take $t=\pi/\sqrt{6n}$.

For $L\le6T$ we have $V\le37T/12$. Also $`\log(n!!)\le\log n+(n\log n-n+1)/2`$, by bounding the sum below its first term by half the integral of $\log x$ on $[1,n]$. From (D6), (D7) and $n!\ge(n/e)^n$,

```math
E_{\lambda,\nu}
\le e^{2.57T+1/4}T
\left(\frac{37e^{3/4}}{12\sqrt T}\right)^n
\le e^{2.57T+1/4}T(0.85)^n
\le\frac8{n(n-1)}.
```

For $6T\le L\le3n/4$ put $x=L/n$ and use the binary entropy $`H(y)=-y\log y-(1-y)\log(1-y)`$, continuously extended to the endpoints. The elementary binomial bounds are

```math
\binom nL\ge\frac{e^{nH(x)}}{n+1},\qquad
\Phi(n,b)\le e^{(n/2)H(\min(b/n,1/2))}.
```

For the first bound take the mode of the binomial distribution with success probability $x$. For the second, if $b\le n/2$ weight the terms by powers of $b/(n-b)$ and use the binomial theorem. Otherwise use all subsets.

By (D2) we have $`g(n,L)\ge\binom nL/\binom{L+q_1}{q_1}`$ for $q_1=\lfloor(n-1)/L\rfloor$, since every column below the row in the balanced diagram has height at most $q_1$. With $z=L/T\ge6$,

```math
\log\binom{L+q_1}{q_1}
\le q_1\log(e(1+L/q_1))
\le T\,\frac{1+\log(1+z^2)}z
\le0.77T.
```

Here we increased $q_1$ to $n/L$ in the upper bound. The last function of $z$ is decreasing on this interval. Further,

```math
H(x)-\tfrac12H(\min(2x,1/2))\ge\min(x,1/4)\log2.
```

Up to $1/4$ the derivative of the left side is $`\log(2(1-x)/(1-2x))\ge\log2`$. On $[1/4,3/4]$ use symmetry and concavity of $H$. Substitution in (D3) and (D7) gives

```math
E_{\lambda,\nu}
\le(n+1)\exp\big((2.57+0.77-6\log2)T\big)
\le\frac8{n(n-1)}.
```

Finally, in (D4) we have $3T/2\le M\le n/2$ and $`g(n,n-M)\ge\binom nM/(n+1)`$. Since $H(y)\ge y(\log(1/y)+1-y)$,

```math
\frac n2 H(M/n)
\ge\frac{3T}4\big(\log(2T/3)+1-3/(2T)\big)
\ge3.49T.
```

Thus $`E_{\lambda,\nu}\le(n+1)^2e^{-0.92T}\le8/(n(n-1))`$. Each final exponential comparison with $8/(n(n-1))$ follows at $T=60$ and persists by logarithmic differentiation. This supplies the claimed bounds in [the induction](ALL-DEGREES.md).
