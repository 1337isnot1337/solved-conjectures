# Closed binary walks and the spectral radius on small sets

On the residues modulo a prime $`p`$, draw the two directed arrows $`z\mapsto xz`$ and $`z\mapsto xz+1`$ for $`x\ne0`$. Give them probabilities $`1-q,q`$, with $`0\lt q<1`$ fixed, and write $`P`$ for the transition matrix. For a nonempty vertex set $`A`$, let $`P_A`$ be its principal submatrix. A path loses its mass when it leaves $`A`$. The spectral radius $`r_A`$ measures the exponential rate at which the walk can survive there.

Let $`S_n`$ be the set of binary sums on $`1,x,\ldots,x^{n-1}`$. Let $`h_n`$ be the Shannon entropy, in nats, of the endpoint from zero with independent digits of bias $`q`$, and let $`e^{-E_n}`$ be its largest atom. Set $`h_0=0`$. When $`x^n\ne1`$, one has the exact identity

```math
 |S_n|=\min\{|A|:\mathop{\mathrm{tr}}(P_A^n)=1\}.
```

The unique smallest such set is $`A_*=(1-x^n)^{-1}S_n`$. Indeed, a length-$`n`$ word acts by $`z\mapsto x^n z+s`$, with $`s\in S_n`$. Its unique closed start is $`s/(1-x^n)`$. Starting at an intermediate vertex on that closed walk gives a cyclic rotation of the same word. Every vertex visited therefore belongs to $`A_*`$. Each word contributes its probability exactly once to the full trace. All words have positive probability, so a set has trace one precisely when it contains $`A_*`$.

## The forward walk killed on leaving a set

For every $`A`$, the maximum row sum of $`P_A^n`$ is bounded by the sum of the $`|A|`$ largest endpoint probabilities. Indeed, survival requires the final point to be in $`A`$, and the unrestricted endpoint from $`z`$ has the same law as the endpoint from zero translated by $`x^nz`$. In particular

```math
 r_A^n\le\|P_A^n\|_{\infty}\le |A|e^{-E_n}.
```

There is a converse at $`A_*`$. Draw an independent-digit word, let $`Z`$ be its closed start, and let $`B`$ be its first arrow. The vertex $`xZ+B`$ has the law of $`Z`$ by cyclic rotation. A Markov chain starting with this law and choosing each next bit from the conditional law of $`B`$ given its current vertex consequently stays in $`A_*`$ with probability one. Its joint law of starting vertex and $`t`$ bits has relative entropy $`tI(B;Z)`$ against choosing independent bits from the same initial law, by stationarity and the chain rule. The probability that the independent walk stays in $`A_*`$ for $`t`$ steps is at least $`e^{-tI(B;Z)}`$, by retaining only the survival event in relative entropy. Since $`H(Z)=h_n`$ and $`H(Z\mid B)=h_{n-1}`$, taking $`t`$th roots and passing to the limit proves

```math
 r_{A_*}\ge e^{-(h_n-h_{n-1})}\ge |S_n|^{-1/n}.
```

For the last inequality, $`h_n-h_{n-1}`$ is the information carried by the digit at power zero. Adding independent higher powers can only decrease this information. Thus the last increment is at most $`h_n/n\le\ln|S_n|/n`$. The weaker bound also follows immediately from $`1=\mathop{\mathrm{tr}}(P_{A_*}^n)\le |A_*|r_{A_*}^n`$.

A smaller witness comes from a single endpoint of mass $`e^{-E_n}`$. Fix its closed start $`z`$ and retain just the vertices on the corresponding length-$`n`$ loops. At time $`i`$ they are reachable from $`z`$ in $`i`$ steps and can return to $`z`$ in $`n-i`$ steps. These sets have sizes $`|S_i|`$ and $`|S_{n-i}|`$ since each word acts invertibly. The resulting strongly connected set $`A`$ has

```math
 |A|\le\min\{|S_n|,n|S_{\lfloor n/2\rfloor}|\},
 \qquad r_A\ge e^{-E_n/n}.
```

Every retained loop passes through $`z`$, and $`(P_A^n)_{zz}=e^{-E_n}`$. Concatenating loops proves the spectral bound.

## An equivalent expansion condition

For fixed $`q`$, subexponential growth of $`|S_n|`$ is equivalent to $`E_n=o(n)`$ along any sequence of widths tending to infinity. To see the reverse implication, take a largest subset of $`b`$ positions on which all binary sums are distinct. Conditioning on the other positions bounds the largest atom by $`\max(q,1-q)^b`$. The lexicographically least words representing the endpoints form a family of size $`|S_n|`$ whose shattered sets of positions all have distinct binary sums. Otherwise the larger of two equal-sum patterns could be replaced in a representative. The Sauer–Shelah bound gives $`|S_n|\le\sum_{j=0}^b\binom nj`$, which is subexponential if $`b=o(n)`$. The forward implication follows from $`E_n\le\ln|S_n|`$. [Subset-sum rank bound](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

Consequently, for any family with $`x^n\ne1`$ and $`n\to\infty`$, a uniform lower bound $`|S_n|\ge e^{cn}`$ for some $`c>0`$ is equivalent to the existence of $`\eta,\delta>0`$ such that every nonempty $`|A|\le e^{\eta n}`$ has $`r_A\le1-\delta`$ for all sufficiently large members of the family. In the forward direction the rank bound gives $`E_n\ge c'n`$, and the row-sum estimate applies with $`\eta=c'/2`$. In the reverse direction either $`A_*`$ already exceeds the size cutoff or its spectral radius forces $`|S_n|\ge(1-\delta)^{-n}`$. At an individual sequence of such marks, $`\ln|S_n|=o(n)`$ holds precisely when some sets of size $`e^{o(n)}`$ have $`r_A\to1`$. These two equivalences extend to nonidentity $`x`$ with $`x^n=1`$ by applying the loop construction at width $`n-1`$, since $`x^{n-1}\ne1`$ and $`|S_{n-1}|\le|S_n|\le2|S_{n-1}|`$. At $`x=1`$ the walk moves clockwise or holds, and every nonempty proper set has radius $`1-q`$.

For example, with fair bits, $`x=2`$ and $`n=\lceil\log_2p\rceil`$, reducing the integers from $`0`$ to $`2^n-1`$ gives every endpoint probability at most $`2/2^n`$. Thus every set of size at most $`p^\eta`$ has $`r_A\le 2^{\eta-1+o(1)}`$ for fixed $`0<\eta<1`$. For general high-order $`x`$, the missing estimate is a uniform gap for these killed forward transition matrices at logarithmic width. [Arithmetic criterion for the uniform bound](binary-growth-from-the-order-or-a-moving-rational-return.md)

## A quantitative escape bound in terms of the number of vertices

Take fair arrows, write $`\mathcal L=\ln p`$, and let $`k=|A|\ge2`$ and $`t=\lceil\ln(2k)/\ln(3/2)\rceil`$. Suppose $`\varphi(\mathop{\mathrm{ord}}_p x)\ge t`$ and $`t\ln(2t)\le c\mathcal L`$ for a sufficiently small absolute $`c>0`$. Uniformly for sufficiently large $`k`$ one has

```math
  1-r_A\gg \left(\frac{\ln\ln\ln k}{\ln\ln k}\right)^3.
```

There is an arithmetic conclusion at the observed prime. Put $`s=-\ln r_A`$. Along any sequence under these hypotheses with $`s\to0`$, some nontorsion algebraic unit has a monic minimal polynomial $`D`$ satisfying

```math
  D(x)=0\pmod p,\qquad \ln M(D)\le(1+o(1))s,\qquad
  \deg D\ll\frac{\ln(2k)}{\ln(1/s)}.
```

To prove both bounds, assume $`r_A\ge3/4`$. At least one row of $`P_A^t`$ has sum at least $`r_A^t`$. From that vertex at least $`(2r_A)^t\ge 2k`$ distinct bit strings stay inside $`A`$. Two reach the same endpoint. Subtract their binary polynomials, remove the initial power of the variable, and normalize the leading sign. The resulting polynomial $`F`$ has coefficients in $`\{-1,0,1\}`$, unit leading and constant coefficients up to sign, degree below $`t`$ and $`F(x)=0`$ modulo $`p`$. Take any monic irreducible factor $`D`$ with $`D(x)=0`$ modulo $`p`$. A cyclotomic factor of index $`j`$ would give $`\mathop{\mathrm{ord}}_p x\mid j`$ and hence $`\varphi(\mathop{\mathrm{ord}}_p x)\le\varphi(j)\lt t`$. For a complex root $`\alpha`$ of $`D`$ write $`d=\deg D`$ and $`H=\ln M(D)`$. Then $`d\lt t`$ and $`0<H\le\tfrac12\ln t`$, the upper bound following from the coefficient two-norm of $`F`$.

Every width-$`m`$ signed difference $`G`$ that vanishes at $`x`$ and is nonzero at $`\alpha`$ has nonzero integral norm divisible by $`p`$. Bounding it conjugate by conjugate gives

```math
  p\le |N(G(\alpha))|\le m^d e^{(m-1)H}.
```

Choose $`m=\lfloor\mathcal L/(2H)\rfloor`$. Dobrowolski's theorem gives $`H\gg(\ln\ln t/\ln t)^3`$ for large $`t`$, with bounded degrees covered by decreasing the constant. In particular $`\ln^+(1/H)=O(\ln(2t))`$, where $`\ln^+u=\max(0,\ln u)`$. The size condition gives $`t\ln\mathcal L\le\mathcal L/4`$ and $`t\ln^+(1/H)\le\mathcal L/8`$ on taking $`c`$ sufficiently small and $`p`$ sufficiently large. For the first bound use that $`\ln u/u`$ decreases and evaluate it at $`u=t\ln(2t)/c`$. Thus $`d\ln m+(m-1)H\lt\mathcal L`$. All modular width-$`m`$ binary collisions hold at $`\alpha`$, and reduction gives the converse. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

At $`\alpha`$ the largest atom is at most $`e^{-mI(H)}`$, where $`I(H)\gg\min(H,1)`$ and $`I(H)/H\to1`$ as $`H\to0`$. Using the row-sum bound and $`m\ge\mathcal L/(3H)`$ gives

```math
  s\ge I(H)-\frac{3H\ln k}{\mathcal L}.
```

The loss is at most $`I(H)/2`$ since $`H/I(H)\ll1+\ln t`$ and $`t\ln(2t)\le c\mathcal L`$. This proves the bound on $`1-r_A`$ by Dobrowolski. When $`s\to0`$, it forces $`H\to0`$ and $`k\to\infty`$. The ratio $`\ln k/\mathcal L`$ then tends to zero, proving $`H\le(1+o(1))s`$. [Bound on the largest native binary atom](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For the degree improvement choose $`b=\lfloor1/s\rfloor`$ and use width $`db`$. This is at most $`m`$ for sufficiently small $`s`$, since $`d\le t`$, $`H\ll s`$, and $`t/\mathcal L\to0`$. Collision equivalence therefore still holds. For $`b`$ consecutive blocks of $`d`$ digits, each block is a power basis of $`\mathbb Z[\alpha]`$ up to an invertible integral basis change. Fourier inversion and Hölder on the dual torus give a maximum atom at most $`(C/\sqrt b)^d`$, since $`\int_0^1|\cos(\pi u)|^b\,du\le C/\sqrt b`$. The row bound gives $`r_A^{db}\le k(C/\sqrt b)^d`$. Taking logarithms and using $`bs\le1`$ proves $`d\ll\ln(2k)/\ln(1/s)`$. [Power-basis estimate](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)
