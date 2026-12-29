# Rounding the relaxed polytope of compact moments

Let a monic integral polynomial of even degree $`D=2n`$ have power sums $`s_1,\ldots,s_K`$. Take one coordinate $`u_q`$ per order $`q>2`$ with $`\varphi(q)\le D`$. Impose $`u_q\ge0`$, $`\sum_q\varphi(q)u_q=D`$ and $`\sum_q c_q(j)u_q=s_j`$ for $`1\le j\le K`$, where $`c_q(j)`$ is the Ramanujan sum. Let $`m_{\rm R}`$ and $`m_{\rm Z}`$ be the least possible maximum coordinate over real and integral solutions. An infeasible problem has value $`+\infty`$.

**Additive rounding.** Write $`L=\log(3n)`$. For fixed $`A>0`$, all sufficiently large $`n`$, and $`1\le K\le A L^4`$,
```math
 m_{\rm R}\le n/L^{40}
 \quad\Longrightarrow\quad
 \lceil m_{\rm R}\rceil\le m_{\rm Z}\le\lceil m_{\rm R}\rceil+1 .
```
More generally the conclusion holds along any sequence with $`K^9\log^2(2K)\max(1,m_{\rm R})=o(D)`$. The bound uses the integrality of the input polynomial, including when its roots are unrelated to the unit circle. The [bounded-multiplicity construction](multiplicity-in-the-integer-polytope-of-compact-salem-moments.md) supplies the signed primitive orders used below.

## The degree cost of the rounded residual

For any vector of moments write $`a_d=d^{-1}\sum_{j\mid d}\mu(d/j)s_j`$ for $`1\le d\le K`$. The Euler product of the reciprocal polynomial with constant coefficient one gives integers $`a_d`$ for the native moments. For any real feasible point the identity $`c_q(j)=\sum_{d\mid(q,j)}d\mu(q/d)`$ instead gives
```math
 a_d=\sum_{q:\,d\mid q}\mu(q/d)u_q .
```
Here the sum runs over allowed orders which are multiples of $`d`$. Put $`m=m_{\rm R}>0`$ and choose a feasible point attaining this value. Uniformly in $`d`$,
```math
 \sum_{q:\,d\mid q}u_q\ll \sqrt{Dm/\varphi(d)}.
```
Indeed $`\varphi(dr)\ge\varphi(d)\varphi(r)`$. The number of $`r`$ with $`\varphi(r)\le X`$ is $`O(X)`$, as proved in the linked construction. Below that cutoff use the cap, and above it use the degree budget. Take $`X=\sqrt{D/(m\varphi(d))}`$. When $`X<1`$ the degree budget alone works. The same order count gives $`\sum_{d\le K}\varphi(d)^{-1/2}\ll\sqrt K`$ by summing over dyadic totient intervals up to $`K`$. Consequently
```math
 \sum_{d\le K}|a_d|\ll\sqrt{DmK},
 \qquad
 \sum_{d\le K}d|a_d|\ll\sqrt{Dm}\,K^{3/2}.
```

Choose a sufficiently large absolute constant $`C`$ and reserve $`\epsilon D=CK^6\log(2K)`$ units of degree. In the stated range $`0<\epsilon<1`$. Scale both degree and moments by $`1-\epsilon`$. The scaled real point satisfies the integer cap $`b=\lceil m\rceil`$. Choose a vertex of the scaled slice in $`[0,b]`$ and round all its entries down. At most $`K+1`$ entries were fractional, since more free columns would have a linear dependence preserving all $`K+1`$ equalities in both directions.

Subtract the resulting integral product from the native data in the degree and moment coordinates. Its remaining degree is even and at least $`\epsilon D`$. The residual Euler coordinates $`a'_d`$ are integers and are the sum of $`\epsilon a_d`$ and the errors from the at most $`K+1`$ fractional coordinates. Each such coordinate contributes at most one in absolute value to each $`a'_d`$. Thus
```math
 U=\sum_{d\le K}|a'_d|\ll K^2+\epsilon\sqrt{DmK},
 \qquad
 V=\sum_{d\le K}d|a'_d|\ll K^3+\epsilon\sqrt{Dm}\,K^{3/2}.
```
For fixed $`C`$, the hypothesis makes $`\epsilon\sqrt{Dm}/K^{3/2}=CK^{9/2}\log(2K)\sqrt{m/D}=o(1)`$. It follows that $`U\ll K^2`$ and $`V\ll K^3`$ with absolute implied constants independent of the chosen $`C`$ for all sufficiently large degrees.

Choose a prime $`q>\max(K,3)`$ of order $`O(K)`$. Give each of the $`U`$ separate signed units in the $`a'_d`$ a private prime $`p>q`$. They can all be chosen $`O((K+U)\log(2K+2U))`$ by the prime number theorem. For a positive unit of index $`d`$ take one copy of every order $`epq`$ with $`e\mid d`$. For a negative unit take the orders $`ep`$. These are distinct across units and nonreal. At every $`j\le K`$ their moment is $`+d`$ or $`-d`$ when $`d\mid j`$ and zero otherwise. Their total degree is at most $`q\max p\,V\ll K^6\log(2K)`$, using $`\sum_{e\mid d}\varphi(e)=d`$. If $`U=0`$ this cost is zero. Choose $`C`$ larger than the absolute degree-cost constant with room for $`6K^2+2`$. The remaining even degree $`R`$ exceeds $`6K^2`$.

## Squarefree padding disjoint from the correction

Let $`r=2^a>K`$ and $`s=3^b>K`$ be the least such powers, so $`rs\le6K^2`$. There is a unique $`1\le t\le s`$ with $`(r/2)t\equiv R/2\pmod{s}`$. Write $`R=rt+2su`$ with $`u\ge1`$. Use the polynomial
```math
                  (X^{rt}+1)\Phi_3(X^{su}) .
```
Both factors are squarefree, have no real roots, and have zero moments through $`K`$ since $`rt,su>K`$. The first has roots with orders of 2-adic valuation at least $`a+1`$ and 3-adic valuation at most $`b`$, because $`t\le s`$. Every root of the second has order of 3-adic valuation at least $`b+1`$. The private orders have 2-adic valuation below $`a`$ and 3-adic valuation below $`b`$, since $`e\le K`$ and $`p,q>3`$. Hence the correction and padding together are squarefree. Adding them to the integral bulk increases every multiplicity by at most one. This proves the bound.

There is also a squarefree range for the original slice. If $`K\le A L^4`$ and $`m_{\rm R} K^3\log(2D)=o(1)`$, apply the private-prime construction to the full native Euler coordinates without extracting a bulk. Its degree is
```math
 O\big((K^{7/2}\sqrt{Dm_{\rm R}}+K^3 Dm_{\rm R})\log(2D)\big)=o(D).
```
The same padding gives $`m_{\rm Z}=1`$.

## An exact fractional instance

At degree eight take $`K=3`$ and moments $`(0,-4,0)`$ from $`\Phi_3^2\Phi_6^2`$. The midpoint of the coordinate vectors of $`\Phi_4\Phi_6\Phi_{10}`$ and $`\Phi_3\Phi_4\Phi_5`$ has these moments and cap one. No squarefree integer point has this prefix. Indeed the degree-eight squarefree products with second moment $`-4`$ and first moment zero have third moment $`3`$ or $`-3`$. The displayed native product has cap two. Thus $`m_{\rm Z}=\lceil m_{\rm R}\rceil+1`$ in this finite slice. This instance concerns the gap itself at finite degree. The asymptotic rounding theorem supplies uniform control in the stated range. [Exact example and disjoint-padding replay](verify_relaxed_compact_moment_rounding.gp).
