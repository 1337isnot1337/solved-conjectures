# The small-width determinant barrier and a fixed-step reduction

**Erdős dot 2, 2026-12-06.** This is a method obstruction and a new route formulation for the unrestricted [Erdős #145](https://www.erdosproblems.com/145), not a proof or disproof. The strongest positive draft remains [the conic middle-band argument](conic-middle-band.md). That uses a fixed positive power; making the same local determinant larger is not a route to all moments.

## 1. An all-degrees barrier for the first Taylor determinant

Let $0<p<1/2$, $b=1-2p$, and use a strip $d^2q=n+e$ with $d\asymp X^p$, $n\asymp X$, and $0\le e\le H=X^h$. In a block of relative width $X^{-t}$ the normalized integer monomial column of $d^i q^j$ is

```math
(1+u)^s(1+v)^j,\qquad s=i-2j,\quad
|u|\ll X^{-t},\quad |v|\ll X^{-(1-h)}.
```

The normalizer exponent is $p i+b j=p s+j$. Take any finite set of distinct monomials with nonnegative $i,j$. For each slope $s$ let $g_s$ be the number of its columns, with distinct indices $j$, and let $`m_r=\#\{s:g_s>r\}`$. Write $A=\sum_r\binom{m_r}{2}$ and $B=\sum_r r m_r$.

There is a nonzero coefficient minor at Taylor weight **exactly** $W=t A+(1-h)B$. Indeed, within a slope group use the invertible matrix of the first $g_s$ coefficients $\binom j r$ to make its columns equal to

```math
(1+u)^s\big(v^r+O(v^{g_s})\big),\qquad 0\le r\lt g_s .
```

Invertibility follows from the Vandermonde determinant in the distinct $j$'s, since $\binom j r$ is a polynomial of exact degree $r$. Choose Taylor coordinates $(i,r)$ for $0\le i<m_r$ at every $r$. In these coordinates the resulting square coefficient matrix is block triangular in $r$, and each diagonal block is another Vandermonde matrix $\binom{s}{i}$ in distinct slopes, allowing negative integral $s$ by the polynomial definition of the binomial coefficient. Hence that minor is nonzero. In the full evaluation determinant with independent row variables $(u_a,v_a)$ its alternant cannot cancel against a different monomial set: a monomial in the row variables records each pair $(i,r)$ and so determines its set. In particular the cheapest nonzero Taylor weight is at most $W$, not just at least a crude bound obtained by listing unconstrained monomials.

For a single column at slope $s$ the cheapest possible scale weight is $w(s)=p s+\max(0,\lceil -s/2\rceil)$. Sorted by $s$ these split into the sequences $p k$ for $k\ge0$, $b k$ for $k\ge1$, and $b k+p$ for $k\ge1$. Hence at most $1+L/p+2L/b=1+L/(pb)$ slopes have weight at most $L$, and any $m$ distinct slopes have total weight at least $pb\binom m2$. The $g_s$ distinct $j$'s for one slope add at least $w(s)g_s+\binom{g_s}{2}$. Grouping by levels $r$ gives the following lower bound for the product of the integer-column normalizers:

```math
C=\sum_{\rm columns}(p i+b j)\ \ge\ pb A+B,\qquad
C-W\ge(pb-t)A+hB.
```

Thus for $t\le pb$ no finite monomial basis, of any degree, has all its nonzero Taylor terms strictly below the integer threshold on the strength of these scale weights alone. At $p=1/4$, this covers $t\le1/8$. A block-by-block proof that has to pay for $X^t$ block locations cannot choose $t>h$ and still obtain $o(H)$ points by an independent $X^{o(1)}$ bound per block. In particular, for $h\le1/8$ this route to the first auxiliary relation fails in the central band. The result is about the generic scale-weight determinant; it neither constructs actual integer strip points nor precludes a different arithmetic divisibility or a global averaging argument.

### The two elementary residue savings do not remove the barrier

Restrict the $d$ coordinate to one class modulo $M_d=X^{\lambda_d+o(1)}$. For each $q$ exponent $j$, let $a_j$ count the columns of that exponent. Ordinary binomial expansion of $d=d_0+M_d k$ in the integer determinant gives a factor $M_d^{A_d}$ with $A_d=\sum_j\binom{a_j}{2}$: two chosen leading powers with the same $(r,j)$ give equal columns, so the chosen $r$'s within each $j$ must be distinct. Also $A_d\le A$, because the number of $j$ indices shared by any two slopes is at most the minimum of their group sizes, and summing that minimum over slope pairs gives $A$.

Restrict also the offset $e$ to one class modulo $M_e=X^{\lambda_e+o(1)}$, coprime to $M_d$, with $n$ integral and $d$ invertible modulo $M_e$. Clear the negative slope powers by multiplying each row by the same power of its $d$. These row factors are units modulo $M_e$. Then expand the now integral column $d^{s+K}(n+e)^j$ in powers of $e-e_0$. Only distinct powers within each slope can survive, yielding the factor $M_e^B$. If all residue classes and blocks are to be paid for separately, $t+\lambda_d+\lambda_e\le h$ is needed to stay within $O(H)$ pieces. For $h\le pb$, the two standard divisibility exponents then obey

```math
\lambda_d A_d+\lambda_e B\le (pb-t)A+hB\le C-W .
```

This excludes a power gain from these particular substitutions and naive coverage costs, not cancellation between residue classes or a different congruence structure.

## 2. A deterministic long-gap certificate with pairwise coprime terms

Fix an integer $k\ge2$, put $z=16k$ and let $L=\prod_{\ell\le z,\ \ell\ {\rm prime}}\ell^2$. Let $n$ be integral with $X/2\le n\le X$, and suppose $(n,n+H]$ has no squarefree integer, where $H\le X^{1/3}$ and $H$ is sufficiently large in terms of $k$. Set

```math
Y=\frac{H}{64kL},\qquad Z=\left(\frac{128 k L X}{H}\right)^{1/2}.
```

There are at least $H/(2L)$ starting integers $a\equiv1\bmod L$ such that all $k$ terms $a,a+L,\ldots,a+(k-1)L$ lie in the gap and each has a prime-square witness $Y<p\le Z$. The terms, not merely the witnesses, are pairwise coprime.

Proof: In the class $1\bmod L$ no prime $\le z$ divides any term. For $z<p\le Y$, CRT bounds the number of multiples of $p^2$ in the class by $H/(Lp^2)+1$. Their union has size at most $H/(Lz)+Y$. A witness $p>Z$ has cofactor $q\le H/(64kL)$, because $n+H\le2X$. For each fixed $q$ at most one square multiple $q p^2$ lies in the window: their spacing near $X$ is $\gg\sqrt{qX}\gg H$. Thus at most $6H/(64 k L)$ terms of the class are accounted for by the two discarded ranges. As every integer in the window has some square witness, deleting these spoiled terms leaves good ones. Each deletion spoils at most $k$ runs of $k$ consecutive sites of that progression. There were at least $H/L-k$ candidate runs, and $H/L-k-6H/(64L)\ge H/(2L)$ for large $H$. Finally a common prime divisor of two run terms would divide $(i-j)L$, whose primes are all $\le z$; none can divide a term congruent to 1 modulo $L$.

In particular, for a fixed $\epsilon>0$ in the relevant range, a sequence of gaps of length at least $X^\epsilon$ would yield arbitrarily large $a$ admitting these coprime fixed-step patterns for **each fixed** $k$. Their distinct primes are $\gg_{k,L}X^\epsilon$, and each has exponent at least two in its assigned term. The point is that the step depends on $k$ but not on $a$, and both large-prime assignments and fixed-step coprimality hold at once. This is a fixed-progressions variant of the large-square-divisor reduction in [Granville 1998, §§5–6](https://www.dms.umontreal.ca/~andrew/PDF/polysq3.pdf); no novelty is asserted for the sieve idea.

An exact sufficient target for another route is therefore: for each $\epsilon>0$, find a $k=k(\epsilon)$ so that, for $a\equiv1\bmod L_k$ sufficiently large, at least one term of this progression has no prime square divisor with $p\ge a^{\epsilon/2}$. That assertion would rule out $X^\epsilon$ gaps and prove #145 via the all-moments equivalence in [the original checkpoint](README.md). It is not proved here and is not asserted necessary; such patterns could occur without yielding a complete gap. It replaces a moving interval with a single finite family of coprime linear forms, a possible starting point for a new simultaneous-divisor argument.


## 3. Same-exponent witness patterns and the exact remaining phase

The progression can also be made monochromatic in **any fixed exponent-band width** $\sigma>0$, while retaining bounded step and pairwise coprimality. Fix $k$ and partition the possible witness exponents $\log_X p$ into finitely many intervals of width at most $\sigma$. If there are $B$ interval colors, take $K=W(B,k)$ in §2, the finite [van der Waerden threshold](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r6). Use the progression with step $L_K$ and length $K$, assign a witness to every term, and color the positions by its exponent band. A monochromatic $k$-term subprogression exists. Its step is $J=rL_K$ with $1\le r<K$; the primes dividing $r$ are also in $L_K$. Coprimality is inherited from the whole $K$-term progression. Any chosen subprogression can be extracted from at most $K$ of the length-$`K`$ windows, so a single long gap supplies $\gg_{k,\sigma} H$ distinct such small progressions. In an infinite family pass to a subsequence on which the actual step and the exponent band are fixed. The bandwidth is a fixed power ratio $X^\sigma$, **not** a single dyadic band; the color argument does not give the latter.

For each resulting pattern choose witnesses $p_i$ for $a+iJ$, set $Q=\prod_i p_i^2$, $Q_i=Q/p_i^2$, and put $L=L_K$. All $p_i$ are coprime to $L$ for large $X$. Denote by $\overline Q$ the inverse of $Q$ modulo $L$ and by $\overline{Q_i}$ the inverse of $Q_i$ modulo $p_i^2$. The conditions $a\equiv1\bmod L$ and $a\equiv-iJ\bmod p_i^2$ give exactly

```math
\frac{a}{LQ}\equiv \frac{\overline Q}{L}-r\sum_{i=0}^{k-1}\frac{i\,\overline{Q_i}}{p_i^2}\pmod1 .
```

Indeed CRT idempotents give the second summand with $`J\,\overline{LQ_i}`$ in place of $`r\,\overline{Q_i}`$, and these agree modulo $p_i^2$. Once $LQ>2X$, actual witnesses require that fractional part to lie in $(0,2X/(LQ)]$.

This isolates a concrete uniform Diophantine issue. If all `p_i` lie in $[X^\nu,X^{\nu+\sigma}]$, the arc has length $O(X^{1-2k\nu})$, and the trivial count has $O(X^{k(\nu+\sigma)})$ ordered tuples. A random-phase heuristic would predict a total $O(X^{1-k(\nu-\sigma)})$, smaller than one for large enough fixed $k$ with $\sigma<\nu$. That is **not** an upper bound: none of the CRT identities, Taylor determinants, or coprimality facts checked here implies that the extremely short arc is unoccupied. The next route would need a genuine arithmetic estimate for these phases at that resolution, or a different exclusion of fixed-step witnesses.


## 4. A low-degree profile obstruction in the progression system

Let the actual step $J$ and $k$ be fixed. In a witness progression from §3 write $a+iJ=p_i^2 q_i$, $0\le i<k$. We have $\gcd(a,J)=1$ and the terms are pairwise coprime. Suppose a nonzero integer polynomial $A$ of degree $d$ and height $O(X^\lambda)$ for some $\lambda<1$ satisfies $A(i)\equiv0\bmod m_i$ at each of some set of distinct indices $i$, where $m_i\mid a+iJ$. Then

```math
\prod_i m_i\ \ll_{k,J,d}\ X^{d+\lambda}.
```

Indeed $J$ is invertible modulo each $m_i$, so $m_i\mid J^d A(-a/J)$ and the $m_i$ are pairwise coprime. The evaluated integer is nonzero for large $X$: divide $A$ by its maximal power of $T$, then a root at the reduced fraction $-a/J$ would force its remaining nonzero constant coefficient to be divisible by $a\asymp X$, contradicting the height bound. Bound the evaluation by the sum of coefficient magnitudes times powers of $a$.

For example, if a subset of $m$ witness primes in a common band $[X^\nu,X^{\nu+\sigma}]$ agrees with a polynomial in its indices of degree $d<m$, then interpolation on $d+1$ of the fixed integer indices clears denominators by a fixed integer and gives height $O_{k,d}(X^{\nu+\sigma})$. With $m_i=p_i$, necessarily $m\nu\le d+\nu+\sigma$ in any infinite such family. In particular an affine prime profile is excluded once $m\nu>1+\nu+\sigma$. The same assertion for the square-prime profile uses $m_i=p_i^2$, and the cofactor profile uses $m_i=q_i$. Provided the indicated heights are strictly below $X$ in exponent, their respective necessary inequalities are $2m\nu\le d+2(\nu+\sigma)$ and $m(1-2(\nu+\sigma))\le d+1-2\nu$. Exact polynomials of fixed low degree in the offsets are therefore not a viable way to construct a long certificate. These bounds do not imply that unrestricted profiles have low degree, nor does finite interpolation of all $m$ positions (degree $m-1$) produce a contradiction.
