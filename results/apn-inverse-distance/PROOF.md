# Distance from the inverse to another APN map

## Statement

Let $`K=\mathbb F_Q`$, $`Q=2^n`$, with $`n\ge3`$ odd. Put $`I(0)=0`$ and $`I(x)=1/x`$ otherwise. An almost perfect nonlinear (APN) map $`G:K\to K`$ takes each value at most twice under each nonzero derivative $`z\mapsto G(z+a)+G(z)`$. Write $`\chi(z)=(-1)^{\mathop{\mathrm{Tr}}_{K/\mathbb F_2}(z)}`$ and

```math
 M=\max_{v\in K^\times}\left|\sum_{z\in K^\times}\chi(vz+1/z)\right|,
 \qquad \ell=\left\lceil\frac{Q-5-M}{6}\right\rceil.
```

**Theorem.** If $`G\ne I`$ is APN and $`d`$ is its Hamming distance from $`I`$, then

```math
 d\ge\ell+2,\qquad
 2\ell\le d+\sqrt{2Q+(6\sqrt Q+20)d}.
```

In particular $`d\ge Q/3-O(Q^{3/4})`$. No permutation assumption on $`G`$ is needed.

This answers the [inverse-function part of Mihaila and Thornburgh's Open Problem 8.5](https://arxiv.org/pdf/2509.02280v3#page=27). Their [Theorem 1.3](https://link.springer.com/article/10.1007/s12095-026-00908-9#FPar3) gives $`d\ge\ell+1`$. Their Kloosterman sum includes the term at zero, so subtracting one gives precisely the sum above. The proof below first uses all changed inputs simultaneously. Equality in the old bound would force particularly strong conditions on every pair of them.

## Triples at a changed input

Let $`D=\{x:G(x)\ne I(x)\}`$. For any point $`(x,g)`$ off the inverse graph, write $`\mathcal T(x,g)`$ for the collection of unordered triples of distinct inputs satisfying

```math
 a+b+c=x,\qquad I(a)+I(b)+I(c)=g.
```

Write $`E(x,g)`$ for the union of these triples. Within a collection, no triple contains $`x`$, and no two triples share an input. Indeed a repeated coordinate in the sum would force $`g=I(x)`$. Given an input $`a`$, the other two must give a prescribed pair sum on the inverse graph. The APN property says that a nonzero pair sum specifies at most one unordered pair. We recall the derivative calculation for $`I`$ below.

By [Mihaila and Thornburgh, Theorem 6.3](https://link.springer.com/article/10.1007/s12095-026-00908-9#FPar62), every collection has at least $`\ell`$ triples. For each $`x\in D`$ put $`E_x=E(x,G(x))`$. Every triple at this new point meets $`D`$. Otherwise it and the new point give four distinct graph points of $`G`$ summing to zero, contrary to APN. Consequently

```math
 |E_x\cap D|\ge|\mathcal T(x,G(x))|\ge\ell,\qquad d\ge\ell+1.
```

If $`d=\ell+1`$, then for **every** changed input the collection has exactly $`\ell`$ triples and $`D\setminus\{x\}\subseteq E_x`$. Each triple contains exactly one changed input.

## Pairwise correlation of the incidence signs

Let $`r_x(z)=2\mathbf{1}_{E_x}(z)-1`$. We show that for each $`x\in D`$, at most two indices $`y\in D`$, including $`x`$, need the trivial bound $`Q`$ on the inner product of their signs. All other indices satisfy

```math
 \sum_{z\in K}r_x(z)r_y(z)\le6\sqrt Q+20.
```

Fix $`x`$ and put $`g=G(x)`$. For $`z\ne x`$ set $`a=x+z`$, $`w=g+I(z)`$. Membership in $`E_x`$ means that $`I(u)+I(u+a)=w`$ has a solution. The right side cannot be zero. The two inputs $`0,a`$ give the value $`1/a`$. All other solutions satisfy

```math
 (u/a)^2+u/a=1/(aw).
```

This gives two solutions exactly when the absolute trace on the right is zero, since the map $`b\mapsto b^2+b`$ has kernel of size two and image the trace-zero hyperplane. Neither solution is an endpoint. Because $`n`$ is odd, the trace of one is one, so the two cases are disjoint. This proves the asserted APN property of $`I`$.

For $`z\ne0`$ the right side is the rational function

```math
 R_x(z)=\frac{z}{(x+z)(1+gz)}.
```

Use its reduced form. There is no pole at infinity. Its pole set is $`\{x,1/g\}`$ if $`xg\ne0`$, $`\{x\}`$ if $`g=0`$, and $`\{1/g\}`$ if $`x=0`$. These are nonempty sets of simple poles because $`g\ne I(x)`$. A two-element set determines at most two possible first inputs $`x`$, and a singleton $`\{b\}`$ permits only $`0,b`$. This proves the claimed multiplicity bound on pole sets.

Away from the poles and $`z=0`$, $`r_x(z)=\chi(R_x(z))`$ except possibly when $`aw=1`$. That equation reduces to $`gz^2+gxz+x=0`$, with at most two roots since $`(x,g)\ne(0,0)`$.

For different pole sets the sum $`R_x+R_y`$ still has a simple pole and at most four, all finite and simple. It cannot equal $`H^2+H+c`$ for a rational function $`H`$ because every pole of such an expression has even order. For a rational function with $`s`$ simple poles and no other poles, the Artin–Schreier character bound is $`2(s-1)\sqrt Q+1`$ in absolute value over the finite nonpoles. See [Carmon, Theorem 3.1, equations (3.5)–(3.6)](https://arxiv.org/pdf/1409.3694#page=5). The function already has odd pole orders, so no rational change of variable is needed. The same estimate applied to $`vz+1/z`$, with simple poles at zero and infinity, gives $`M\le2\sqrt Q+1`$.

Extend the character of the rational sum by zero at its poles. Outside the union of the two pole sets, the input zero and at most four exceptional roots, this character agrees with $`r_xr_y`$. Changing at most nine terms costs at most 18. Thus the inner product is at most $`6\sqrt Q+19`$, proving the stated estimate even when a common pole cancels.

## Simultaneous count

Put $`S(z)=\sum_{x\in D}r_x(z)`$. Summing the pair bounds gives

```math
 \sum_{z\in K} S(z)^2
 \le 2dQ+(6\sqrt Q+20)d^2.
```

The triple count gives $`\sum_{z\in D} S(z)\ge 2d\ell-d^2`$. Cauchy–Schwarz bounds this sum above by $`\sqrt{d\sum_z S(z)^2}`$. Divide by $`d>0`$ to obtain the second inequality in the theorem. Since $`d\le Q`$ and $`M\le2\sqrt Q+1`$, it gives the asymptotic bound.

Suppose $`d=\ell+1`$ and $`n\ge11`$. Write $`u=\sqrt Q\ge45`$. Then

```math
 d\ge\frac{u^2-2u}{6}\ge Q/7.
```

The second inequality of the theorem now gives $`d-2\le\sqrt{2Q+(6u+20)d}`$. Squaring and dividing by $`d`$ yields $`d\le 2Q/d+6u+24\le6u+38`$. But $`u^2-38u-228>0`$ for $`u\ge45`$, contradicting the lower bound on $`d`$.

## Four small dimensions

The following finite calculation finishes the strict inequality. The [standalone verifier](check.py) checks all table entries from the definitions using integer arithmetic. A field element is encoded by the binary coefficients of its polynomial, with the constant in the low bit. The modulus is given in hexadecimal in the same convention.

Scaling the two graph coordinates by $`c,c^{-1}`$ preserves the inverse graph. Every off-graph row with first input zero is equivalent to $`(0,1)`$. Every row with first input $`x\ne0`$ is equivalent to $`(1,xg)`$. In particular $`E(x,g)=xE(1,xg)`$ for such $`x`$.

Write $`m_0=|\mathcal T(0,1)|`$, $`m_1=\min_{h\ne1}|\mathcal T(1,h)|`$, and $`H=\{h\ne1:|\mathcal T(1,h)|=\ell\}`$.

| $`n`$ | Modulus | $`M`$ | $`\ell`$ | $`m_0`$ | $`m_1`$ | $`H`$ |
| ---: | --- | ---: | ---: | ---: | ---: | --- |
| 3 | `0xB` | 5 | 0 | 1 | 1 | empty |
| 5 | `0x25` | 11 | 3 | 5 | 3 | 3, 5, 12, 17, 26 |
| 7 | `0x83` | 21 | 17 | 21 | 18 | empty |
| 9 | `0x211` | 45 | 77 | 85 | 77 | 28, 332, 336 |

To reproduce the table, sum the nonzero-argument Kloosterman sums directly. Store the unique unordered pair for each pair sum $`(a+b,I(a)+I(b))`$ with $`a\ne b`$. For a row $`(x,g)`$ and each input $`z`$, look up $`(x+z,g+I(z))`$. Retain the triple if the pair exists and both its entries are larger than $`z`$ in the integer encoding. This counts each triple exactly once.

Under equality, zero cannot change and $`xG(x)\in H`$ at every changed input. This excludes dimensions three and seven. In each remaining dimension $`H`$ is one orbit under squaring, which preserves the inverse graph when applied to both coordinates. By scaling and squaring assume $`1\in D`$ with $`G(1)=g`$ as below.

| $`n`$ | $`g`$ | Triple $`A`$ | Forced $`(z,h)`$ | Triple $`B`$ |
| ---: | ---: | --- | --- | --- |
| 5 | 3 | 11, 18, 24 | 24, 17 | 3, 21, 23 |
| 9 | 28 | 98, 402, 497 | 98, 336 | 12, 194, 207 |

Both triples belong to $`\mathcal T(1,g)`$. One $`z\in A`$ must change. Put $`h=zG(z)\in H`$. Since input one changes too, we need $`1\in zE(1,h)`$. Testing the at most fifteen pairs in $`A\times H`$ leaves exactly the displayed pair. Yet $`B`$ is disjoint from $`\{z\}\cup zE(1,h)`$, a set that must contain all of $`D`$. This contradicts the required change in $`B`$ and finishes the proof.
