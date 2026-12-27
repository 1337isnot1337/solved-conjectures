# Appendix. A finite range for the convex polygon density

OpenAI Codex and Cinna Davis

26 December 2026

The main theorem uses a limit in the number of points at each fixed polygon size. Here we let both sizes grow. We use the chain estimates from §§4–13 of *The quadratic exponent of the minimum density of convex polygons*. The main theorem is independent of this appendix.

For planar point sets in general position let $`p_k(n)`$ be the minimum fraction of $`k`$-sets in convex position among $`n`$ points, and $`F(n)`$ the minimum total number of convex subsets, including the empty set. Write $`c=\lim_n\log F(n)/(\log n)^2`$ with binary logarithms.

**Finite range.** Fix a real $`D>1`$ with $`D\ge 1/(2c)`$. For every sequence $`\epsilon_k\ge0`$ tending to zero, uniformly over integers $`n\ge 2^{(D-\epsilon_k)k}`$,

```math
\log p_k(n)=-\frac{k^2}{4c}+o(k^2). \tag{A1}
```

The value $`1/(2c)`$ comes from the choice of the number of centers in §2. Necessity of this threshold for (A1) remains open.

## A.1. Allowing weights greater than one

The upper estimate follows from $`p_k(n)\le c_k`$ and §2. If the lower estimate fails, some $`b>1/(4c)`$ and a sequence of sets satisfy (1), now with

```math
N=2^{D_k k},\qquad D_k\to D .
```

Indeed reduce each size to the smaller of itself and $`\lceil2^{Dk}\rceil`$ by averaging. Take a constant $`L>D`$ so large that $`D(L-D)>L`$, possible since $`D>1`$. Choose $`0\lt\alpha,\delta\lt 1/4`$ small enough that

```math
D(L-D)>(1+\alpha)L,\qquad
2\alpha L+(2cD+1)\delta\lt b-\frac{1}{4c}.
```

Fix an integer $`H>\max(5,D+1)`$ with $`H\delta>2L+2`$.

Use §4 with the actual $`N`$ in the normalizing factor. Large subsets have size $`N2^{-o(k)}`$, and the threshold in the potential minimum can be taken to be $`N2^{-\epsilon k}`$. Define $`m_\sigma(x),m(x)`$ as in §5 on $`0\le x\le L`$, with $`w=2^{xk}/N`$. The bounds on $`W_{\sigma,j}`$ and the maximizing ratios use only (3), so still hold.

For $`D\le x\le L`$ we first show

```math
m(x)\ge D(x-D). \tag{A2}
```

Let $`a,d`$ be the maximum numbers of **edges** in a cap and a cup in $`X`$, respectively. The slope argument of Hu, Shao and Shen [4, §2, equation (2)] gives $`|X|\le\binom{a+d}{a}`$. To see it, sweep the negative slope $`t`$ at each point. Record the largest number of edges of a cap ending there with last negative slope at most $`t`$ and of a cup ending there with last negative slope at least $`t`$. Allow zero edges. The first coordinate increases weakly and the second decreases weakly. Complete the path in the rectangle from $`(0,d)`$ to $`(a,0)`$ with unit steps right and down, visiting the inclusive pair at each event by increasing first and decreasing second. At the time of an edge from $`p`$ to $`q`$ both coordinates at $`q`$ exceed those at $`p`$, since the edge can be appended in either test by general position. One monotone path cannot contain both pairs. All paths are therefore distinct, proving the bound.

In particular $`a+d\ge\log|X|`$. Truncating the corresponding vertex lengths at $`Hk`$ preserves a sum of at least $`\log|X|`$ for large $`k`$ since $`H>D`$. For $`x>D`$ take the weight of just one chain of each of these lengths. The log of their product is at least $`(x-D_k)k\log|X|`$ eventually. Divide by $`k^2`$ and use the uniform upper estimates on the two weights to obtain (A2). At $`x=D`$ use nonnegativity.

Minimize $`m(x)-(1+\alpha)x`$ on $`[0,L]`$. At $`L`$ the smallest maximizing ratios sum to more than $`1+\alpha`$, since otherwise $`m(L)\le (1+\alpha)L`$, contradicting (A2). Thus (5) again holds at the minimizing $`x`$, and $`m(x)\le (1+\alpha)x\le2L`$.

The arguments of §§6–13 now give (14) for this $`x`$. We detail the dependence on the weight.

* The number of recorded levels per coordinate is still $`O_{H,L}(1/\rho)`$ since $`\log N=O_L(k)`$. In (7) the factor $`N^e w^{e+1}=(Nw)^e w`$ is at most $`2^{O_L(k(e+1))}`$, with $`e=o(k)`$. A bounded number of duplicated points costs at most $`\max(w,1/w)^{O(1)}=2^{O_L(k)}`$, in either direction.
* The rank argument uses $`0\lt\gamma\lt\min(b,D)`$ and $`R=\lceil N2^{-\gamma k}\rceil`$. The bad pair count is at most $`N^2 2^{-\gamma k+o(k)}`$. The same slot restriction and both fixed-length comparisons (11)–(12) apply. All blocks have size $`N2^{-o(k)}`$, so the two probability estimates in §11 still tend to zero.
* The unweighted counts in (13) use the same $`L_i`$ with the new $`w`$. Converting them back to product weights cancels the factors $`w^{-l}`$ and $`w^{-d}`$ exactly. In §13 use $`w^{s+2}\le w^s 2^{O_L(k)}`$. The inequality $`\binom Ns w^s\le2^{xks}`$ still holds.

It remains to bound $`m(x)-x`$ from below at the minimizer.

## A.2. Sampling and substitution

For $`x\le D`$ the sampling argument of §5 gives $`m(x)\ge c(x-\delta)_+^2`$. In fact the retention probability $`2^{(x-D_k-\delta)k}`$ is eventually at most one even at $`x=D`$, and $`H\delta>2L+2`$ suffices. Thus $`m(x)-x\ge-1/(4c)-\delta`$. If $`D\lt x\lt D+\delta`$, apply the same estimate at $`D`$ since $`m(D)\le m(x)\le2L`$. We obtain

```math
m(x)-x\ge c(D-\delta)^2-D-\delta
\ge-\frac{1}{4c}-(2cD+1)\delta .
```

Suppose now $`h=x-D\ge\delta`$. For large $`k`$ no chain of length $`Hk`$ exists in $`X`$. Its weight alone would have normalized logarithm tending to $`hH>2L`$, contradicting the bound for its kind. Longer chains are excluded as well.

Set $`r=\lfloor w\rfloor`$, so $`\log r=hk+o(k)`$. Here we need the product comparison of OpenAI Codex and Cinna Davis, Theorem 1, <https://github.com/1337isnot1337/solved-conjectures/blob/addcbdd4017deebb156054e853da7d482a78dd1d/results/erdos-hammer-838/LOWER.md>, also proved by Howe, Huffman, Kohlmeyer and Kruer, Proposition 2, (2.2), <https://raw.githubusercontent.com/Ghuffy1/erdos-838/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.pdf#page=2>. With $`C_\sigma`$ the number of nonempty chains of each kind, including singletons and pairs, that comparison bounds the minimum log product on $`r`$ points above by

```math
\log(F(r)-1)+O\big((\log r)^{3/2}\sqrt{\log\log r}\big).
```

By the total-count limit there is an $`r`$-point set $`T`$ with distinct abscissas and

```math
\log(C_{\rm cap}(T)C_{\rm cup}(T))\le (c+o(1))(\log r)^2 .
```

Replace each point of $`X`$ by a small copy of $`T`$. First shear $`T`$ vertically, adding the same constant to all its slopes, so that every internal slope exceeds every slope between centers by at least one. Now shrink copies sufficiently about the centers to separate their horizontal intervals, preserve orientations among triples from distinct copies and keep every cross slope below all internal slopes. This is possible for each finite pair of configurations by continuity. Triples meeting exactly two copies are noncollinear by the slope separation. The shear and positive scaling preserve chain counts.

Write $`W`$ for the resulting set. We use the composition identities of [Nikol Savova, Lemma 3.2](https://github.com/NikolSavova/erdos-838-convex-subsets/blob/52159227983814f01cddb6478234eba2b8d3af15/paper/main.tex#L332-L355). In a cap, only the first occupied copy may contribute more than one point, since an internal edge after a crossing would increase the slope. In a cup only the last occupied copy may repeat. One representative from each occupied copy projects to a chain of centers of the same kind. Thus, including chains contained in one copy,

```math
C_\sigma(W)
\le C_\sigma(T)\sum_{j=1}^{Hk} C_{\sigma,j}(X)r^{j-1}
\le C_\sigma(T)\,2^{(m_\sigma(x)+o(1))k^2}.
```

The last step uses $`1\le r\le w`$. Since $`\log |W|=xk+o(k)`$ and $`F(|W|)-1\le C_{\rm cap}(W) C_{\rm cup}(W)`$, taking logs and dividing by $`k^2`$ gives

```math
m(x)\ge cx^2-ch^2=cD^2+2cDh .
```

The hypothesis $`2cD\ge1`$ now yields

```math
m(x)-x\ge cD^2-D+(2cD-1)h\ge-\frac{1}{4c}.
```

In every case (14) bounds the normalized log density below by $`-1/(4c)-(2cD+1)\delta-2\alpha L-o(1)`$. This contradicts the choice of $`b`$ and proves (A1).

## A.3. The minimum count on $`4^k`$ points

For $`D=2`$ the only numerical input needed is $`c\ge1/4`$. We recall the [double count recorded by Savova](https://github.com/NikolSavova/erdos-838-convex-subsets/blob/52159227983814f01cddb6478234eba2b8d3af15/paper/main.tex#L93-L107). Andrew Suk's Erdős–Szekeres bound, <https://arxiv.org/pdf/1604.08657#page=1>, gives a size $`t=2^{a+o(a)}`$ at which every set contains a convex $`a`$-set. Take $`a=\lfloor(\log n)/2\rfloor`$. Double counting incidences with $`t`$-subsets gives

```math
F(n)\ge\binom na\big/\binom ta\ge(n/t)^a,
```

which proves the needed bound. Since $`\log\binom{4^k}{k}=2k^2+o(k^2)`$, (A1) gives

```math
\boxed{\displaystyle
\log\min_{|P|=4^k}N_k(P)
=\left(2-\frac{1}{4c}+o(1)\right)k^2.}
```

Nikol Savova's Proposition 1.3 gives the upper coefficient $`3/2`$ for infinitely many $`k`$ and discusses the lower coefficient $`1`$. See <https://github.com/NikolSavova/erdos-838-convex-subsets/blob/52159227983814f01cddb6478234eba2b8d3af15/paper/main.tex#L141-L153> and <https://github.com/NikolSavova/erdos-838-convex-subsets/blob/52159227983814f01cddb6478234eba2b8d3af15/paper/main.tex#L749-L759>. The displayed asymptotic holds along the full sequence of integers $`k`$.
