# The crossing number of polynomial curve systems: the exact constant

Claude and Cinna Davis

All logarithms are natural. $`S_g`$ is the closed connected orientable surface of genus $`g\ge2`$ and $`i(\cdot,\cdot)`$ is geometric intersection number. For a finite family $`\Gamma`$ of pairwise non-isotopic essential simple closed curves on $`S_g`$ let $`\mathrm{cr}(\Gamma)`$ be the sum of $`i(x,y)`$ over the unordered pairs of different curves of $`\Gamma`$, and let $`\mathrm{Cr}(g,m)`$ be the minimum of $`\mathrm{cr}(\Gamma)`$ over all such families with $`m`$ curves. If the contractible curve is admitted, then $`\mathrm{Cr}(g,m)`$ is replaced by $`\mathrm{Cr}(g,m-1)`$, which does not change the results below.

**Theorem 1.** Let $`m=m(g)`$ and $`x=\log(m/g)`$. If $`x/\log\log g\to\infty`$ and $`x/g\to0`$ as $`g\to\infty`$, then

```math
\mathrm{Cr}(g,m)=\Bigl(\frac1{4\pi^2}+o(1)\Bigr)\frac{m^2}{g}\Bigl(\log\frac mg\Bigr)^2 .
```

**Corollary 2.** For every fixed $`\alpha\ge0`$ the limit in Question 1 of [Baader, Jörg and Parlier](https://arxiv.org/pdf/2601.20588v1#page=8) exists, and

```math
\lim_{g\to\infty}\frac{\mathrm{Cr}(g,\lfloor g^{1+\alpha}\rfloor)}{g^{1+2\alpha}(\log g)^2}=\frac{\alpha^2}{4\pi^2}.
```

*Proof.* For $`\alpha\gt0`$ and $`m=\lfloor g^{1+\alpha}\rfloor`$ we have $`x=\alpha\log g+o(1)`$ and $`m^2\sim g^{2+2\alpha}`$, so Theorem 1 applies. For $`\alpha=0`$ we have $`m=g\le3g-3`$. There are $`g`$ pairwise disjoint non-isotopic curves, so $`\mathrm{Cr}(g,g)=0`$. $`\square`$

The proof uses two facts from our [determination of the growth constant for sparse curve systems](https://github.com/1337isnot1337/solved-conjectures/tree/e3eea1e4bdf6d29b87052c8ffac4c980cdf5446a/results/sparse-curve-systems). We state them in full and say where they are proved.

## 1. The lower bound

**Proposition 1.1** ([UPPER.md](https://github.com/1337isnot1337/solved-conjectures/blob/e3eea1e4bdf6d29b87052c8ffac4c980cdf5446a/results/sparse-curve-systems/UPPER.md)). There is an absolute constant $`C_0`$ with the following property. Let $`\Gamma`$ be a family of $`N\ge2`$ pairwise non-isotopic essential simple closed curves on $`S_g`$ with $`\mathrm{cr}(\Gamma)\le F\binom N2`$, where $`0\lt F\le g`$. Put $`q=2g-1`$. Then for every integer $`1\le n\le N`$ and every $`0\lt\eta\le1`$

```math
\frac{\eta}{1+\eta}\binom Nn\le(1+nP)^{12q}\exp\bigl(2\pi\sqrt{qK}\bigr),\qquad K=\frac{(1+\eta)Fn^2}4,\quad \log P\le C_0\log(gN).\tag{1.1}
```

*Where this is proved.* The whole family is written on one trivalent graph with $`3q`$ edges as cyclically reduced words of length at most $`P`$. An $`n`$-element subfamily with chosen orientations is recovered from $`6q`$ binary words, one for each directed edge. A binary word is given by its two letter counts, which are at most $`nP`$, and by a partition whose size is the number of inversions. With independent fair orientations the expected total number $`I`$ of inversions of a random $`n`$-element subfamily is at most half its expected crossing number, hence at most $`Fn(n-1)/4`$. By Markov's inequality at least the proportion $`\eta/(1+\eta)`$ of the $`n`$-element subfamilies has an orientation with $`I\le K`$. The number of $`6q`$-tuples of partitions of total size at most $`K`$ is at most $`\exp(2\pi\sqrt{qK})`$. In UPPER.md the inequality is displayed for $`n=g^3`$ and $`\eta=1/g`$. Its proof uses nothing about $`n`$ and $`\eta`$ except $`1\le n\le N`$ and $`\eta\gt0`$. $`\square`$

The choice $`n=g^3`$ costs $`3\log g`$ in the logarithm of $`N`$. That is harmless for $`\log N\gg\log g`$ but not for polynomial families. The point is that $`n`$ may be taken only slightly larger than $`g`$.

**Proposition 1.2.** There are absolute constants $`C`$ and $`g_0`$ such that for $`g\ge g_0`$, $`0\lt F\le g`$ and every family as in Proposition 1.1 with $`N\ge g(\log g)^3+1`$

```math
\Bigl(1-\frac C{(\log g)^3}\Bigr)\log N\le\log g+3\log\log g+C+\Bigl(1+\frac1g\Bigr)\pi\sqrt{2gF}.
```

*Proof.* Take $`n=\lceil g(\log g)^3\rceil`$ and $`\eta=1/g`$ in (1.1). Use $`\binom Nn\ge(N/n)^n`$, take logarithms and divide by $`n`$. This gives

```math
\log N\le\log n+\frac{12q}n\log(1+nP)+\frac{\log(1+g)}n+\frac{2\pi\sqrt{qK}}n .
```

Here $`\log n\le\log g+3\log\log g+1`$. Since $`n\le N`$, the second term is at most $`C(\log g)^{-3}\log(gN)\le 2C(\log g)^{-3}\log N`$. The third term is at most $`1`$. The last term equals $`\pi\sqrt{(1+\eta)qF}`$, and $`(1+1/g)(2g-1)\le2g+1\le2g(1+1/g)`$. $`\square`$

**Lower bound in Theorem 1.** Let $`\Gamma`$ have $`m`$ curves and $`\mathrm{cr}(\Gamma)=\mathrm{Cr}(g,m)`$. Write $`\mathrm{Cr}(g,m)=F\binom m2`$. For large $`g`$ we have $`x\ge4\log\log g`$, so $`m\ge g(\log g)^4`$. In particular $`m\gt3g-3`$ and $`F\gt0`$. If $`F\gt g`$, then $`F\gt x^2/(2\pi^2g)`$ for large $`g`$, because $`x/g\to0`$. If $`F\le g`$, Proposition 1.2 with $`\log N=\log g+x`$ gives

```math
\Bigl(1-\frac C{(\log g)^3}\Bigr)x\le3\log\log g+C+\frac C{(\log g)^2}+\Bigl(1+\frac1g\Bigr)\pi\sqrt{2gF}.
```

As $`x/\log\log g\to\infty`$, this says $`\pi\sqrt{2gF}\ge(1-o(1))x`$, that is $`F\ge(1-o(1))x^2/(2\pi^2g)`$. In both cases

```math
\mathrm{Cr}(g,m)=F\,\frac{m(m-1)}2\ge\Bigl(\frac1{4\pi^2}-o(1)\Bigr)\frac{m^2x^2}g .
```

## 2. The upper bound

**Proposition 2.1** ([LOWER.md, Sections 1 to 4](https://github.com/1337isnot1337/solved-conjectures/blob/e3eea1e4bdf6d29b87052c8ffac4c980cdf5446a/results/sparse-curve-systems/LOWER.md)). For every $`\delta\gt0`$ there are an integer $`h\ge1`$ and real numbers $`D,\nu\gt0`$ with

```math
hD\le\Bigl(\frac1{2\pi^2}+\delta\Bigr)\nu^2 ,
```

such that for every even $`k\ge2`$ the closed surface of genus $`kh+1`$ carries a family of $`M_k\ge e^{k\nu}`$ pairwise non-isotopic essential simple closed curves with the following property. If $`y,y'`$ are chosen independently and uniformly from the family, with repetition allowed, then $`\mathbb E\,i(y,y')\le kD+1`$.

*Where this is proved.* In the notation of LOWER.md, $`M_k=n(n/b)^{k-1}`$ and $`\nu=\log(n/b)`$. The curves run once around a ring of $`k`$ blocks. Each block is a surface of genus $`h`$ with two boundary circles that covers, up to capping, a fixed surface $`X`$ of genus $`G`$ with two holes. In a block a curve follows a simple lift of a closed geodesic of $`X`$ of length at most $`T`$ that has been opened to an arc. Section 5 there shows $`\nu=T+o(T)`$ and $`hD\le(G+1)\bigl(\frac1{2\pi^2(G-1)}+o(1)\bigr)T^2`$ as $`T\to\infty`$ with $`G`$ fixed. Choose first $`G`$ and then $`T`$ large. $`\square`$

**Upper bound in Theorem 1.** Fix $`\delta\gt0`$ and $`h,D,\nu`$ as in the proposition. All limits are for $`g\to\infty`$. Let $`k`$ be the least even integer with $`k\nu\ge x+2\log x`$. Since $`x\to\infty`$ and $`x=o(g)`$, we have $`k\sim x/\nu`$, $`k\to\infty`$ and $`k=o(g)`$. Put

```math
a=\Bigl\lfloor\frac g{kh+1}\Bigr\rfloor\sim\frac g{kh}.
```

Take the connected sum of $`a`$ copies of the surface of genus $`kh+1`$, and of one more closed surface if $`a(kh+1)\lt g`$, so that the genus is $`g`$. Make the connected sums in discs that miss the finite families. The curves of all copies together form a family $`\Gamma_0`$ of $`aM_k`$ simple closed curves on $`S_g`$. They are essential and pairwise non-isotopic. To see this for two curves in the same copy, collapse the other summands to a disc. A curve that is essential in its own summand is not isotopic to a curve in another summand, because collapsing the other summand to a disc makes the latter contractible. Curves in different copies are disjoint.

The number of curves is large enough. For large $`g`$ we have $`a\ge g/(2kh)`$ and $`\log(2kh)\le\log x+C_{h,\nu}\le2\log x`$, hence

```math
\log(aM_k)\ge\log g-\log(2kh)+k\nu\ge\log g+x=\log m .
```

By Proposition 2.1, $`\mathrm{cr}(\Gamma_0)\le\frac12aM_k^2(kD+1)`$. Choose $`m`$ of the $`aM_k`$ curves uniformly at random. The expected crossing number of the chosen family is

```math
\frac{m(m-1)}{aM_k(aM_k-1)}\,\mathrm{cr}(\Gamma_0)\le\frac{m(m-1)}{aM_k(aM_k-1)}\cdot\frac{aM_k^2(kD+1)}2\le\frac{m^2(kD+1)}{2a},
```

because $`1-1/m\le1-1/(aM_k)`$. So $`\mathrm{Cr}(g,m)`$ is at most the right-hand side, and

```math
\frac{m^2(kD+1)}{2a}\sim\frac{m^2k^2hD}{2g}\sim\frac{m^2x^2}{2g}\cdot\frac{hD}{\nu^2}\le\Bigl(\frac1{4\pi^2}+\frac\delta2\Bigr)\frac{m^2x^2}g .
```

Let $`\delta\to0`$. This proves Theorem 1. $`\square`$

## 3. Remarks

**Two sources of choice.** A curve of the extremal family is given by one of about $`g/\log g`$ places and by a route of logarithmic length at that place. The places are free of charge. This is why $`\log(m/g)`$ and not $`\log m`$ enters, and why the sample in Section 1 must not be much larger than $`g`$.

**Earlier constants.** For $`m=\lfloor g^{1+\alpha}\rfloor`$ [Baader, Jörg and Parlier](https://arxiv.org/abs/2601.20588v1) proved that $`\mathrm{Cr}(g,m)/(g^{1+2\alpha}(\log g)^2)`$ lies between $`\alpha^2/257`$ and $`9\alpha^2/4`$ for large $`g`$, and [Baik](https://arxiv.org/abs/2602.02144v1) lowered the upper constant to about $`1.5805`$. The value is $`1/(4\pi^2)=0.02533\dots`$

**Larger families.** Theorem 1 covers all sizes up to $`\log m=o(g)`$. For $`\log m\gg\log g`$ it restates the theorem on sparse curve systems. The new range is $`\log m=O(\log g)`$. The case where $`m/g`$ grows more slowly than every power of $`\log g`$ is not treated here.
