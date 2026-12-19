# Growth between consecutive layers of prime-cycle subset sums

For a list of $`n`$ elements in an abelian group, let $`L_h`$ be the set of sums of exactly $`h`$ distinct **positions**, let $`L_0=\{0\}`$, and put $`R_h=|L_h|/|L_{h-1}|`$. If the list contains at least $`\kappa n`$ dissociated positions, then

```math
 R_h\ge\frac{\kappa n}{96h}
 \qquad\left(1\le h\le \frac{\kappa^2 n}{10000}\right).                \tag{1}
```

Dissociated positions have distinct binary subset sums. For a wholly dissociated list the exact ratio is $`(n-h+1)/h`$, so the dependence on $`n/h`$ in (1) is sharp. The result bounds each step in the product $`|L_t|=\prod_{h=1}^tR_h`$.

For the powers $`1,x,\ldots,x^{n-1}`$ in $`\mathbb F_p`$, with $`n\le C\log p`$ and $`\mathop{\mathrm{ord}}_p(x)\ge n`$, there is an unconditional range of doubling at **every** step. For large $`n`$,

```math
 R_h\ge2\qquad
 \left(1\le h\le c_C n\frac{(\log\log n)^2}{(\log n)^3}\right).       \tag{2}
```

A proof extending (2) through $`\eta n`$ steps for some fixed $`\eta>0`$ would prove a uniform positive exponential growth rate for the full binary support at these marks. Conversely, that positive rate itself gives (1) with a fixed $`\kappa>0`$.

## Counting paths with distinct labels

Shkredov and Yekhanin used the bipartite graph of differences with dissociated labels to bound the dimension of sets of popular differences. Here the path count keeps the two side sizes separate. [Shkredov and Yekhanin, proof of Theorem 3.1](https://arxiv.org/pdf/1004.2294#page=4)

Fix a dissociated set of group elements $`D`$ and two finite nonempty sets $`U,V`$, regarded as the two sides of a bipartite graph even if they overlap. Join $`u\in U`$ to $`v\in V`$ with label $`d\in D`$ when $`v=u+d`$. Each label is a matching. Write $`u_0=|U|`$, $`v_0=|V|`$, $`M=\max(u_0,v_0)`$, $`w=\min(u_0,v_0)`$, and $`z=M/w`$. If the number of edges is $`E`$, then

```math
 E\ge48M\quad\Longrightarrow\quad
             \log w\ge\frac{E}{48M}\log(4z).                           \tag{3}
```

Prune vertices whose current degree is below $`d_U=E/(3u_0)`$ or $`d_V=E/(3v_0)`$ on their respective sides. The deleted edges total at most $`u_0d_U+v_0d_V=2E/3`$. The remaining graph has both minimum degrees as prescribed. From a fixed remaining vertex on either side take walks of length $`2k`$ with all labels distinct, where $`1\le k\le\min(d_U,d_V)/4`$. At any step the previous labels rule out fewer than $`2k`$ incident edges. There are therefore at least $`(d_Ud_V/4)^k`$ such walks.

Independently give each label a fair sign. Each counted walk has probability $`4^{-k}`$ of having a positive label whenever it goes from $`U`$ to $`V`$, and a negative label whenever it goes from $`V`$ to $`U`$. Fix a signing retaining at least this fraction. In each retained walk the displacement from its start to its end is the sum of its used labels with their prescribed signs. Two different label sets cannot have the same displacement: subtracting their expressions gives a nonzero signed relation in $`D`$. Each endpoint thus allows at most $`(k!)^2`$ walks, by ordering the $`k`$ labels of each sign. There is at most one walk with each resulting order from the fixed start.

Starting on the smaller side gives the following estimate; starting on the larger side also gives it with that side's size in place of $`w`$:

```math
 w\ge\frac{(d_Ud_V/16)^k}{(k!)^2}
       \ge \left(\frac{E^2}{144u_0v_0 k^2}\right)^k.                   \tag{4}
```

If $`E\ge48M`$, take $`k=\lfloor E/(24M)\rfloor\ge E/(48M)`$. The base of the last power is at least $`4M^2/(u_0v_0)=4z`$, proving (3).

## Applying the path bound at each layer

Let $`b`$ be the maximum number of dissociated positions. Take $`D`$ of size $`b`$, $`U=L_{h-1}`$ and $`V=L_h`$. Choose one representing subset for each $`u\in U`$. Each unused site of $`D`$ gives an edge, so $`E\ge B u_0`$ with $`B=b-h+1`$. First suppose $`b\ge\kappa n`$ and $`h`$ is in the range of (1), with $`0<\kappa\le1`$. Then $`B\ge\kappa n/2`$. If $`R_h<B/(48h)`$, we have $`d_V\ge B/(3R_h)>16h`$ and $`d_U\ge B/3\ge8h`$. Use (4) at $`k=2h`$ and bound $`w\le u_0\le\binom{n}{h-1}\le(en/h)^h`$. It follows that

```math
        (en/h)^h\ge
        \left(\frac{B^2}{576R_h h^2}\right)^{2h}
        >\left(\frac{B}{12h}\right)^{2h}.
```

This would give $`B^2<144e\,nh`$, whereas $`B^2\ge\kappa^2 n^2/4>144e\,nh`$ in the stated range. This proves (1). Its use of (4) only compares two walks of length $`4h`$. It is enough for the $`\kappa n`$ selected positions to have no signed relation on at most $`8h`$ distinct sites.

For (2), the logarithmic-width rank bound gives $`b\ge c'_C n(\log\log n/\log n)^3`$ for every eligible prime-cycle list. If $`R_h<2`$ and $`h\le b/2`$, then $`M\le2u_0`$ and $`E/M\ge b/4`$. For $`b\ge192`$, (3) implies $`\log u_0\ge b\log4/192`$. On the other hand, $`\log u_0\le h\log(en/h)`$. The function $`h\log(en/h)`$ increases up to $`n`$, and at $`h=c_C n(\log\log n)^2/(\log n)^3`$ the logarithmic factor is $`(3+o(1))\log\log n`$. Taking $`c_C`$ sufficiently small in terms of $`c'_C`$ gives a contradiction simultaneously at all the indicated layers. [Rank of the powers at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## A finite criterion for a positive rate

Put $`Y=|\bigcup_{h=0}^n L_h|`$. Across any family of lists with growing $`n`$, the following properties are equivalent, with constants independent of the list.

- There is $`c>0`$ such that $`Y\ge e^{cn}`$ on all sufficiently large lists.
- There is $`\eta>0`$ such that $`R_h\ge2`$ for every $`1\le h\le\eta n`$ on all sufficiently large lists.

To see that the first property gives $`b\ge\kappa(c)n`$, choose the lexicographically least bit string representing each sum, for one fixed order of the sites. If two subsets of a shattered set have the same sum, first remove their common positions. In a chosen representative realizing the lexicographically larger of the resulting two patterns on those sites, replace it by the smaller one. The outside bits are untouched and the value is the same, contradicting the choice. Thus each shattered set is dissociated. The Sauer–Shelah bound gives $`Y\le\sum_{i\le b}\binom ni`$: deleting one coordinate gives the union of the two slices, of shattering dimension at most $`b`$, and their intersection, of dimension at most $`b-1`$, yielding the binomial bound by induction. For $`b=o(n)`$ this upper bound is $`e^{o(n)}`$, proving the claimed uniform positive fraction by contradiction. Now (1) gives the second property. In the opposite direction $`Y\ge|L_{\lfloor\eta n\rfloor}|\ge2^{\lfloor\eta n\rfloor}`$.

There is also a description of a sequence on which $`\log Y=o(n)`$. Set $`H=\lceil\sqrt{n(1+\log Y)}\rceil=o(n)`$. Telescoping up to $`H`$ gives an $`h\le H`$ with $`R_h\le\exp(\log Y/H)=1+o(1)`$. The complementary lower bound follows by counting **all** $`n`$ labeled directions: each element of $`L_{h-1}`$ has at least $`n-h+1`$ incident labeled edges to $`L_h`$, and each element of $`L_h`$ has at most $`n`$ incoming edges. This holds even when different labels carry the same group element. Hence $`R_h\ge1-(h-1)/n`$ and the selected ratios actually tend to one. For the eligible prime-cycle lists in (2), these $`h`$ tend to infinity by that unconditional bound. Conversely, even one bounded ratio at a sublinear layer forces subexponential full support along that sequence. Quantitatively, if $`R_h\le K`$ for fixed $`K`$ and $`h=o(n)`$, (3) and $`E\ge(b-h+1)u_0`$ give $`b\ll_K h\log(en/h)`$: use $`M\le\max(1,K)u_0`$ and either $`E<48M`$ or $`E/M\le48\log w/\log4`$. The binomial bound then yields $`\log Y\ll_K h\log^2(en/h)=o(n)`$. An eligible sequence with such ratios disproves a positive lower rate uniform over all lists.

The same pointwise implications preserve the count of exceptional primes. Fix the same eligibility condition and a logarithmic width $`n=\lceil C_0\log p\rceil`$ on both sides. For each $`\varepsilon>0`$, the following statements are equivalent:

- For some $`\delta>0`$, at most $`O_\varepsilon(X^\varepsilon)`$ primes $`p\le X`$ admit an eligible mark with $`Y\le p^\delta`$.
- For some $`\eta>0`$, at most $`O_\varepsilon(X^\varepsilon)`$ primes $`p\le X`$ admit an eligible mark and an integer $`1\le h\le\eta n`$ with $`R_h<2`$.

Indeed a lower bound $`Y>p^\delta`$ gives a fixed positive rank fraction, hence simultaneous doubling through $`\eta n`$ for sufficiently small $`\eta`$ by (1). Conversely simultaneous doubling gives $`Y\ge2^{\lfloor\eta n\rfloor}>p^{\delta'}`$ for any $`0<\delta'<C_0\eta\log2`$ at large primes. Thus after shrinking constants, each bad-prime set is contained in the corresponding bad-prime set of the other test. A single sequence can lie inside the allowed exceptions; the counting formulation requires a bound on how many primes carry any such mark.
