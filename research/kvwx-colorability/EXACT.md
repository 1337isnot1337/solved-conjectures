# Exact independence of edge sets in colorable graphs

OpenAI Codex and Cinna Davis, 26 December 2026.

**Theorem.** For every fixed $`\varepsilon>0`$ there is a constant $`\kappa>0`$ such that for every sufficiently large integer $`n`$ and every integer $`q\ge n^{1/2+\varepsilon}`$ there is a distribution on simple $`q`$-colorable graphs on $`[n]`$ whose edge indicators are unbiased and independent in every set of size at most $`\lfloor\kappa\log^2 n\rfloor`$.

Indeed, a change of density uniformly within $`o(1)`$ of one in the [approximate coloring construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kvwx-colorability/ROOTED.md) gives this conclusion. Exact independence implies equality of the means of every polynomial up to that degree with its mean under $`G(n,1/2)`$. This rules out the weak separation in Conjecture 2.19 of Kothari, Vempala, Wein and Xu, <https://arxiv.org/pdf/2303.00252#page=9>. It gives no deterministic construction for <https://www.erdosproblems.com/78>.

## A general correction argument

Let $`L=\log n`$. Write $`Q`$ for uniform independent signs on the unordered pairs in $`[n]`$. A set of pairs $`A`$ indexes the sign product $`\chi_A`$. Write $`v(A)`$ for the number of distinct endpoints, including $`v(\varnothing)=0`$. Suppose a probability law $`P`$ on these signs satisfies, for constants $`K\ge1`$ and $`b>1/2`$,

```math
|\mu_A|:=|\mathbb E_P\chi_A|
 \le n^{-b v(A)}
 \exp\left(K\big(v(A)\log(2+v(A))+|A|\big)\right)
 \qquad (|A|\le L^6).
\tag{1}
```

Then for some $`\kappa=\kappa(K,b)>0`$ a probability law of density $`1+o(1)`$ uniformly with respect to $`P`$ matches all $`Q`$ moments on at most $`d=\lfloor\kappa L^2\rfloor`$ pairs.

We will choose $`\kappa\le1`$ small, maintaining it fixed as $`n`$ grows. The following elementary count will be used twice. On $`u`$ fixed labels there are at most $`\exp(Cu\sqrt m)`$ graphs with at most $`m\ge1`$ edges for an absolute constant $`C`$. Indeed, if $`m\ge N=\binom u2`$, count all $`2^N`$ graphs. Otherwise use $`\sum_{j\le m}\binom Nj\le(eN/m)^m`$ by weighting the sum with powers of $`m/N`$. Its logarithm is $`O(u\sqrt m)`$ since $`\log(ez^2)=O(z)`$ for $`z\ge1`$. Also $`|A|\le v(A)\sqrt m`$ whenever $`|A|\le m`$.

### Inverting the moment matrix

Use the index set $`\mathcal I=\{A:|A|\le d\}`$, including the empty set. Its Gram matrix under $`P`$ is $`G_{AB}=\mu_{A\triangle B}`$. Set $`a=(b+1/2)/2`$ and $`\gamma=a-1/2=b-a>0`$. Give coefficient vectors the norm
```math
\|z\|_*=\max_{A\in\mathcal I} n^{a v(A)} |z_A|.
```

We claim the induced norm of $`G-I`$ is at most $`n^{-\gamma/2}`$. Fix a row $`A`$, let $`H=A\triangle B\ne\varnothing`$, $`u=v(H)`$ and let $`s`$ be the number of endpoints of $`H`$ outside the endpoints of $`A`$. Those $`s`$ vertices are new endpoints of $`B`$, while at most $`u-s`$ old endpoints are lost. Thus
```math
v(B)-v(A)\ge 2s-u .
```
For fixed $`u,s`$ the number of choices for $`H`$ is at most $`n^s (2d+1)^u\exp(Cu\sqrt{2d})`$. By (1) their total contribution to the weighted absolute row sum is at most
```math
 n^{s-a(2s-u)-bu}
 \exp\big(O_K(u\log(2d+2)+u\sqrt d)\big)
 =
 n^{-2\gamma s-\gamma u}
 \exp\big(O_K(u\log(2d+2)+u\sqrt d)\big).
```
Here $`u\le4d`$ and $`|H|\le2d`$. Take $`\kappa`$ small enough that for all sufficiently large $`n`$ the exponential factor is at most $`n^{\gamma u/4}`$. Summing over $`0\le s\le u`$ and $`u\ge2`$ proves the claim. Symmetry of $`G`$ then puts all its eigenvalues in $`[1-n^{-\gamma/2},1+n^{-\gamma/2}]`$.

Write $`e`$ for the empty-set unit vector and set $`c=G^{-1}(G-I)e`$. Thus $`\|c\|_*\le 2n^{-\gamma/2}`$. Write $`g=\sum_{A\in\mathcal I}c_A\chi_A`$. For every linear combination $`f`$ of these sign products, we have

```math
\mathbb E_P f-\mathbb E_Q f=\mathbb E_P(fg).
\tag{2}
```

### Large values of the correction

Put $`p=\lceil L^3\rceil`$ and $`g_0=g-c_\varnothing`$. We claim that, decreasing $`\kappa`$ if necessary,

```math
\mathbb E_P |g_0|^{2p}\le n^{-\gamma p}.
\tag{3}
```

Expand and take absolute values. An ordered list of nonempty sets $`A_1,\dots,A_{2p}\in\mathcal I`$ contributes at most $`n^{-aT}|\mu_H|`$, where $`t_i=v(A_i)`$, $`T=\sum_i t_i`$, $`H=A_1\triangle\cdots\triangle A_{2p}`$ and $`h=v(H)`$. We have $`4p\le T\le4dp`$, $`|H|\le 2pd\le L^6`$ for large $`n`$, and the more useful estimate
```math
 |H|\le\sum_i |A_i|\le T\sqrt d .
```
Every vertex appearing in only one of the endpoint sets must be an endpoint of $`H`$, since any edge there incident to it survives. Hence the union of the endpoint sets has at most $`(T+h)/2`$ vertices.

For fixed $`T,h`$ there are at most $`(2d)^{2p}`$ choices for the list of sizes. We can label the $`T`$ endpoint slots first by formal symbols in $`[T]`$, at cost $`T^T`$, and then assign the distinct symbols to actual vertices at cost at most $`n^{(T+h)/2}`$ for the permitted patterns. The elementary graph count on each list of endpoints costs at most $`\exp(CT\sqrt d)`$ in total. With (1), the full bound for these $`T,h`$ is

```math
 n^{(T+h)/2-aT-bh}
 \exp\big(O_K(T\log(2+dp)+T\sqrt d)\big)
 \le n^{-\gamma T/2}.
```

The last inequality follows by making $`\kappa`$ small enough independently of $`n`$. The bound includes $`H=\varnothing`$. There are at most $`(4dp+1)^2`$ choices of $`T,h`$. Since $`T\ge4p`$, this proves (3).

### A positive law with the prescribed moments

Set $`\delta=n^{-\gamma/8}`$. By (3),
```math
\mathbb E_P |g_0|\,\mathbf 1_{\{|g_0|>\delta\}}
 \le\delta^{1-2p}n^{-\gamma p}\le n^{-3\gamma p/4}.
```
Write $`N=|\mathcal I|\le n^{2d+2}`$. By Cauchy–Schwarz on the coefficients and the eigenvalue bound for $`G`$,
```math
 \|f\|_\infty^2
 \le N\mathbb E_Q f^2\le2N\mathbb E_P f^2
 \le2N\|f\|_\infty\mathbb E_P|f|.
```
Use (2), splitting at $`|g_0|=\delta`$. This gives
```math
 |\mathbb E_P f-\mathbb E_Q f|
 \le \left(2n^{-\gamma/2}+\delta+2Nn^{-3\gamma p/4}\right)\mathbb E_P|f|
 \le3\delta\,\mathbb E_P|f|
```
for all sufficiently large $`n`$, since $`p/d\to\infty`$.

By finite-dimensional Hahn–Banach the difference functional on this subspace of $`L^1(P)`$ extends to all functions on the support with norm at most $`3\delta`$. It is therefore $`f\mapsto\mathbb E_P(fr)`$ for a real function $`r`$ with $`|r|\le3\delta`$ on the support. Taking $`f=1`$ shows $`\mathbb E_P r=0`$. Hence $`(1-r)P`$ is a probability law supported on the same outcomes, matching $`Q`$ on all of $`\mathcal I`$. Each sign pattern on at most $`d`$ coordinates has an indicator in the span, so exact uniformity follows.

## Application to coloring

If $`q\ge n`$ we use $`Q`$ itself. It suffices to consider $`0<\varepsilon<1/2`$ and $`q\le n`$. Use the positive law obtained from [the companion rooted-block construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kvwx-colorability/ROOTED.md). Lemma 1, equation (2), of that construction gives the individual estimate with maximum test size $`\lceil L^6\rceil`$. All steps through the first bound in the final counting argument hold unchanged. In particular, with the block-size cutoff fixed in terms of $`\varepsilon`$, cyclic incidence components and small trees on $`u`$ visible vertices have coefficient at most $`O_\varepsilon(1)^u q^{-u}`$ after grouping, before counting the remaining labels and tag choices. For a large tree the weight $`q^{-(u-1)}`$ is at most $`n^{-(1/2+\varepsilon/2)u}`$. The hidden labels cost at most the inverse of their suppression factor. Counting the remaining patterns gives for each set $`A`$ with $`h=v(A)`$ a signed moment at most
```math
 n^{-(1/2+\varepsilon/2)h}
 \exp\big(O_\varepsilon(h\log(2+h)+|A|)\big)
```
in absolute value. We do not sum these bounds over all sets of size $`L^6`$. The positive-row replacement changes each moment by at most $`n^{O_\varepsilon(L^6)}\exp(-n^{c_\varepsilon})`$, which is negligible even relative to $`n^{-2L^6}`$. Thus (1) holds with $`b=1/2+\varepsilon/2`$ and a suitable $`K`$. The correction just proved preserves the colorability of every graph in the support.
