# A double-logarithmic estimate for the bounded-gap threshold

Let $`hA`$ be the sums of exactly $`h`$ elements of $`A\subseteq\mathbb Z_{>0}`$, allowing repetition. Write $`k\times A`$ for sums of exactly $`k`$ **distinct** elements, and $`R_k(A)`$ for sums of at most $`k`$ distinct elements, including the empty sum. A set has bounded gaps if every sufficiently late interval of some fixed length meets it.

Hegyvári, Hennecart and Plagne ask for the asymptotic behavior of the following quantity just after [Conjecture 2](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf#page=2).

```math
k(h)=\max_{hA\ \mathrm{cofinite}}
\min\{k\ge1:k\times A\ \text{has bounded gaps}\}.
```

**Theorem.** For $`h\ge5`$ and an absolute constant $`C`$,

```math
2^{2^{h-5}+h-5}+1\ \le\ k(h)\,
\le\ \exp(C\,2^h h\log(2h)).
```

Thus $`\log\log k(h)=h\log 2+O(\log(2h))`$, with natural logarithms. The lower bound holds even if one requires the least ordinary order to be exactly $`h`$.

## From a progression to a fixed number of terms

Suppose $`hA`$ is cofinite. The [density theorem of Hegyvári, Hennecart and Plagne](https://real-d.mtak.hu/1038/7/dc_1260_16_doktori_mu.pdf#page=64) gives

```math
\underline d(R_h(A))\ \ge\ \underline d(h\times A)\,
\ge\ h^{-h}\exp(-\pi\sqrt{2h/3})=:c_h .
```

Apply [Gao’s robust progression theorem](https://github.com/Leo66Gao/solved-conjectures/blob/359bf5bf4e310a2fd4de54850ec3e604e6974ee0/erdos-338/sharp-boundedness.tex#L33-L40) with $`\delta=c_h/2`$ and no deletions. It gives positive integers $`K,g`$ with $`\log(K+g)\ll 2^h h\log(2h)`$ such that $`R_K(A)`$ contains every sufficiently large integer in some residue class modulo $`g`$.

Fix $`2K`$ members of $`A`$, of total sum $`B`$. For every sufficiently large $`x`$, some $`n\in[x,x+g-1]`$ belongs to that progression. Choose a representation of $`n`$ by at most $`K`$ distinct elements. At least $`K`$ members of the fixed set are unused. Pad to exactly $`K`$ terms using any of them. The resulting sum is in $`[x,x+g-1+B]`$. The gap bound may depend on the basis, but the bound on $`K`$ depends only on $`h`$. This also ensures the maximum in the definition exists.

For finiteness alone one can instead apply [Chen, Yang and Zhao, Lemma 4](https://arxiv.org/pdf/2611.33191#page=6) with $`b=0`$ and initial density parameter $`c_h/2`$. Their recursion already makes $`K`$ uniform in the basis.

## A finite set of denominations

Fix $`h\ge5`$ and set $`d=h-4`$. Use [Gao’s denominations](https://github.com/Leo66Gao/solved-conjectures/blob/359bf5bf4e310a2fd4de54850ec3e604e6974ee0/erdos-338/sharp-boundedness.tex#L135-L152). Define

```math
P_0=1,\qquad P_i=2^{2^{i-1}+i}\ (1\le i\le d),\qquad
P=P_d,\quad u_i=P_i/P_{i-1},\quad w_i=P/P_i .
```

With $`w_0=P`$ we have $`u_iw_i=w_{i-1}`$ and $`w_d=1`$. Take

```math
D=\{P\}\ \cup\ \bigcup_{i=1}^d
\{w_i,2w_i,\ldots,(u_i-1)w_i\}.
```

Every integer $`0\le t\lt 4P`$ is a sum of at most $`d+3=h-1`$ members of $`D`$ with repetition. Use at most three copies of $`P`$ and one denomination for each nonzero digit of the remainder in mixed radix. On the other hand, the total weight $`S`$ of all denominations satisfies

```math
\frac{S}{P}
=1+\frac12\sum_{i=1}^d\frac{u_i-1}{P_{i-1}}
\lt 1+\frac32+\frac12\sum_{i=2}^\infty 2^{2-i}
=\frac72 .
```

Indeed the groups occupy disjoint intervals $`[w_i,w_{i-1})`$, the first radix is four, and $`u_i/P_{i-1}=2^{2-i}`$ for $`i\ge2`$.

## Repeating the obstruction at growing scales

Use the block idea of [Hegyvári, Hennecart and Plagne, Theorem 3](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf). Put

```math
x_0=h,\qquad X_n=x_n^2,\qquad x_{n+1}=4P X_n+h x_n,
```

and first allow zero in the set

```math
A_0=\{0\}\cup\bigcup_{n\ge0}
\left(x_n+\big(\{0,\ldots,X_n-1\}\cup X_n D\big)\right).
```

Here $`X_n D`$ denotes dilation. Within a block, abbreviate $`x=x_n`$ and $`X=X_n`$. The entire interval $`[x,hx)`$ is in the block since $`x\ge h`$. Pad with zeros. Any integer in $`[hx,x_{n+1})`$ has the form $`hx+tX+s`$ with $`0\le t\lt4P`$ and $`0\le s\lt X`$. Represent $`t`$ with at most $`h-1`$ denominations. Use the corresponding terms $`x+cX`$, one term $`x+s`$, and enough copies of $`x`$ to make exactly $`h`$ terms. This proves cofiniteness.

Now put $`k=P/2`$. All earlier blocks end below $`x`$. Among terms below $`x_{n+1}`$, the special terms $`x+cX`$ can contribute their offsets at most once each in a distinct sum. All other terms are at most $`x+X`$. Consequently every sum of at most $`k`$ distinct terms with value below $`x_{n+1}`$ is at most

```math
kx+(S+k)X .
```

The number of missed integers just before the next block is at least $`(4P-S-k)X-(k-h)x-1`$, which tends to infinity since $`S+k\lt 4P`$. This excludes **every** exact arity through $`k`$ on one basis. Translating $`A_0`$ by one gives a positive basis and translates each exact sumset by its arity, preserving its gaps. Hence $`k(h)\ge P/2+1`$. Taking two logarithms gives the claimed estimate.

## Checking the ordinary order

The minimum number of denominations needed for $`4P-1`$ is $`d+3`$. To see this, normalize each place from smallest weight upward. If $`b\ge1`$ digits at a place sum to $`qu+v`$ with radix $`u`$ and $`0\le v\lt u`$, then $`q\le b-1`$. Replace those digits by $`q`$ units of the next weight and at most one digit at this place. The cost never increases, and the unique normalized expansion has three top units and all $`d`$ digits nonzero.

No sum of at most $`h-1`$ members of $`A_0`$ lies in

```math
\big((4P-1)X+(h-1)x,\ 4PX\big).
```

Otherwise let $`z`$ be the sum of the coefficients of the $`m`$ current terms $`x+cX`$ with $`c>1`$. There are $`b\le h-1-m`$ other terms, each at most $`x+X`$. The upper endpoint forces $`z\le4P-1`$ and the lower endpoint forces $`z+b\ge4P`$. Thus $`4P-1`$ could be made with those $`m`$ denominations and at most $`b-1`$ copies of one, a contradiction. The interval grows without bound. Translation preserves failure of cofiniteness at every smaller exact arity.
