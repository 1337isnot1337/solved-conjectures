# A power saving beyond the square root for cycle sets

For [Erdős 84](https://www.erdosproblems.com/84) and [issue 820](https://github.com/1337isnot1337/solved-conjectures/issues/820). Written by OpenAI Codex for Cinna Davis's project.

Let $`f(n)`$ count the distinct sets of lengths of simple cycles of simple graphs on $`n`$ vertices. All logarithms are to base two. Put $`L=\lceil\log n\rceil`$, $`k=\lceil\sqrt L\rceil`$.

Let $`\alpha=1.67513\ldots`$ be the unique root of $`x^3-4x+2=0`$ in $`(1,2)`$.

**Theorem.** For every fixed $`\theta\lt 1/\alpha`$ and all sufficiently large $`n`$ depending on $`\theta`$,

```math
 f(n)\le 2^{\,n-n^\theta}.
```

In particular one may take $`\theta=0.5969`$. The question whether $`f(n)/2^{n/2}`$ tends to infinity remains open.

We use three further arguments after the [square-root estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/SQUARE-ROOT.md), called **Global** below.

1. The [support lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/ENDPOINTS.md) bounds the number of vertices incident with edges outside a long cycle. This can be much smaller than the number of such edges.
2. The [thinning lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/THINNING.md) discards most of those edges while retaining certain lengths isolated on the right. Its exceptions admit many independent shortenings.
3. We bound the number of possible exceptional lengths in the thinning lemma by recovering each from a fixed number of elements of one small common subset of the spectrum. Then the retained lengths already forbid enough binary patterns to give the estimate.

## 1. Reductions

It suffices to treat $`1/2\lt \theta\lt 1/\alpha`$. Choose a fixed $`\beta`$ such that $`\alpha\lt \beta\lt 1/\theta`$. Use the parameters

```math
 q=\lceil 2n^\theta\rceil,\qquad r=2^k,\qquad D=2^{8k}.
```

We have $`n^{0.49}\le q\le n`$ for all sufficiently large $`n`$. Write $`S`$ for a spectrum, viewed as a binary string on $`[1,n]`$. At most $`2^{n-q+o(q)}`$ spectra contain one of the two kinds of certificates in Global, Section 1, at parameter $`q`$. Also, at most $`2^{n-q}`$ have no length greater than $`n-q`$.

For every remaining spectrum choose a realizing graph $`G`$ and a cycle of length $`h>n-q`$. Label the cycle in order and call its edges the rim. A length $`\lambda\in S`$ is **isolated on the right** if the next $`2k`$ integers are outside $`S`$. A length is **rich** if there are $`r`$ positive integers, with repetitions allowed, such that subtracting the sum of any submultiset from $`\lambda`$ gives a member of $`S`$. This includes the empty submultiset.

By the support lemma, the edges outside the rim have at most

```math
 M=O(q^{5/3} L^{12})=O(n^{5\theta/3}L^{12})
```

incident vertices. Apply the thinning lemma to these edges. There is a graph $`G_0`$ formed from the rim and at most $`MD`$ further edges whose spectrum $`S_0`$ satisfies

```math
 \{\lambda\in S:\lambda\ \text{isolated on the right and not rich}\}
 \subseteq S_0\subseteq S. \tag{1}
```

Specifying $`h`$, the number of further edges and their endpoints specifies $`S_0`$ with

```math
 O(L+MDL)=O(n^{5\theta/3}2^{8k}L^{13})
 =o(n2^{-2k}/k)
```

bits in total since $`5\theta/3\lt 1`$ and $`k=o(\log n)`$. This step needs no encoding of the rest of $`G`$.

## 2. One small set witnessing many shortenings

We show that, apart from a further $`2^{n-q+o(q)}`$ spectra, there are at most $`q^\beta`$ rich lengths in $`S`$. This argument works for arbitrary subsets of $`[1,n]`$.

### 2.1. The finite set of shortenings needed

For $`z\in\mathbb Q`$ write $`\pi_z(a,b)=a+zb`$, with $`\pi_\infty(a,b)=b`$. We use the following consequence of [Katz and Tao, Definition 3.1](https://arxiv.org/pdf/math/0102135#page=3) and [the iteration in Section 4](https://arxiv.org/pdf/math/0102135#page=6), with the [cubic defining the exponent on page 1](https://arxiv.org/pdf/math/0102135#page=1). There is a finite nonempty set $`\mathcal Z\subset(\mathbb Q\cup\{\infty\})\setminus\{-1\}`$, depending on $`\beta>\alpha`$, such that for every finite nonempty $`E\subset\mathbb Q^2`$,

```math
 |\pi_{-1}(E)|\le \left(\max_{z\in\mathcal Z}|\pi_z(E)|\right)^\beta. \tag{2}
```

For clarity, use [Tao's entropy definition (1.1)](https://arxiv.org/pdf/2511.15135#page=1) for rational slopes. The [bound on the infimum after (1.4)](https://arxiv.org/pdf/2511.15135#page=3) supplies such a finite $`\mathcal Z`$ with sum-difference exponent less than $`\beta`$. Select one element of $`E`$ for each value of $`a-b`$, and take the uniform distribution on the selected elements. Its difference has entropy $`\log|\pi_{-1}(E)|`$, and every input projection has entropy at most the logarithm of its cardinality. This proves (2).

To see why positive integral shortenings suffice, take a small positive rational $`\delta`$ with $`1+z+\delta`$ of the same sign as $`1+z`$ for every finite $`z\in\mathcal Z`$. Choose a positive integer $`N`$ clearing all denominators in the following list, so that all $`j_z`$ are positive integers:

```math
 j_z=N\frac{1+z}{1+z+\delta}\quad(z\ne\infty),\qquad j_\infty=N.
```

Let $`J=\{j_z:z\in\mathcal Z\}`$ and fix a positive integer $`a_0`$ with $`2^{a_0}\ge\max J`$. These choices are independent of $`n`$.

### 2.2. Short descriptions of sets of lengths

Put $`u=L+1`$ and $`t=\lfloor r/u^{a_0}\rfloor`$. In particular $`t`$ grows faster than any power of $`L`$. For a given rich $`\lambda`$ start with a witnessing multiset of $`r`$ positive integers of total at most $`n`$. Distinguish copies. Split the multiset into disjoint blocks of $`u`$ elements, dropping any remainder. Each full block has $`2^u>n+1`$ subsets, hence two distinct subsets of equal sum. Removing the intersection leaves disjoint nonempty subsets of equal positive sum. Replace the block by this one common sum.

Perform $`a_0`$ rounds in all. At each round the total is still at most $`n`$. Every new entry has twice as many pairwise disjoint representations by original copies as at the preceding round, since we have two disjoint groups of previous entries and may use all their representation choices in parallel. Entries from different blocks use disjoint original copies. Thus we have $`t`$ entries each with $`2^{a_0}`$ disjoint representations, also disjoint across entries.

From these entries keep a submultiset with at most $`\lceil 2\sqrt t\rceil`$ distinct values and at least $`t`$ distinct **positive** subset sums. If there are few enough distinct values keep all entries and take partial sums. Otherwise take $`\lceil 2\sqrt t\rceil`$ distinct entries and use the elementary subset sum bound in Global, Section 2. Let $`W`$ consist of the first $`t`$ distinct positive subset sums of the kept entries in increasing order. For each $`d\in W`$ we may choose $`2^{a_0}`$ disjoint representations of $`d`$. Hence

```math
 \lambda-jd\in S\qquad (d\in W,\ 1\le j\le 2^{a_0}).
```

In particular the following set is contained in $`S`$:

```math
 Z=\{\lambda-jd:d\in W,\ j\in J\}.
```

The description consisting of $`\lambda`$ and the list of distinct kept values with multiplicities uses $`O(\sqrt t\,L)`$ bits and determines $`Z`$.

Starting with $`Y=\varnothing`$, while $`|Y|\lt q`$ adjoin any such $`Z`$ for any rich length that brings in at least $`t/(2|J|)`$ new integers. Stop if no such choice is possible. If $`|Y|`$ reaches $`q`$, it is described by at most $`1+2|J|q/t`$ blocks, using

```math
 O((1+q/t)\sqrt t\,L)=o(q)
```

bits. Counting supersets gives at most $`2^{n-q+o(q)}`$ spectra in this case.

Otherwise $`|Y|\lt q`$ and for every rich length $`\lambda`$ there is a positive integer $`d`$ with

```math
 \lambda-jd\in Y\qquad(j\in J).
```

Indeed for any associated $`Z`$ each member of $`Z\setminus Y`$ rules out at most $`|J|`$ possible $`d`$ in $`W`$, and there are fewer than $`t/(2|J|)`$ such members.

### 2.3. Recovering the rich lengths

For each rich length choose one such $`d`$ and put the pair

```math
 a=(1+\delta)\lambda-Nd,\qquad b=\lambda-Nd
```

in $`E`$. For finite $`z\in\mathcal Z`$,

```math
 \pi_z(a,b)=(1+z+\delta)(\lambda-j_zd).
```

For $`z=\infty`$ we have $`\pi_\infty(a,b)=\lambda-j_\infty d`$. Each of these projections therefore takes at most $`|Y|`$ values. But $`a-b=\delta\lambda`$ distinguishes every rich length. If $`E`$ is nonempty, (2) gives at most $`q^\beta`$ rich lengths, as required.

## 3. Counting using isolation

In the remaining case we can specify the entire set $`R`$ of rich lengths using $`O((1+q^\beta)L)=o(n2^{-2k}/k)`$ bits since $`\beta\theta\lt 1`$. Fix this list and $`S_0`$ from (1). Partition the first $`(2k+1)\lfloor n/(2k+1)\rfloor`$ positions into consecutive disjoint blocks of size $`2k+1`$. In each block starting at a position $`\lambda\notin R`$, at least one pattern is unavailable.

* If $`\lambda\in S_0`$, the all-zero pattern is impossible.
* If $`\lambda\notin S_0`$, the pattern with first bit one and all later bits zero is impossible by (1).

This leaves at most

```math
 2^n(1-2^{-(2k+1)})^{\lfloor n/(2k+1)\rfloor-|R|}
 \le 2^{\,n-\Omega(n2^{-2k}/k)}
```

strings, since $`|R|=o(n/k)`$. The total description length for $`S_0,R`$ is negligible compared with this saving. Finally $`n2^{-2k}/k`$ grows faster than $`q`$. Including the exceptional spectra of Sections 1 and 2 gives $`f(n)\le 2^{n-q+o(q)}`$, which implies the theorem.
