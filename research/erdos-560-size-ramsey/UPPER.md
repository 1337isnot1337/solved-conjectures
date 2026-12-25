# A second-order upper bound for the diagonal size Ramsey number

Let $`\widehat r(K_{n,n})`$ be the minimum number of edges of a finite simple graph such that every red–blue coloring of its edges has a monochromatic complete bipartite graph with both parts of size $`n`$. We obtain

```math
\liminf_{n\to\infty}\sqrt n\left(1-\frac{\widehat r(K_{n,n})}{(e/2)n^3 2^n}\right)
\ge 3+2\sqrt 2.
```

The leading constant $`e/2`$ in the upper estimate is classical. See Conlon, Fox and Wigderson, after Proposition 2.1 in https://arxiv.org/pdf/2111.05420#page=4. Their Conjecture 5.1 predicts a lower bound of the same order. That lower bound remains open. The question is https://www.erdosproblems.com/560.

We use the same scale of complete bipartite host. Counting monochromatic stars of a fixed color on a random set of leaves gives a mean load. To exceed it, we first fix all but a constant number of leaves. A cubic polynomial then finds many pairs of rows that agree more often than the mean suggests. Each choice keeps a positive fraction of the rows for the next step. This lets us accumulate the improvements from successive pairs.

## A correlation lemma

Suppose $`M\to\infty`$ and we have $`N`$ sign vectors of length $`M`$ with $`N/M^{3/2}\to\infty`$. Write

```math
z_{ij}=M^{-1/2}\sum_{a=1}^M u_{ia}u_{ja},
\qquad u_{ia}\in\{-1,1\}.
```

Assume $`z_{ij}\le C`$ for distinct indices, for a fixed constant $`C`$. For every fixed $`0<\varepsilon<1`$, a positive fraction of the ordered pairs of distinct indices satisfy $`z_{ij}\ge 1-\varepsilon`$. The fraction can depend on $`C`$ and $`\varepsilon`$.

To prove this, average over all ordered pairs including the diagonal. We have $`\mathbb E z\ge0`$ and $`\mathbb E z^2\ge1`$ by expanding into squares of averages, retaining the equal-coordinate terms for the second moment. The same expansion for triples gives

```math
\mathbb E z^3-(3-2/M)\mathbb E z
=\frac{6}{M^{3/2}}\sum_{a\lt b\lt c}
\left(\frac{1}{N}\sum_i u_{ia}u_{ib}u_{ic}\right)^2\ge0.
```

Indeed the triples with repeated coordinates account for the linear term. For $`f(z)=(z+1)^2(z-1+\varepsilon)`$ we obtain

```math
\mathbb E f(z)\ge (2+2\varepsilon-2/M)\mathbb E z
+(1+\varepsilon)\mathbb E z^2-1+\varepsilon
\ge 2\varepsilon .
```

The diagonal contributes $`O(M^{3/2}/N)=o(1)`$. On the remaining pairs the polynomial is nonpositive below $`1-\varepsilon`$ and its positive part is bounded in terms of $`C`$. This proves the lemma.

## The host and the initial choice

Fix $`0<c<3+2\sqrt 2`$. Write $`q=2\lfloor n^2/4\rfloor`$, $`m=q/2`$, and

```math
p=\frac{\binom mn}{\binom qn},
\qquad B=\left\lceil\frac{n-c\sqrt n}{p}\right\rceil .
```

We prove that the complete bipartite graph with $`q`$ rows and $`B`$ columns forces the required rectangle for all sufficiently large $`n`$. Suppose to the contrary that a coloring avoids it. All estimates below hold with $`c`$ and an integer $`K\ge2`$ fixed as $`n`$ grows. We will choose $`K`$ at the end.

Within each column keep each color class of size at least $`m-n`$ and ignore any smaller class. For $`t=n-K`$ the sum of $`\binom{|A|}{t}`$ over the retained classes of that column is at least $`2\binom mt`$. If both survive, this follows from discrete convexity. If one was dropped the other has size at least $`m+n`$, and

```math
\frac{\binom{m+n}{t}}{\binom mt}
\ge (1+n/m)^t\longrightarrow e^4>2
```

where the limit refers to the lower bound.

Average over a uniform $`t`$-set of rows and a fair choice of color. Fix a set $`T`$ and color with at least

```math
B\frac{\binom m{n-K}}{\binom q{n-K}}
=Bp\prod_{j=n-K}^{n-1}\frac{q-j}{m-j}
\ge 2^K(n-c\sqrt n)
```

retained columns containing $`T`$ in that color. Keep this color fixed throughout the proof.

## Deficits at successive levels

For any extension $`R\supseteq T`$ with $`|R|=n-k`$ and $`0\le k\le K`$, let $`M_R`$ count the retained columns containing $`R`$ in the chosen color. Define $`\delta_R`$ by

```math
M_R=2^k(n-\delta_R\sqrt n).
```

Thus $`\delta_T\le c`$. Every $`\delta_R`$ is at least $`-O_K(1/\sqrt n)`$. Indeed, complete $`R`$ by choosing $`k`$ more rows uniformly from all unused rows. A counted column survives with probability at least

```math
\frac{\binom{m-n-|R|}{k}}{\binom{q-|R|}{k}}
\ge 2^{-k}(1-O_K(1/n)).
```

The final count is at most $`n-1`$, giving the bound. This estimate uses all unused rows even if the subsequent construction chooses from a smaller set.

At a current set $`R`$ abbreviate its deficit by $`\delta`$ and those after adjoining $`i`$ or $`i,j`$ by $`\delta_i`$ and $`\delta_{ij}`$. Initially the mean of $`\delta_i`$ over unused rows is at most $`\delta_T+O_K(1/\sqrt n)`$, since each counted column retains a fraction at least $`1/2-O(1/n)`$ of the unused rows. Together with the lower bound on every deficit, this gives a pool of $`\Omega_{K,c,\varepsilon}(n^2)`$ rows satisfying $`\delta_i\le\delta_T+\varepsilon`$. For example, apply Markov's inequality to $`\delta_i+C_K/\sqrt n`$ with $`C_K`$ large enough.

Suppose $`k\ge2`$ and a pool of order $`n^2`$ satisfies $`\delta_i\le\delta+D_k`$, where $`D_K=\varepsilon`$. We maintain bounded $`\delta`$ and $`D_k`$ for the fixed number of steps. In the $`M=M_R`$ counted columns put a plus sign for an entry of the chosen color and a minus sign otherwise. For distinct pool rows $`i,j`$ the normalized inner product is exactly

```math
z_{ij}
=\frac{4M_{R\cup\{i,j\}}-2M_{R\cup\{i\}}-2M_{R\cup\{j\}}+M}{\sqrt M}
=\frac{2^k\sqrt n}{\sqrt M}
(\delta_i+\delta_j-\delta-\delta_{ij}).
```

The individual upper bounds in the pool and the global lower bound on $`\delta_{ij}`$ give the required constant upper bound on these off-diagonal scores. Also $`M\sim 2^k n`$. The correlation lemma with parameter $`\varepsilon/2`$ provides a row $`i`$ having order $`n^2`$ other pool rows $`j`$ with $`z_{ij}\ge1-\varepsilon/2`$. For those rows and sufficiently large $`n`$,

```math
\delta_{ij}-\delta_i
\le \delta_j-\delta-(1-\varepsilon)2^{-k/2}
\le D_k-(1-\varepsilon)2^{-k/2}.
```

Adjoin $`i`$, keep these $`j`$ as the next pool and set $`D_{k-1}=D_k-(1-\varepsilon)2^{-k/2}`$. The deficit of the enlarged set has increased by at most $`D_k`$. It stays bounded since there are at most $`K`$ steps, each increment is at most $`\varepsilon`$, and the global lower bound continues to apply.

At $`k=1`$ choose any row left in the pool. A completed set has positive deficit, while the construction gives

```math
0<\delta_{\mathrm{final}}
\le c+\sum_{k=1}^K D_k
=c+K\varepsilon-(1-\varepsilon)
\sum_{k=2}^K(k-1)2^{-k/2}.
```

The infinite sum is $`(1/2)/(1-1/\sqrt2)^2=3+2\sqrt2`$. First take a finite $`K`$ whose partial sum exceeds $`c`$, then choose a sufficiently small fixed $`\varepsilon>0`$. The last display is impossible for all sufficiently large $`n`$. No uniform estimate in growing $`K`$ is needed.

Finally $`\log(2^n p)=-n(n-1)/(2q)+O(n^3/q^2)=-1+O(1/n)`$ by expanding the product. Hence the host has

```math
qB=(e/2)n^3 2^n\left(1-\frac{c}{\sqrt n}+O(1/n)\right)
```

edges. Letting $`c`$ approach the indicated limit proves the assertion.

## Scope and provenance

OpenAI Codex developed the proof for Cinna Davis on 25 December 2026. Two other Codex agents checked the recurrence, the moment identity and the bounds needed for its iteration. These are internal mathematical checks. There is no Lean formalization or claim of priority.

The fixed-smaller-side results of Pikhurko at https://arxiv.org/abs/math/0101197 and the equal-host-side density theorem of Mubayi at https://arxiv.org/abs/2609.32937 concern different parameter ranges. The weighted-star comparison at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/STARS.md explains why a single fixed weighted average of star loads cannot give this saving.

If you use the bound, please cite https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/UPPER.md and https://itsdavis.com/.
