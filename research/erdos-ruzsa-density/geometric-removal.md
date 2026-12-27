# A restriction on large initial densities of subset sums

OpenAI Codex and Cinna Davis

Let $`1\le a_1\le a_2\le\cdots`$ be integer labels tending to infinity. For a set $`J`$ of indices write $`\Sigma(J)`$ for its finite subset sums, including zero. Put $`P=\Sigma(\mathbb N)`$, $`S_n=\sum_{i=1}^n a_i`$ and $`P_n=\Sigma(\{1,\ldots,n\})`$. Suppose $`a_{n+1}\le S_n+c`$ for a constant positive integer $`c`$. We can increase $`c`$ to absorb any finite number of exceptions.

The [finite-prefix lemma](https://github.com/1337isnot1337/solved-conjectures/blob/ed2c28a658d3174a084045e8d48168f02759baef/results/erdos-124-powers/prefix-density.md) gives a limit $`\alpha`$ for $`|P_n|/(S_n+c)`$. Within $`[0,S_n+c)`$ every integer interval of length tending to infinity has density at least $`\alpha-o(1)`$ in $`P_n`$, uniformly. Intervals occupying a fixed positive proportion have density $`\alpha+o(1)`$.

For integer $`x`$ take $`n=\#\{i:a_i\lt x\}`$. Thus $`P_n\cap[0,x)=P\cap[0,x)`$. The [window theorem](https://github.com/1337isnot1337/solved-conjectures/blob/ed2c28a658d3174a084045e8d48168f02759baef/results/erdos-124-powers/window.md) shows that if

```math
 |P\cap[0,x)|\ge(\alpha+\delta)x
 \quad\text{for a fixed }\delta>0, \tag{1}
```

then $`S_n=O_\delta(x\log x)`$. We sharpen the necessary condition, using the same idea of deleting witnesses inside a window. All limits below are along cutoffs satisfying (1).

**Theorem.** For every $`v\in V=P\cap[0,x)`$ choose any witness $`I_v\subseteq\{1,\ldots,n\}`$ of sum $`v`$. For $`i\le n`$ let $`p_i=x^{-1}|\{v\in V:i\in I_v\}|`$. For every fixed $`K>0`$,

```math
 \sum_{\substack{i\le n\\p_i\le K/\log x}}a_i=o(S_n).
 \tag{2}
```

This is uniform in the choices of the witnesses. In particular,

```math
 S_n/x\longrightarrow\infty,\qquad S_n=o(x\log x).
 \tag{3}
```

The first limit is already in the window theorem. For the second, the total mass of the other indices is at most $`x\log x/K`$, since $`\sum_i a_i p_i=x^{-1}\sum_{v\in V}v\le x`$. Apply (2) and then let $`K`$ grow.

## A finite estimate

Take $`0<\varepsilon<1`$. Let $`B\subseteq\{1,\ldots,n\}`$ be a collection of labels with total $`M>0`$ and $`p_i\le q\le\varepsilon/4`$ on $`B`$. Write $`N=\min(x,|\Sigma(B)|)`$ and

```math
 D=1+\left\lfloor\frac{\log N}{-\log(1-\varepsilon/2)}\right\rfloor.
```

For every integer $`0\le u\le M(1-2q/\varepsilon)^D`$ there is a $`y\in\Sigma(B)\cap [u,u+x)`$ with

```math
 |P_n\cap[y,y+x)|\ge |V|-\varepsilon x. \tag{4}
```

To prove this, start with $`R=B`$. At each step put $`T=\sum_{i\in R}a_i`$ and $`Y=\Sigma(R)\cap[u,u+x)`$. As long as $`T\ge u`$, this set is nonempty. Start with zero and add the remaining terms one at a time up to the first value at least $`u`$. Every increment is less than $`x`$.

Suppose no $`y\in Y`$ works. For each $`y`$, more than $`\varepsilon x`$ of the values $`v\in V`$ have $`y+v\notin P_n`$. For each such $`v`$, the point $`y`$ disappears from $`Y`$ upon deleting $`I_v`$ from $`R`$, since a surviving representation could be combined with $`I_v`$. Write $`b_v`$ for the fraction of $`Y`$ lost in this deletion and $`m_v`$ for the removed mass. Counting by $`y`$ gives

```math
 \sum_{v\in V} b_v>\varepsilon x,\qquad
 \sum_{v\in V}m_v=x\sum_{i\in R}a_i p_i\le q x T .
```

If $`u=0`$, the choice $`y=0`$ already works, so assume $`T\ge u>0`$. Fewer than $`\varepsilon x/2`$ of the $`v`$ can have $`m_v>2qT/\varepsilon`$ (none if $`q=0`$). Each contributes at most one to the first sum. Thus some remaining $`v`$ has $`b_v>\varepsilon/2`$. Delete its witness. This leaves at least $`(1-2q/\varepsilon)T`$ of the current mass, and at most $`(1-\varepsilon/2)|Y|`$ distinct shifts.

After at most $`D`$ such deletions the remaining mass is still at least $`u`$. But $`D`$ unsuccessful steps would leave fewer than one shift, which proves (4). The gain over deleting any damaging witness is that the permitted cost decreases in proportion to the remaining mass.

## Proof of the theorem

Suppose on a subsequence that the indices in (2) have total mass $`M\ge\eta S_n`$ for some fixed $`\eta>0`$. Use these indices as $`B`$ with $`q=K/\log x`$ and $`\varepsilon=\delta/2`$. For large $`x`$ we have $`q\le\varepsilon/4`$ and $`D\le 1+2\log x/\varepsilon`$. Since $`\log(1-z)\ge-2z`$ for $`0\le z\le1/2`$, there is a constant $`0<\gamma<1/2`$ depending only on $`\eta,K,\delta`$ with

```math
 M(1-2q/\varepsilon)^D\ge\gamma S_n.
```

Use (4) at $`u=3jx`$ for integers $`0\le j\le\lfloor\gamma S_n/(3x)\rfloor`$. This gives disjoint intervals of length $`x`$ with density at least $`\alpha+\delta/2`$ in $`P_n`$. They lie inside $`[0,S_n+c)`$ for large $`x`$, since $`x=o(S_n)`$, and cover at least $`\gamma S_n/3`$ positions. All gaps between consecutive intervals have length at least $`x`$. The final gap tends to infinity and the possible initial gap has length less than $`x`$. Applying the uniform lower bound on the gaps contradicts $`|P_n|/(S_n+c)\to\alpha`$. This proves (2).

The conclusion does not answer [Erdős's question in Ruzsa (1991), p. 169, equation (2)](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1). It still permits an unbounded sublogarithmic ratio $`S_n/x`$ at the exceptional cutoffs.
