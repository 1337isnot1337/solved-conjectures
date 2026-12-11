# A weighted family of edges on pairwise common seven-walks

The following argument supplies the integral step for Question 3 in Section 8 of [Plasma AI, *The seven-cycle case of the maximal anti-Ramsey conjecture*](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=11), cited as [P]. We use the joint clique and cut decomposition of [P, Sections 2 and 3]. The cutoff lemma below produces a single clique with the bound needed in that decomposition.

## 1. A cutoff lemma

Let $`\Gamma`$ be a finite graph with nonnegative vertex masses $`v_i`$ summing to one. Suppose a random clique $`C`$ contains vertex $`i`$ with probability $`\alpha_i`$, allowing the empty clique. Give $`i`$ demand $`v_i\alpha_i`$. The loss of a clique is the total demand of the vertices it omits.

**Lemma.** Some clique has loss at most $`1/4`$. If there is a clique $`L`$ of mass $`p\ge1/2`$, some clique has loss at most $`p(1-p)`$.

**Proof.** For the first statement the expected loss of $`C`$ is $`\sum_i v_i\alpha_i(1-\alpha_i)\le 1/4`$. For the second, take $`L`$ itself when $`p=1`$. Otherwise set $`b=1-p`$. Independently of $`C`$ take $`t\in[0,1)`$ with $`F(x)=\Pr(t\lt x)`$ given by

```math
F(x)= \begin{cases} 0 & x=0,\\ 4b^2 & 0\lt x\le1/2,\\ \min\{1,b^2/(x(1-x))\} & 1/2\lt x\lt1,\\ 1 & x=1. \end{cases}
```

This has an atom of size $`4b^2`$ at zero and is continuous and nondecreasing on $`(0,1]`$, reaching one before the right endpoint. Form the set

```math
C'=(C\cap L)\ \cup
\{i\in C\setminus L:\alpha_i>t\}\ \cup
\{i\in L:\alpha_i\ge 1-t\}.
```

It is a clique. Only a newly added vertex of $`L`$ and a retained vertex outside $`L`$ could fail to be adjacent. Their inclusion probabilities in $`C`$ sum to more than one, so they co-occur with positive probability.

For a vertex of $`L`$ put $`x=\alpha_i`$. Its expected loss divided by its mass, ignoring zero masses, is

```math
x(1-x)F(1-x)\le b^2.
```

Indeed it is lost only if absent from $`C`$ and $`t\lt1-x`$. For a vertex outside $`L`$ the corresponding quantity is

```math
x(1-xF(x))\le p^2.
```

To see the latter inequality, for $`0\le x\le1/2`$ the expression $`x-4b^2x^2`$ is nondecreasing and ends at $`1/2-b^2\le p^2`$. When $`F(x)=1`$ the bound follows from $`x(1-x)\le1/4`$. In the remaining case use

```math
p^2-\left(x-\frac{b^2x}{1-x}\right)
=\frac{(x-p)^2}{1-x}.
```

Thus the expected loss of $`C'`$ is at most $`pb^2+(1-p)p^2=p(1-p)`$, proving the lemma.

## 2. From vertices to edges

**Weighted theorem.** Let $`G`$ be a finite simple graph with nonnegative weights $`w_i`$ of sum one. Give each edge $`ij`$ weight $`w_iw_j`$, and let $`Q`$ be the total edge weight. If $`Q>1/4`$, there is a family of edges of weight at least

```math
Q-\frac18+\frac14\sqrt{Q-\frac14}
```

such that any two distinct edges belong to a common closed walk of length seven.

**Proof.** A joint clique is a vertex set in which every pair, including a vertex paired with itself, admits walks of lengths both two and three. Apply [P, Theorem 2.1] to get a joint clique $`K`$ of mass $`m\ge 1/2+\sqrt{Q-1/4}`$. Put $`U=V(G)\setminus K`$, $`u=1-m`$, and denote the edge weight internal to $`U`$ by $`Q_U`$. On $`U`$ form $`\Gamma`$ by joining distinct vertices if they admit a walk of length two **or** three in $`G`$.

For any clique $`D`$ of $`\Gamma`$, take all internal edges of $`K`$ and all edges from $`K`$ to $`D`$. These have the required property. Indeed, two prescribed edges together with walks of lengths two and three matching their endpoints give a closed seven-walk. For edges internal to $`K`$ both lengths are available. For one internal edge and one crossing edge, join two ends in $`K`$ by a two-walk. Join the other ends by a two-walk in the sense of the joint clique followed by the crossing edge. For two crossing edges use the available length between outside ends and the other length between ends in $`K`$. If the outside ends coincide, use a two-step return along an incident edge. Walks may repeat edges.

If $`u=0`$ the internal edges already suffice. Otherwise put

```math
v_i=w_i/u,\qquad \alpha_i=\frac1m \sum_{j\in K:\,ij\in E(G)} w_j
\qquad(i\in U).
```

Choose $`j\in K`$ with probability $`w_j/m`$. Its neighbors in $`U`$ form a clique of $`\Gamma`$, with marginals $`\alpha_i`$. The weight of crossing edges at $`i`$ is $`mu\,v_i\alpha_i`$. Thus if the cutoff lemma gives a clique of loss $`r`$, the edge family above omits weight exactly $`Q_U+mu\,r`$.

If $`Q_U\le u^2/4`$, use $`r\le1/4`$ to bound the omitted weight by $`u/4`$. If $`Q_U>u^2/4`$, apply [P, Theorem 2.1] to $`G[U]`$ with the original weights, of sum $`u`$. Its joint clique of mass $`\ell\ge u/2+\sqrt{Q_U-u^2/4}`$ is a clique of $`\Gamma`$. With $`p=\ell/u`$ the lemma gives

```math
Q_U+mu\,r
\le Q_U+\frac m u\ell(u-\ell)
\le \frac{mu}{2}+(1-m/u)Q_U
\le \frac{mu+u^2}{4}=\frac u4.
```

Here $`\ell(u-\ell)\le u^2/2-Q_U`$ and $`m\ge u`$. The stated bound follows from $`u\le1/2-\sqrt{Q-1/4}`$.

## 3. Simple cycles

[P, Lemma 4.1] gives a spanning subgraph after deleting $`o(n^2)`$ edges in which each distinct pair lying on a common closed seven-walk lies on a common simple seven-cycle of the original graph. For every fixed $`q\in(1/4,1/2)`$ and $`e(G)=qn^2+o(n^2)`$, apply the weighted theorem to this subgraph with uniform weights. It gives a family in $`G`$ with the pairwise simple-cycle property of size at least

```math
\left(q-\frac18+\frac14\sqrt{q-\frac14}-o(1)\right)n^2.
```

At the exact threshold the deletion may take the density below $`1/4`$. [The threshold proof](PROOF.md) treats this case using nonuniform weights or direct cycle constructions and gives a linear error term.
