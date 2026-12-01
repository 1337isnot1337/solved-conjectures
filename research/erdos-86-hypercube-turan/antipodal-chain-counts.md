# Antipodal shortest paths in square-free cubes

Let $M_t$ be the largest number of shortest paths between a pair of opposite vertices in a square-free subgraph of $Q_t$. Put $m_t=M_t/t!$. Define $`p_*`$ to be the limiting extremal edge density in Erdős #86. These quantities satisfy

```math
p_*\le \inf_{t\ge1}m_t^{1/t}=\lim_{t\to\infty}m_t^{1/t}.
```

Thus proving exponential rate one half for the maximal number of retained antipodal chains, as a fraction of all chains, would settle the full conjecture. This is a sufficient route using unrestricted subgraphs. The exponential upper bound at rate one half is proved below for graphs whose selectors depend on a bounded number of block counts. An upper bound of that strength for general subgraphs is still missing.

## Edge density forces shortest paths

Let $H\subseteq Q_n$ have density $p$ and average degree $\bar d=pn$. For $t\ge1$ the number of directed walks of length $t$ in $H$ is at least $2^n\bar d^t$. One proof uses a random walk started from its stationary law $\pi(x)=d(x)/(2|E(H)|)$, ignoring isolated vertices. Its entropy is $\log(2|E(H)|)+(t-1)\mathbb E_\pi\log d(x)$. By convexity of $d\log d$ the last expectation is at least $\log\bar d$. Exponentiating the entropy lower bound bounds the size of the support from below. The empty graph case is immediate.

An ambient walk is determined by its starting vertex and its ordered directions. At most $2^n\binom t2 n^{t-1}$ such walks repeat a direction, by the union bound over pairs of steps. The remaining walks are shortest paths between opposite vertices of coordinate $t$-faces. For any fixed start and set of $t$ free directions their number is at most $M_t$ when $H$ is square-free. Therefore

```math
p^t\le m_t\frac{(n)_t}{n^t}+\frac{\binom t2}{n}.
```

First let $n$ grow for fixed $t$. Also $m_{r+s}\le m_r m_s$: split the paths at rank $r$ within their $(r+s)$-face. There are $\binom{r+s}r$ possible intermediate vertices, and each contributes at most $M_rM_s$ paths. Submultiplicativity gives the infimum and the limit.

## The chain family formulation

Identify each path from the empty set to the full set with a permutation of the coordinates. The permutations of the retained paths have two properties.

- They are closed under splicing at any common prefix set. If permutations reach the same subset at the same time, the prefix of either can be followed by the suffix of the other.
- They contain no two permutations differing only by a swap of adjacent entries, since those paths would use all edges of a square.

The two properties also suffice. Take the edges used by any permutation in a family with those properties. If there is a full square in this union, choose a common prefix reaching its bottom and a common suffix leaving its top. Starting with the chosen prefix, splice with a path using the first edge of either route across the square. At the middle vertex splice with a path using the second edge, then attach the common suffix. This gives both permutations that differ only by the adjacent swap, a contradiction. The same splicing process shows that the paths in the union are exactly the given family.

The splicing property is material for an entropy argument. For example, the family of all even permutations satisfies adjacent-swap avoidance and has half of all permutations. In dimension at least four it fails splicing closure, since independently switching the orders of the first two and the last two coordinates preserves sign but splicing between those pairs need not preserve it.

## The gap in the current general chain bound

Grouping a permutation into consecutive pairs of steps gives $m_t\le2^{-\lfloor t/2\rfloor}$. If the unordered directions in each pair and the last direction for odd $t$ are fixed, every pair has at most one valid order. The lower bound $m_t\ge1/\binom t{\lfloor t/2\rfloor}$ comes from partitioning the directions into two balanced classes. Alternate which class is retained in successive ranks. A square using a single class misses one of its ranks, and a square using both classes has at most one of its two monotone routes. The accepted words use each class alternately, giving the claimed fraction.

There is strict inequality in the paired-step upper bound in dimension eight. If every ordered list of unordered pairs admitted a path, then from any even-rank vertex $S$ there would be a path adding any specified pair outside $S$, and to $S$ a path removing any specified pair inside it when read backward. Thus at most one upward edge and at most one downward edge is missing at each vertex of rank four. A uniform square with bottom rank three and top rank five would then have at least $4-2/4-2/4=3$ retained edges in expectation. They would all have exactly three retained edges. But at any vertex of rank four the missing incoming direction and missing outgoing direction determine a square with at least two missing edges. That is impossible. This strict bound on the chain rate is still weaker than known upper bounds on $`p_*`$. Bridging the remaining chain gap would require using splicing or several interacting rank cuts beyond the paired-step count.

## Charging a missing edge at the next cut

For even $t$ put $\alpha_t=2^{t/2}m_t$. A sharper exponential bound follows by forcing interaction between the first two pairs of steps:

```math
\alpha_t\le\bigl(15/16+O(1/t)\bigr)\alpha_{t-4}.
```

In particular the upper bound for the chain rate becomes $2^{-1/2}(15/16)^{1/4}$. This is an unconditional chain bound and remains weaker than the best general density bound. [Zhou et al., Theorem 1.3](https://arxiv.org/abs/2611.27284v2)

To prove the recurrence, start paths at the empty set. Let $\mathcal R$ be the two-element sets reached by an accepted two-step path and put $F=|\mathcal R|/\binom t2$. Each pair in $\mathcal R$ has a unique first coordinate. For each coordinate $i$, let $R_i$ be the labels $j$ for which the path to $`\{i,j\}`$ goes through $`\{i\}`$. If $j,k\in R_i$ are distinct, the edges from both pairs $`\{i,j\},\{i,k\}`$ to $`\{i,j,k\}`$ cannot both be retained. Otherwise they form a full square with the two edges out of $`\{i\}`$. Count one omitted edge for this pair $j,k$. An omitted upward edge from a reached pair can be counted only for its unique first coordinate, and there only for the two other labels prescribed by the edge.

Write $y_P$ for the fraction of missing upward directions from $P\in\mathcal R$. Summing over the $R_i$ and applying convexity to the counts gives, for nonzero $F$,

```math
\frac1{|\mathcal R|}\sum_{P\in\mathcal R} y_P
\ \ge\ \frac{\sum_i\binom{|R_i|}2}{(t-2)|\mathcal R|}
\ \ge\ \frac F4-O(1/t).
```

From a particular $P$, its next unordered pair of directions has no valid route if both directions are missing at $P$. Every other pair has at most one valid route. After this second two-step cut, the remaining fraction of ordered lists of direction pairs that can succeed is at most $\alpha_{t-4}$. Thus the fraction continuing from $P$ is at most $\alpha_{t-4}(1-y_P^2+O(1/t))$. Averaging over the reached pairs, the preceding estimate and Jensen's inequality give an overall upper bound $\alpha_{t-4}(F-F^3/16+O(1/t))$. The function $F-F^3/16$ increases on $`[0,1]`$ and reaches $15/16$. The recurrence follows. Iterating along the even dimensions gives the claimed chain rate bound, since the vanishing errors in the multiplicative factors have average tending to zero.

## Block-count rules have chain rate one half

Partition the coordinates of $Q_t$ into $r$ nonempty classes of sizes $n_1,\ldots,n_r$. Suppose retention of an upward edge depends only on its class and the number of set bits in each class at its lower endpoint. We bound the retained path fraction from the empty set to the full set by

```math
\frac{(t+1)(1+1/t)^t}{2^t\,\Pr\{N_i=n_i\text{ for all }i\}},
```

where $N_i$ are the class counts of $t$ independent draws with probabilities $q_i=n_i/t$. The bound is $2^{-t}\exp(o(t))$ if $r=o(t/\log t)$.

Use the class-count states $s=(s_1,\ldots,s_r)$ and define a matrix $B$ with entry $q_i$ from $s$ to $s+e_i$ when that class is retained there. The probability of a legal sequence of independent class draws reaching the full count state is the corresponding entry of $B^t$. Given exact class counts, a uniform direction permutation has uniform class word, matching the conditional distribution of these independent draws.

Transitions in any fixed class form a matching on the state graph. Otherwise there are two consecutive increments of that class. The rule would then allow both orders of two distinct coordinates in the class, forming a full square. Therefore the weighted degree in the symmetric matrix $B+B^{\mathsf T}$ is at most $\sum_i q_i=1$ at every state. For every real vector $v$, we have $`v^{\mathsf T}Bv\le\|v\|_2^2/2`$ by bounding each product of two coordinates by half their squared sum.

For $\theta>1/2$ it follows that $`\|(\theta I-B)v\|_2\ge(\theta-1/2)\|v\|_2`$. The inverse exists since $B$ is nilpotent, and its finite geometric expansion has nonnegative entries. Each entry of $B^t$ is thus at most $\theta^{t+1}/(\theta-1/2)$ by comparing to the corresponding inverse entry. Taking $\theta=(1+1/t)/2$ gives the numerator of the path estimate divided by $2^t$.

Finally, the exact count vector $(n_1,\ldots,n_r)$ is a mode of the multinomial law. If any different vector has an excess in class $j$ and a deficit in class $i$, shifting one count from $j$ to $i$ increases its probability, because the ratio is $N_jq_i/((N_i+1)q_j)>1$. There are at most $(t+1)^r$ count vectors. The required conditioning probability is at least $(t+1)^{-r}$, which establishes the rate when $r=o(t/\log t)$.

For arbitrary square-free subgraphs, a class-count state need not preserve the retention of a concrete direction. The matching argument uses that invariance when it turns two consecutive abstract increments into a full square.
