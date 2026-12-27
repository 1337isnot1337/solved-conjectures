# A counting identity for complementary arrays

Suppose a Latin square of order $n$ has maximum partial transversal size $m=n-2$. In the [splitting argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SPLIT.md), choose either one of the two closed arrays as $L$. Write $h$ for its number of symbols. Put **all** unassigned original matching triples on the other side, giving an array $R$ with $k=m-h$ symbols. Use every entry of the square lying wholly on its own side.

The labels in each of the three classes $A,B,C$ now form two complementary sets.

| Array | Rows | Columns | Symbols |
| --- | --- | --- | --- |
| $L$ | $B_L$ of size $h+1$ | $A_L$ of size $h+2$ | $C_L$ of size $h$ |
| $R$ | $B_R$ of size $k+1$ | $C_R$ of size $k+2$ | $A_R$ of size $k$ |

Here and below triples are in $A,B,C$ order. A full matching in either array covers its symbol set.

**Lemma.** The array $R$ is closed. If $e_L,e_R$ denote the numbers of filled cells, then

```math
e_L+e_R=h^2+k^2-hk+h+k .
```

**Proof.** There is a full matching in $R$ given by the original triples assigned there. Suppose some full matching leaves a row and column of $R$ unused whose cell is blank. The corresponding pair in the square has its output in $A_L$. Every column of $L$ can be omitted individually by a full matching there. Use one omitting this output, and adjoin the cell to the two disjoint matchings. The result has size $m+1$, a contradiction. Rows and columns in the enlarged $R$ need not all be omittable for this argument.

For each pair $(a,z)\in A_L\times C_R$, the unique third label is either in $B_L$ or in $B_R$. In the first case it gives a blank cell of $L$, in the second a blank cell of $R$. Conversely, every blank cell on either side arises precisely once this way. Hence

```math
(h+1)(h+2)-e_L+(k+1)(k+2)-e_R=(h+2)(k+2).
```

Expanding gives the identity.

At $h=k=7$ the sum is 63, so one array has at most 31 entries. At $h=6,k=8$ it is 66. These examples apply to a hypothetical counterexample of order 16.

## Local forms of the count

Write $d(z)$ for the degree of a column $z$ in $R$ and $d(b)$ for the degree of a row $b$ in $R$. Define

```math
\begin{aligned}
 W_z &= \{(r,a)\in B_L\times A_L \mid (a,r,z)\text{ is an entry of the square}\},\\
 U_b &= \{(t,a)\in C_L\times A_L \mid (a,b,t)\text{ is an entry of the square}\}.
\end{aligned}
```

The $W_z$ partition the blank cells of $L$. The $U_b$ partition its absent symbol-column pairs. In each individual set neither coordinate repeats. Counting the labels in $A_L$ used with $z$ or with $b$ gives

```math
\begin{aligned}
 w_z=|W_z|&=(h+2)-(k+1-d(z))=d(z)+h-k+1,\\
 u_b=|U_b|&=(h+2)-(k+2-d(b))=d(b)+h-k.
\end{aligned}
```

In particular $d(z)\ge k-h-1$ and $d(b)\ge k-h$. The formulas apply even if some original matching triples never move.

## Three simultaneous entries

Here is a strengthening of the [two-entry restrictions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/CROSS.md). We may start with any known subarray $E\subseteq L$ on the same label sets. Let $S$ be its blank positions, and let $T$ be its absent symbol-column pairs.

Fix a column $z$ and a subset $X\subseteq W_z$. For a position $(r,a)\in S$ the associated entry with an external column $y$ is $(a,r,y)$. For a pair $(t,a)\in T$ the associated entry with an external row $b$ is $(a,b,t)$. In the following tests, external columns assigned to different positions are distinct. We use at most one external row. Hence the tests depend only on the labels on the left.

1. Start with $S\setminus X$. Delete a position if it and some member of $X$ give two disjoint associated entries avoiding a matching of size $h-1$ in $E$. Call the remaining set $P_X$.
2. Keep as $Q_X$ the pairs in $T$ passing the same test against every member of $X$.
3. Form a bipartite graph on $P_X,Q_X$. Join $f\in P_X$ to $g\in Q_X$ if both of the following obstructions are absent.
   * The two associated entries of $f,g$ are disjoint from each other and from some matching of size $h-1$ in $E$.
   * For some $e\in X$, the three associated entries of $e,f,g$ are disjoint from one another and from some matching of size $h-2$ in $E$.

Write $(y,b)\in H_z$ when a full matching on the right omits columns $z,y$ and row $b$. Let $D$ and $J$ be the two projections of $H_z$. For each $(y,b)\in H_z$, every position of $W_y$ belongs to $P_X$ and every pair of $U_b$ belongs to $Q_X$. Moreover **every** vertex of $W_y$ is joined to every vertex of $U_b$. Any failed test would give $h+1$ disjoint entries on the left and across the partition, avoiding the $k$ entries of the witnessing matching on the right. This also explains why the test on $f,g$ alone is needed when $X$ is empty.

Consequently, for every integer $j\ge0$,

```math
\begin{aligned}
 \sum_{\substack{y\in D\\ \sum_{b:(y,b)\in H_z}u_b\ge j}} w_y
 &\le |\{f\in P_X\mid \deg(f)\ge j\}|,\\
 \sum_{\substack{b\in J\\ \sum_{y:(y,b)\in H_z}w_y\ge j}} u_b
 &\le |\{g\in Q_X\mid \deg(g)\ge j\}|.
\end{aligned}
```

Indeed, for any one $y$ all the indicated $U_b$ are disjoint and lie in the neighborhood of every member of $W_y$. Sum over $y$ using disjointness of the $W_y$. Interchanging the two sides of the graph gives the second inequality. At $j=0$ these are the two earlier bounds with the general weights.

These are necessary conditions on a counterexample. The [general near-transversal problem](https://github.com/1337isnot1337/solved-conjectures/issues/2443) remains open.
