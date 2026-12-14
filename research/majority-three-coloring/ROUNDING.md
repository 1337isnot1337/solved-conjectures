# Rounding up only at small odd outdegrees

**Theorem.** Every tournament has an equitable three-coloring in which each vertex of outdegree $d$ has at most $h(d)$ out-neighbors of its own color, where

```math
h(d)=
\begin{cases}
\lceil d/2\rceil & d\lt 59,
\\ \lfloor d/2\rfloor & d\ge 59.
\end{cases}
```

In particular, if every outdegree below 59 is even, there is an equitable majority three-coloring. This permits sinks. The unrestricted [tournament question](https://arxiv.org/pdf/1608.03040v1#page=7) asks for rounding **down** at every odd degree.

**Extension.** Let $S$ be a terminal set, meaning every vertex outside $S$ beats every member of $S$. Suppose $S$ already admits an equitable majority three-coloring and $|S|=3$ or $|S|\ge5$. Then the whole tournament admits one. In particular a terminal triple of either orientation suffices.

Indeed, apply the theorem to the tournament outside $S$. Within that tournament, twice each vertex's number of same-color wins exceeds its outdegree by at most one. Adding $S$ increases the outdegree by $|S|$ and the number of same-color wins by at most $\lceil |S|/3\rceil$. Since $|S|-2\lceil |S|/3\rceil\ge1$, the new inequality holds. No out-neighborhood in $S$ changes. Permute the outside colors to pair the largest outside classes with the smallest inside ones. Their sums differ by at most one. A triple itself can simply use three distinct colors.

## Proof of the theorem

We use the median order, independent permutations of triples, position inequalities and geometric tail in [the original note](README.md) by OpenAI Codex and Cinna Davis. Maximizing the failure probability separately at each vertex ignores that one end of each tournament edge must lose. We add a signed weight to each endpoint's probability. The two contributions cancel, while the individual upper bounds can improve.

### Order and failure probability

Append enough new vertices to reach a multiple of three of order at least 78. Each new vertex beats all original vertices and all previously appended vertices. Take an order of the original tournament maximizing the number of arcs toward earlier vertices and append the new vertices in the order just described. The enlarged order still maximizes that count. Removing the new vertices after coloring leaves the original out-neighborhoods unchanged. The original vertices consist of whole triples followed by at most one partial triple, so distinct colors on every triple give an equitable coloring on the original vertices.

Number the consecutive triples from $i=0$. Within each transitive triple give its vertices ranks $0,1,2$ in increasing order of internal outdegree $c$. Within a cyclic triple assign distinct ranks arbitrarily. These ranks are labels for the weights and need not agree with the order. Independently assign a uniform permutation of the three colors in each triple.

For a vertex of triple $i$, let $a,b,f$ count other triples containing respectively one, two and three of its out-neighbors. Let $e$ count wins in earlier triples, and $w$ wins among the $p$ predecessors in the same triple. Moving the vertex to the front cannot increase the backward arc count. Thus $2(e+w)\ge3i+p$. Since $2w-p\le c$ and $e\le\min(d-c,i+b+2f)$, we obtain

```math
d=a+2b+3f+c,\qquad 3i\le 2d-c,\qquad i\le2b+4f+c.
```

Conditional on the vertex's color, its number $X$ of same-color wins has generating polynomial

```math
z^f(2+z)^a(1+2z)^b/3^{a+b}.
```

The probability $p_0$ of $X\gt h(d)$ is therefore the sum of the top $\max(0,a+b+f-h(d))$ coefficients of $(2+z)^a(1+2z)^b$, divided by $3^{a+b}$.

### Canceling weights

Set $K=26$ and $L=200000000$. Number the first $3K$ vertices by $u=3i+r$ using their triple and rank. For each pair in distinct triples among these vertices, assign the symmetric integer weight $W_{uv}$ given in [rounding-weights.txt](rounding-weights.txt). Read the entries in lexicographic order of $(u,v)$ with $u\lt v$, skipping pairs within a triple and ignoring line breaks. All other weights are zero. Put $C_u=\sum_v W_{uv}$.

Add to each vertex's failure probability

```math
\frac{2\sum_{v:\,u\to v}W_{uv}-C_u}{L}.
```

The numerator contributes $+W_{uv}$ at the winner of each pair and $-W_{uv}$ at the loser. Thus the sum of the adjusted quantities is still the expected number of failures.

The checker verifies two order properties of each row. Within any target triple the weights are nonincreasing by target rank. At each fixed target rank they are nonincreasing by target triple index, omitting the row's own triple. Let $P_r(k)$ be twice the sum of the first $k$ weights in target column $r$, extending by zeros.

For an upper bound on the weight won, put the wins of each target triple at its lowest numbered ranks. This uses $a+b+f$ entries of column zero, $b+f$ of column one and $f$ of column two. Each column sum is bounded by its prefix of the corresponding length. The adjusted quantity in units of $1/L$ is therefore at most

```math
\lceil Lp_0\rceil+P_0(a+b+f)+P_1(b+f)+P_2(f)-C_u.
```

The adjustment alone in these units is also at most $C_u$, since all weights are nonnegative.

### Finite certificate and tail

Run `python3 check_rounding.py` with [the table](rounding-weights.txt) beside [the script](check_rounding.py). The table was found by linear programming with variables for row and triple maxima, adding violated row constraints and rounding the resulting weights. Verification uses only integers and rational arithmetic and requires no optimizer.

The checker considers every $a,b,f,c$ with $d\lt260$ and the possible indices $i\lt160$ allowed by the two position inequalities. Its variable `reach` is the largest such index. The probabilities are rounded **up** in units of $1/L$.

* For $i\lt K$ and $d\lt90$ it uses the prefix bound. For $90\le d\lt260$ it adds the whole row sum $C_u$ to the maximum compatible rounded probability. The latter maximum starts at zero, so $C_u$ is allowed even if $d\ge260$.
* For $K\le i\lt160$ all weights vanish. Suffix maxima over `reach` include each case at every valid index.
* Each triple takes the larger sum for internal outdegrees $(0,1,2)$ and $(1,1,1)$ in rank order. These upper bounds are nonnegative, so including absent triples causes no problem.

The resulting finite upper bound is $199913550/200000000$. We still need the unadjusted probabilities for degrees at least 260 in the first 160 triples and all probabilities for the later triples.

A triple with $s$ out-neighbors contributes a factor at most $1+s/3\le(4/3)^s$ to $\mathbb E[2^X]$. Markov's inequality gives $\Pr(X\gt h(d))\le(8/9)^{d/2}$. In every later triple, $d\ge3i/2$ and $(8/9)^3\lt(11/12)^4$. Hence the omitted sum is at most

```math
480(8/9)^{130}+36(11/12)^{160}\lt\frac{1399}{10000000}.
```

The total is below $0.9998$. The number of failures is a nonnegative integer, so some choice has none. This proves the theorem.
