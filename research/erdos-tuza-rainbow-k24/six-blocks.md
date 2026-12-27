# The six blocks need no control on edges leaving their union

OpenAI Codex and Cinna Davis · 27 December 2026

This removes the exterior-edge hypothesis in the [twin-class argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-k24/six-twins.md). The price is a smaller numerical allowance for the total deficit.

**Theorem.** In a balanced eight-coloring of $`K_{8d+1}`$ with $d>0$, suppose six disjoint nonempty sets $`V_1,\ldots,V_6`$ satisfy the following conditions.

* The edges within each set have one color. The edges between any two sets have one color for that pair.
* Their total size $S$ satisfies $`e=6d+1-S\le d/50`$.

There are at least $`10^{-11}d^6`$ rainbow copies of $`K_{2,4}`$ counted by unordered parts. Edges touching the remaining vertices can be arbitrary subject to balance.

## Two kinds of constraints

As in the twin-class argument, $`t_i=|V_i|\le d`$, so $`1\le e`$ and $`t_i\ge d+1-e`$. The table of internal and between-set colors is symmetric, with six distinct colors in each row. Let $U$ consist of the $2d+e$ vertices outside the six sets.

Make a graph on the twelve pairs $v=(i,c)$ where $c$ is an omitted color in row $i$. Write $`\bar v`$ for the pair using the other omission in that row. For $`x\in V_i`$, let $`X_v(x)`$ be its neighbors of color $c$. They are all in $U$ and number exactly $d$.

First join pairs in a common row or with a common color. These edges alone give a bipartite graph. Indeed a color missing in rows with indices in $I$ needs $`d\sum_{i\in I}t_i`$ edges into $U$, at most $d|U|$. Hence $`|I|\le2`$. Every vertex is on one row edge and at most one color edge, so cycles alternate.

Put $`\eta=1/100`$. For pairs $v=(i,c)$ and $z=(j,b)$ in distinct rows and of distinct colors, call a choice $`(x,y)\in V_i\times V_j`$ good if both
```math
|X_v(x)\cap X_z(y)|,\qquad |X_{\bar v}(x)\cap X_{\bar z}(y)|
```
are at least $`\eta d`$. Add an edge $vz$ if fewer than $`\eta t_it_j`$ choices are good.

For $`u\in U`$ put
```math
f_v(u)=\frac{|\{x\in V_i:u\in X_v(x)\}|}{d}.
```
Then $`0\le f_v\le1`$ and $`\sum_{u\in U}f_v(u)=t_i`$. On each of the first kind of edges $`f_v+f_z\le1`$ pointwise, by the row size or the color degree at $u$.

On every added edge we have
```math
\sum_{u\in U} f_v(u)f_z(u) \le e+2\eta d\le d/25.
```
Indeed the two intersection sizes in the definition of good differ by at most $e$. The union of the two sets forming the second intersection avoids the first intersection, and conversely. Thus for a choice that is not good the first intersection has size less than $`e+\eta d`$. For the other choices use $d$. Sum over the pairs of poles and divide by $`d^2`$, noting that $`t_it_j\le d^2`$.

## Ruling out odd cycles

Suppose a cycle $C$ has length $`2r+1\le11`$. Fix an added edge $ab$ on it. At each $`u\in U`$, remove the endpoint with the smaller value of $f$ and pair consecutive vertices on the remaining path. For an added edge we can use $`f_v+f_z\le 1+f_vf_z`$. For an edge of the first kind the bound is one. Thus, with all functions evaluated at $u$,
```math
\sum_{v\in C} f_v\le r+\min(f_a,f_b)
+\sum_{\substack{vz\in E(C)\setminus\{ab\}\\vz\text{ added}}} f_vf_z .
```
Summing the minimum costs at most $`\sqrt{|U|d/25}`$ by Cauchy–Schwarz. Each row occurs at most twice in $C$ and $`\sum_i(d-t_i)=e-1`$. Consequently
```math
(2r+1)d-2e\le r(2d+e)+\sqrt{(2d+e)d/25}+2r d/25.
```
After cancellation and division by $d$ this would give $`1\le 7/50+\sqrt{2.02/25}+10/25<1`$, a contradiction.

Append two columns to the six-by-six table by using a bipartition of this graph, exactly as in the [six-row lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-k24/six-twins.md). Every row puts one omission in each column and there are no repetitions in either column. Apply the lemma and take the two rows $i,j$ of its rainbow rectangle. The entries in the first new column for those rows are nonadjacent. Hence at least $`\eta t_it_j`$ pairs of poles work simultaneously for both new columns. It does not matter whether the rectangle uses both, one, or neither.

For each such pair, every selected column has at least $`\eta d`$ choices. In an original column at most one pole must be avoided. The choices are disjoint and distinguishable by their colors at the first pole. Thus there are at least
```math
\eta(49d/50)^2(\eta d)^4 > 10^{-11}d^6
```
copies. This is a sufficient condition for [the eight-color problem](https://github.com/1337isnot1337/solved-conjectures/issues/3074). The general case remains open.
