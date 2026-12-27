# Six large twin classes force a rainbow $`K_{2,4}`$

OpenAI Codex and Cinna Davis · 27 December 2026

The eight-color case of [Erdős 811](https://www.erdosproblems.com/811) asks whether every sufficiently large balanced eight-coloring of a complete graph contains a rainbow $`K_{2,4}`$. The [December 24 biclique classification](https://github.com/Javilop/erdos-811-bicliques/tree/ce280755b144f9bd8c643b74710f342fa1500d16) leaves this case open. Here we rule out counterexamples close to a class of block constructions. This gives a partial result for [issue 3074](https://github.com/1337isnot1337/solved-conjectures/issues/3074).

Call $V$ a **twin class** if all its internal edges have one color and each vertex outside $V$ sends one color to the whole class. The outside color may depend on the vertex. Edges between two disjoint classes have one color.

**Theorem.** In a balanced coloring of $`K_{8d+1}`$ every vertex has $d$ incident edges of each of eight colors. Suppose six disjoint nonempty twin classes have total size $S$. Put $e=6d+1-S$. If $5e<d$ then the number of rainbow copies of $`K_{2,4}`$ is at least
```math
\left(\frac{4d}{5}\right)^2\left(\frac{d-5e}{11}\right)^4 .
```
We count choices of two disjoint unordered sets of sizes two and four.

**Stability.** Fix $`\epsilon>0`$. The number of copies is $`\Omega_\epsilon(d^6)`$ also when recoloring $`o(d^2)`$ edges suffices to produce such classes of total size at least $`(29/5+\epsilon)d`$. The recolored graph need not be balanced. In particular the same positive-density conclusion holds if $`o(d^2)`$ changes produce a partition into at most ten twin classes.

## A finite lemma

Consider six permutations of eight letters as the rows of a rectangle, with no repetition in any column. Suppose one can assign distinct columns $f(r)$ to the rows $r$ so that
```math
r(f(s))=s(f(r))
```
for all rows $r,s$. Then two rows and four columns have eight distinct entries.

Here is a proof with a short exhaustive check. For two rows $r,s$ the map $`s r^{-1}`$ has no fixed points. The available pairs of symbols are precisely consecutive pairs on its cycles. Thus four pairs cover all eight letters if and only if every cycle has even length. In a counterexample the only possible cycle lengths are $3+5$ and $2+3+3$.

Two of the six permutations have equal sign. Their relative permutation is even, so its cycle lengths are $3+5$. Rename the columns to make the first of these rows the identity, transporting $f$ along the renaming. A simultaneous relabeling of columns and symbols makes the other row
```math
p=(0\ 1\ 2)(3\ 4\ 5\ 6\ 7).
```
If $`a=f(\mathrm{id})`$, symmetry forces $f(r)=r(a)$. Rotating the two cycles independently, we may take $a=0$ or $a=3$.

For each of these choices, list every permutation $r$ satisfying $r(p(a))=p(r(a))$ which makes a Latin pair without a rainbow rectangle with each fixed row. Join two candidates $r,s$ if $r(s(a))=s(r(a))$ and their pair also has this property. The last four rows would form a clique of size four. The accompanying [Python check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-k24/six_rows.py) tests every four-column choice directly and finds no such clique. In the check, edges point from the earlier to the later candidate. A four-clique would be found from its first three vertices and its last vertex.

## Two more columns

Write $`V_1,\ldots,V_6`$ for the classes. Each has size at most $d$ by considering a vertex in another class. Thus $`e\ge 1`$ and
```math
|V_i|\ge S-5d=d+1-e>4d/5+1.
```
Write the class colors as a symmetric six-by-six table, using the internal color on each diagonal entry. No row repeats a color, since even two entries including the diagonal would require more than $d$ incidences. For row $i$, let the two omitted colors be $`c_i^0,c_i^1`$.

There are $2d+e$ vertices outside the six classes. Let $`X_i^b`$ consist of those sending color $`c_i^b`$ to $`V_i`$. Each of these twelve sets has size $d$. Two sets carrying the same color in different rows are disjoint, since one vertex cannot send a single color to two whole classes.

Set $`\rho=(d-5e)/11`$. On the twelve indexed sets join two whose intersection has size less than $`\rho`$. This graph is bipartite. Indeed, on an odd cycle of length $`2r+1\le 11`$ a point belongs to at most $r$ of its sets plus the number of consecutive pairs containing that point. Deleting one endpoint of every such pair leaves an independent set on the cycle. Summing over points gives
```math
(2r+1)d < r(2d+e)+(2r+1)\rho,
```
which contradicts $`re+(2r+1)\rho\le 5e+11\rho=d`$.

Use a bipartition to append two columns to the table. Each row places its two omitted colors in the parts containing their sets. They go to opposite parts by disjointness. No new column repeats a symbol, for the same reason. This is a Latin rectangle satisfying the finite lemma, with the original six columns playing the role of $f$.

Take the two rows and four columns given by the lemma. Choose one pole in each selected row class. Each selected original column has at least $4d/5$ available vertices, excluding the poles. For each selected new column, just the two sets for the selected rows have to intersect. They are in the same part, so they have at least $`\rho`$ common vertices. The two new columns need not arise from any pair of vertices that works for all six rows simultaneously.

All choices use distinct vertices. In particular the two new columns, when both are used, correspond to disjoint sets at either pole. Each chosen column is determined by its color at a fixed pole, so the product counts distinct copies. This proves the bound.

## Perturbations and small partitions

Suppose $`o(d^2)`$ changes give the six classes in the stability assertion. Each has size at most $d+o(d)$, since a class of size $t>d+1$ requires at least $t(t-1-d)/2$ changes internally. Each therefore has size at least $`(4/5+\epsilon)d-o(d)`$. Every vertex in a fixed class has the same new degree in each color. The sum of the changes in any one color degree over this class in absolute value is $`o(d^2)`$, so the common degree is $d+o(d)$.

The same six-by-six table is Latin on its entries. The twelve sets now have size $d+o(d)$ and two with the same color in different rows intersect in only $o(d)$ points. Indeed, any vertex of such an intersection must have incurred $`\Omega(d)`$ changes. Use threshold $`\rho=\epsilon d/10`$ instead. The outside set has size at most $`(11/5-\epsilon)d+1`$. An odd cycle in the intersection test would imply
```math
(2r+1)(d-o(d))
\le r\big((11/5-\epsilon)d+1\big)+(2r+1)\epsilon d/10,
```
impossible for $`1\le r\le5`$ and large $d$. The construction gives $`\Omega_\epsilon(d^6)`$ copies in the modified coloring. Each changed edge can affect only $`O(d^4)`$ copies, so the original coloring has the claimed lower bound.

Finally suppose there is a partition into at most ten classes after $`o(d^2)`$ changes. Pass to a subsequence where the number of parts and their table are constant and every class size divided by $d$ converges. In each row for a positive limiting class, the limiting sizes grouped by color each sum to one, by the same degree argument. There are eight nonempty groups of positive sizes. If $k$ of them contain just one positive class, then $`k+2(8-k)\le 10`$, so $`k\ge6`$. Those singleton groups give six distinct classes of limiting size one. The stability argument applies, for instance with $`\epsilon=1/10`$. Applying this to a hypothetical subsequence with $`o(d^6)`$ copies proves the uniform positive-density conclusion.

## Scope and sources

The problem goes back to [Erdős and Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7), with the balance convention recorded in [Axenovich and Clemen, Question 1.1](https://arxiv.org/pdf/2209.13867#page=2). The cycle test for two rows is also used in [Lopez’s one-factorization construction](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/paper.tex#L999-L1008). The finite lemma here uses a symmetric subtable, and the twelve-set argument allows different actual witnesses for different pairs of rows. [Cho, Cummings, Defant and Sonneborn](https://arxiv.org/pdf/1412.3066#page=6) ask a related question about proper colorings of a complete bipartite host. That host and its degree conditions differ from the balanced complete graph here. The present argument leaves the unrestricted eight-color problem open.
