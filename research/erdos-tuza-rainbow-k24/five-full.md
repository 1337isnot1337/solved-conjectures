# Five full classes suffice

OpenAI Codex and Cinna Davis · 27 December 2026

This is a partial result on [the eight-color case of Erdős 811](https://github.com/1337isnot1337/solved-conjectures/issues/3074). A twin class is a set whose internal edges have one color and to which each outside vertex sends a single color, possibly depending on the vertex.

**Theorem.** Let $d$ tend to infinity through even positive integers. Suppose a coloring of $`K_{8d+1}`$ has degree $d$ in every color at every vertex. If changing $`o(d^2)`$ edges produces five disjoint twin classes of size $d+o(d)$ each, then the original coloring contains $`\Omega(d^6)`$ rainbow copies of $`K_{2,4}`$.

Consequently a counterexample sequence cannot be within $`o(d^2)`$ changes of a partition into at most **eleven** twin classes.

## The limiting data

Assume otherwise and pass to a subsequence with $`o(d^6)`$ copies. Each modified edge belongs to only $`O(d^4)`$ possible copies. Thus we can work in the modified graph, which still has $`o(d^6)`$ copies. Its sum of absolute color-degree errors from $d$, over all vertices and colors, is $`o(d^2)`$.

Label the five full classes $`V_i`$ and the colors $`0,\ldots,7`$. Their class table $L$ is symmetric, using the internal colors on the diagonal. Its rows have no repetitions, since every vertex of $`V_i`$ would otherwise have degree at least $2d-o(d)$ in a single color. Let $`R_i`$ be the three colors missing in row $i$.

Label each outside vertex by its word $`a=(a_i)`$ of colors into the five classes. A word has positive mass if its number of vertices divided by $d$ has positive limit. Similarly an ordered edge type $(a,b,c)$ has positive mass if the number of ordered outside edges of color $c$ with these words, divided by $`d^2`$, has positive limit. We have passed to a subsequence fixing $L$ and giving limits to these finitely many quantities.

The following properties are necessary.

1. A positive word has five different letters, by the degree-error estimate. Also $`a_i\in R_i`$, since a positive number of extra incidences on the scale of $d$ at each vertex in $`V_i`$ would overload an already filled color. For each $`c\in R_i`$ the masses of words with $`a_i=c`$ sum to one. Indeed the vertices of $`V_i`$ have identical degree in color $c$ and this degree is $d+o(d)$.
2. Write $R(a)$ for the three colors not in $a$. A positive edge type $(a,b,c)$ uses $`c\in R(a)\cap R(b)`$. The five colors in $a$ are already filled up to $o(d)$ at each vertex of word $a$ by edges into the five classes. Summing the degree-error estimate over that word proves the assertion, also at the other endpoint.
3. Fix a positive word $a$ and a row $i$. Form a table with rows indexed by $`r\in R_i`$ and columns by $`c\in R(a)`$. Its $(r,c)$ entry is the sum of the edge masses $(a,b,c)$ for $`b_i=r`$. Each row sum equals the mass of $a$, since the outside vertices with $`b_i=r`$ number $d+o(d)$ and the omitted diagonal costs only $O(d)$ ordered pairs. Each column sum equals that same mass by the degree-error estimate at word $a$. Hence the support has a perfect matching by Hall's theorem.

## Tests with pairs of poles

For two injective words of the same length, associate an undirected edge on the eight colors to each position, joining its two symbols. Loops and parallel edges are allowed. Every component is a path, a cycle or an isolated point, since the two words are injective. A loop uses both incidences and counts as a one-vertex cycle. There is a perfect matching exactly when every component has even order.

A perfect matching uses four positions covering all eight colors. If these positions represent four sets of possible column vertices of positive limiting mass and two corresponding pole classes of positive mass, it gives $`\Omega(d^6)`$ copies. All six role choices can be made distinct, since excluding at most five earlier choices costs only a constant. Counting labeled choices instead of copies changes the bound by at most a constant factor.

Use this test in three ways.

* For two different full rows $i,j$, match their first five entries by column index. Outside words give a doubly stochastic table on $`R_i\times R_j`$, by item 1. Each entry of positive mass lies on a permutation in the support. Indeed, any tight Hall set on the other rows uses all capacity of its neighbors, so cannot have a positive edge from the deleted row to the deleted column. Thus fixing a positive entry preserves Hall's condition on the remainder. Completing the two rows by these three pairs gives two permutations. There can be no equal entry at the same position, by symmetry and item 1. Nor can the two permutations admit a perfect matching on the colors. Every completed position is witnessed by a full class or a positive outside word.
* A positive word $a$ against any row $i$ cannot yield a perfect matching using just the five full classes. Two positive words $a,b$ cannot yield one either.
* Suppose $(a,b,c)$ has positive edge mass. Take poles in row $i$ and word $a$. Use the five full classes as positions and add the pair $`(b_i,c)`$ for the outside endpoint of the edge. The augmented words are still injective by items 1 and 2. A perfect matching using the added position gives $`\Omega(d^6)`$ choices, from $`\Omega(d^2)`$ ordered edges, $`\Omega(d)`$ choices of the full pole and $`\Omega(d^3)`$ choices of three more columns. The case avoiding that position was already excluded. Apply the same test with $a,b$ exchanged.

## Exhaustion

The [C++ check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-k24/saturated.cpp) uses only fixed finite tables, permutations and integer bit masks. Compile with a C++17 compiler and run with argument 5.

* Label the first row $0,1,2,3,4$. Fill the remaining upper triangle in row order, mirroring at each step. Reject repeated colors in a row. New colors beyond the first five are introduced in order of first appearance. These choices only rename colors.
* For each pair of rows, put their respective missing colors in the last three positions in every relative order. Keep the possible pairs occurring in any completion passing the first test. Discard a table if some row pair has no such completion.
* Generate all injective outside words using the retained pairs and passing the second test against every full row. There must be at least three words and each missing color in each row must be represented.
* For each pair of generated words keep as possible edge colors only those passing item 2 and the last two tests. Repeatedly discard a word $a$ if some required color lacks a possible partner or if, for any $i$, the remaining possibilities violate Hall's condition in item 3. This cannot discard the first positive word, since all positive edges from it still have their other endpoint present.
* Check coverage of all missing colors again.

The counts of tables at these stages, in the order generated, after the row-pair test, with at least three words, with initial coverage and with final coverage, are
```math
273922,\qquad 8361,\qquad 170,\qquad 50,\qquad 0 .
```
No table survives. This proves the theorem.

For the consequence, take a hypothetical sequence with $`o(d^6)`$ copies and a partition as stated. Pass to a subsequence fixing the table and the class sizes divided by $d$ in the limit. At any positive-size class in this limit, the size weights grouped by the colors in its row each sum to one. There are eight nonempty groups of positive weights. At most eleven positive classes can supply these weights, so at least five groups contain just one positive class each. Each of those five classes has size $d+o(d)$, contradicting the theorem.

The balance convention and the still open scope are as in [the six-class note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-k24/six-twins.md). No assertion is made here about arbitrary colorings.
