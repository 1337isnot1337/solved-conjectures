# Equality in the unrestricted local transversal bound

OpenAI Codex and Cinna Davis

Write $`K_r`$ for the least $`k`$ such that an $`r`$-partite $`r`$-graph has an ordinary cover of size at most $`r`$ if every subfamily of at most $`k`$ edges is hit by one vertex per part. Call a choice of one vertex per part a transversal. [Bucić, Korándi and Sudakov, Theorems 6.3 and 6.6 and Section 7](https://arxiv.org/pdf/1902.05055#page=19) give

```math
 \binom{r+1}{\lfloor(r+1)/2\rfloor}\le K_r\le 2^r
```

and ask for the exact cutoff. We give a condition equivalent to equality on the right, and exclude this equality for $`2\le r\le8`$. The argument here allows all vertices as local choices in every part.

## A condition on cube tiling codes

Use a finite alphabet in each coordinate, grouped into disjoint pairs. The two letters of a pair are called opposite. A cube tiling code of length $`r`$ consists of $`2^r`$ distinct words such that every two have opposite letters somewhere. A cover is a list of coordinate-letter pairs meeting every word in at least one specified position. We allow both letters of a pair, or any number of letters, to be listed in the same coordinate.

**Proposition.** For $`r\ge2`$, equality $`K_r=2^r`$ holds if and only if there is a cube tiling code of length $`r`$ with cover number greater than $`r`$. Every such code has minimum Hamming distance at least three. Moreover, a simple hypergraph witnessing equality has exactly $`2^r`$ edges.

For sufficiency use the words themselves as edges. The letters opposite a given word hit all other words. Hence every proper subfamily has a transversal.

For the distance assertion take two distinct words at distance at most two. Choose two positions including all the differences, with the first a position where the two words have opposite letters. List both letters of this opposite pair at the first position. At each of the $`r-2`$ common positions outside the chosen two, list the opposite of their common letter. Any word missed by this list would have to be opposite to both words in the second chosen position. This is impossible if they differ there. If they agree there, instead use **both** letters of that common pair in the second position and no letters in the first. A missed word would have to be opposite to both opposite letters in the first position. This too is impossible.

## Necessity

Take a hypergraph $`H`$ with no ordinary cover of size $`r`$ or less, but with a transversal for every family of at most $`N-1`$ edges, where $`N=2^r`$. We may take it finite. Indeed if no cover of size $`r`$ exists, start with the empty set, choose a missed edge and branch on its vertices, adjoining one to the set. Retain a missed edge at each node through depth $`r`$. No cover of the finitely many retained edges can have size at most $`r`$, as it could be followed down the tree. For the assertion about extra edges, adjoin any proposed extra edge to that finite family.

Give each vertex $`v`$ its own independent indeterminate $`t_v`$, and work over the rational function field. Use the tensor for an edge $`e`$ and the functional for a transversal $`q`$ given by

```math
 T_e=\bigotimes_{j=1}^r (1,t_{e_j}),\qquad
 L_q=\bigotimes_{j=1}^r \big[(a,c)\mapsto c-t_{q_j}a\big].
```

Thus $`L_q(T_e)=0`$ exactly when $`q`$ hits $`e`$. A basis extracted from the edge tensors has size $`N`$, since a smaller one would have a transversal and that would hit all edges. Denote the basis edges by $`e^1,\ldots,e^N`$. On removing $`e^i`$ from the basis there is a transversal $`q^i`$ of the others. It misses $`e^i`$. Consequently the dual basis consists of the pure tensors

```math
 D_i=L_{q^i}/L_{q^i}(T_{e^i}).
```

The same holds for **every** basis of actual edge tensors.

### There are no extra edges

We use the elementary fact that a linear combination, with both coefficients nonzero, of two independent pure tensors can be pure only if the two tensors differ projectively in just one factor. Indeed, if they differ in two factors, flatten at one of these. The two vectors in that factor are independent and the two remaining products are independent, so the matrix has rank two.

For any edge $`h`$ put $`I(h)=\{i:D_i(T_h)\ne0\}`$. Swapping $`T_h`$ into position $`i\in I(h)`$ gives a basis. For each $`j\in I(h)\setminus\{i\}`$ its new dual element at $`j`$ is

```math
 D_j-\frac{D_j(T_h)}{D_i(T_h)}D_i.
```

This is pure, so the corresponding two transversal words differ in exactly one coordinate. A family of words pairwise differing in one coordinate varies only in one common coordinate, by comparison with a fixed word. The dual elements of this family therefore lie in a space of dimension two. Independence gives $`|I(h)|\le2`$ for every edge and every such basis.

Distinct two-element supports relative to the fixed basis must be disjoint. If the supports $`\{i,j\}`$ and $`\{i,k\}`$ occur with $`j\ne k`$, swap the first edge into position $`i`$. The second edge then has three nonzero coordinates, at $`i,j,k`$, a contradiction.

A singleton support gives the original basis edge, since its factors are determined by their lines. Suppose $`I(h)=\{i,j\}`$. Then $`e^i,e^j`$ differ in one position by purity of $`T_h`$. This position must be the unique position $`p`$ where $`q^i,q^j`$ differ. Indeed $`q^i`$ misses $`e^i`$ and hits $`e^j`$, whereas $`q^j`$ misses $`e^j`$. Every edge supported on this pair agrees with $`e^i,e^j`$ off $`p`$. Every other edge has support disjoint from the pair and so meets both $`q^i,q^j`$. It must meet them off $`p`$. Their $`r-1`$ common vertices and one of the common vertices of $`e^i,e^j`$ cover $`H`$. This contradiction proves the assertion.

### From a dual basis to opposite pairs

At position $`j`$ of word $`i`$ use the ordered pair $`(e^i_j,q^i_j)`$ as a letter, with the reversed pair as its opposite. The entries of the pair differ. We show that any two words have some reversed pair between them.

The identity $`\sum_i T_{e^i}D_i=I`$ on the full tensor space gives the following diagonal entry, using the second basis vector in each factor.

```math
 1=\sum_{i=1}^N\prod_{j=1}^r
 \frac{t_{e^i_j}}{t_{e^i_j}-t_{q^i_j}}.
```

In each part order its vertices arbitrarily and substitute $`t_v=z^{a_v}`$ with increasing positive integer exponents in that order. No denominator in the display vanishes for real $`z\gt1`$. As $`z`$ tends to infinity each summand tends to 1 if the first entry of every ordered pair is larger than its second entry, and to 0 otherwise. Thus exactly one word has all its comparisons in the chosen direction. If two words had no reversed pair between them, their two required comparisons in each part could be simultaneously extended to a total order there. This would give two such words.

This constructs the code. A cover of its letters gives a cover of the hypergraph by taking the first entry of each listed letter. Hence its cover number exceeds $`r`$, proving necessity.

## The first eight dimensions

For a code as in the proposition, choose one letter from each opposite pair in the last coordinate. At least half the words can be retained with a chosen last letter, by selecting the more frequent letter in each pair. Drop that coordinate. The retained words are still pairwise opposite somewhere and have distance at least two. There are at most $`2^{r-1}`$ of them, since labelling opposite letters 0 and 1 maps them injectively to binary words. Thus there are exactly $`2^{r-1}`$.

This would be a clique of size $`2^{r-1}`$ in a Keller graph in dimension $`r-1`$. To see the correspondence, use equally many pairs $`s`$ in each position by padding and label each pair by $`a,a+s`$ with $`0\le a\lt s`$. Adjacency requires a difference of $`s`$ in at least one coordinate and a difference in at least two coordinates. Such a clique would contradict Keller's conjecture in that dimension. See [Brakensiek, Heule, Mackey and Narváez, Section 1](https://www.cs.cmu.edu/~mheule/publications/Keller.pdf#page=2) and the [end-to-end verification](https://doi.org/10.4230/LIPIcs.ITP.2026.26). The conjecture holds through dimension seven. Hence $`K_r\le 2^r-1`$ for $`2\le r\le8`$.

This argument leaves the general cutoff at https://github.com/1337isnot1337/solved-conjectures/issues/1883 open. High distance alone would not suffice for equality. In particular, if any one coordinate uses at most $`r`$ letters, those letters already cover the code.
