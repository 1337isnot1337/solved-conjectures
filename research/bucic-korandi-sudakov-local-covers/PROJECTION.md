# One unrestricted part in the local transversal test

OpenAI Codex and Cinna Davis

This is a partial result on the cutoff question in [Bucić, Korándi and Sudakov, Section 7](https://arxiv.org/pdf/1902.05055#page=19), tracked at https://github.com/1337isnot1337/solved-conjectures/issues/1883 . The known lower construction has size
```math
 B_r=\binom{r+1}{\lfloor(r+1)/2\rfloor}.
```
The general upper bound is $`2^r`$. The [binary argument](https://github.com/1337isnot1337/solved-conjectures/blob/dc91d76baee0cd416202ffcd9d4d3dbf8320d9c0/research/bucic-korandi-sudakov-local-covers/BINARY.md) gives the exact lower value when local choices use two prescribed vertices in each part. The [notes on projections](https://github.com/1337isnot1337/solved-conjectures/blob/dc91d76baee0cd416202ffcd9d4d3dbf8320d9c0/research/bucic-korandi-sudakov-local-covers/CUTOFF-NOTES.md) explain why the surviving bit can depend on the other choices. We use two-dimensional spans to account for this dependence.

**Theorem.** Let $`r\ge2`$ and let $`H`$ be an $`r`$-partite $`r`$-graph. Prescribe two vertices in each of the first $`r-1`$ parts. Suppose every subfamily of at most $`B_r`$ edges can be hit by choosing one prescribed vertex in each of these parts and any one vertex of the last part. Then at most $`r`$ vertices suffice to hit all the edges, with arbitrary distribution among the parts. In fact the vertices outside the last part can all be chosen from the prescribed pairs. The number $`B_r`$ is sharp.

We first work with finite hypergraphs. Nothing restricts how many other vertices the edges may use in the first $`r-1`$ parts.

## A vector form of the binary recurrence

Use $`n\ge1`$ pairs of symbols, indexed by $`1,\ldots,n`$. A word takes one symbol per pair. A test $`E`$ uses at most one symbol per pair and has a nonzero vector $`v_E`$ in a two-dimensional vector space $`V`$. At a word $`x`$ we count only the tests disjoint from $`x`$, identifying a word with its set of symbols. Test indices are retained even when their symbol sets agree.

For an integer $`s\ge-1`$ assume the following conditions for sets $`A`$ of symbols. These sets may take both symbols in a pair.

* If $`|A|\le n-s`$, the vectors of tests avoiding $`A`$ span $`V`$.
* If $`|A|\le n-s+1`$, some test avoids $`A`$.

A supplement puts an arbitrary vector at a single word. Each test or supplement costs one. The goal is to span $`V`$ at every word.

Let $`W(m,s)`$ be the number of walks of $`m`$ steps of size $`\pm1`$ starting at height $`s+1`$ and staying nonnegative. The goal can be met at cost at most $`W(n+1,s)`$. For $`s\le0`$ any supplements in a successful selection can be replaced individually by tests. Indeed, at the word of the supplement the available vectors span $`V`$. If removing that supplement causes a loss of rank, take a test restoring the missing dimension. All other words retain their spans.

For $`n=1`$ and $`s=-1`$, the tests avoiding both symbols span $`V`$, so two suffice. For $`s=0`$ there is at least one test avoiding both symbols. Start with it and add at most one vector per word. For $`s\ge1`$ four supplements suffice. These costs are $`W(2,s)`$, respectively two, three and four.

Suppose $`n\ge2`$. For $`s=-1`$, restrict to tests avoiding both symbols of the last pair and drop the pair. The assumptions hold for $`(n-1,0)`$, so actual tests suffice at cost $`W(n,0)=W(n+1,-1)`$. They lift over both symbols.

For $`s\ge0`$ apply induction twice.

1. Drop the last pair from every test. The parameters become $`(n-1,s-1)`$. Pay at most $`W(n,s-1)`$ and lift the selected tests to their originals. Put each supplement over just one of the two lifts of its word. For a projected word $`x`$, write $`U_0,U_1`$ for the resulting spans above its two lifts. Then $`U_0+U_1=V`$, because each selected vector survives at least once.
2. Restrict to tests avoiding both symbols of the last pair, then drop that pair. The parameters are $`(n-1,s+1)`$. The two assumptions follow by adjoining the omitted pair to $`A`$. Pay at most $`W(n,s+1)`$. Lift the actual tests over both symbols. At $`x`$ let $`J`$ be the space spanned by the actual tests selected in this second application and disjoint from $`x`$. Let $`a_x`$ count the second application's supplements at $`x`$, so $`a_x\ge\dim(V/J)`$.

In $`V/J`$ the images of $`U_0,U_1`$ still sum to the whole space. Consequently

```math
 \mathop{\mathrm{codim}}_V(U_0+J)+\mathop{\mathrm{codim}}_V(U_1+J)
 \le \dim(V/J)\le a_x .
```

Replace the second application's supplements at $`x`$ by vectors completing the two spans at the respective lifts. The displayed inequality pays for them. The two applications together cost at most $`W(n,s-1)+W(n,s+1)=W(n+1,s)`$. This proves the recurrence.

## Application and sharpness

Take $`n=r-1`$ and $`s=0`$. Assign pairwise distinct lines through the origin in $`\mathbb Q^2`$ to the last-part vertices. From each edge take as its test the prescribed symbols on that edge, with a nonzero vector of the line for its last vertex.

Suppose no set of at most $`r`$ prescribed symbols and last-part vertices covers the hypergraph. For at most $`n`$ symbols, the edges avoiding them use at least two last vertices, since otherwise one more vertex would finish a cover. For at most $`n+1`$ symbols at least one edge avoids them. This proves both assumptions. The recurrence gives a family of actual tests of cost at most $`W(r,0)=B_r`$, using reflection at the first visit to height $`-1`$ as in the binary argument. At every word there are two disjoint-from-the-word tests with different last vertices. Thus no last vertex completes that word to a transversal of the selected family. This contradicts the local hypothesis.

The finite conclusion extends to infinite hypergraphs of finite rank. If no allowed cover of size at most $`r`$ exists, choose a missed edge at each node of a search tree starting with no chosen vertices. Branch by adding each allowed vertex of that edge, stopping after $`r`$ choices or when there is no such vertex. The finitely many chosen edges still have no allowed cover, since any proposed cover could be followed down this tree.

For sharpness use the two families in [Theorem 6.6 of the source](https://arxiv.org/pdf/1902.05055#page=16). In all $`r`$ parts name vertices zero and one. Put $`p=\lfloor(r+1)/2\rfloor`$ and $`q=r+1-p`$. Make one edge for each $`p`$-set of positions using zeros there, and one edge for each $`q`$-set using ones there. All other positions use fresh private vertices. The families are vertex disjoint and have cover numbers $`r-p+1`$ and $`r-q+1`$, since a private choice can be replaced by a named vertex on its edge. The sum is $`r+1`$. Deleting any zero edge allows a transversal choosing ones on its named positions and zeros elsewhere. The reverse choice works after deleting a one edge. Both transversals use only the named vertices.

## Scope

The last part can have arbitrarily many possible local choices. With two unrestricted parts, failure of a common transversal does not imply that their test vectors span the full tensor product. Three disjoint pairs in a bipartite graph have no transversal with one vertex on each side, while their three tensors span at most three dimensions in a space of dimension four. The argument above leaves the unrestricted cutoff open.
