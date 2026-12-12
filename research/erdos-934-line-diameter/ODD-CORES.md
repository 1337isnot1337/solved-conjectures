# All four quotients at odd girth at least seven

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7648655771) · [Quotient reduction](ODD-QUOTIENT.md) · [Checks](check_odd_cores.py)

**Theorem.** Let $`G`$ be a finite connected simple graph with an edge, no triangles or 5-cycles, and line graph diameter at most three. Form $`H`$ by identifying vertices of $`G`$ between which there is no walk of length five. Then $`H`$ is one of

* a single edge,
* the 7-cycle,
* the 12-cycle with the three opposite chords between even positions, denoted by $`B`$,
* the odd graph $`O_4=KG(7,3)`$ on triples of a seven-element set, with adjacency given by disjointness.

All four occur. Each embeds into $`O_4`$. In particular, **every such $`G`$ admits a homomorphism to $`O_4`$**, or equivalently an assignment of three out of seven colors to each vertex with adjacent sets disjoint. No minimum degree or restriction on 4-cycles is required.

The proof below is independent of computation. The [quotient reduction](ODD-QUOTIENT.md) proves that $`H`$ is simple, has girth at least six and line graph diameter at most three, and has a walk of length five between every two distinct vertices. It gives the bipartite case, the case of minimum degree two, and the regular case using the [regular classification](GIRTH-SIX.md). Every two-edge path with distinct ends in a nonbipartite quotient belongs to a 7-cycle. We prove that **minimum degree at least three forces regularity** in such a quotient.

## An obstruction on eleven vertices

Work in $`H`$. Write $`S_x`$ for the vertices reached in exactly two steps from $`x`$. Recall three rules.

1. $`S_x`$ is independent and includes $`x`$. A three-step walk from $`x`$ to $`y`$ excludes $`y`$ from $`S_x`$.
2. For each edge $`xy`$ the sets $`S_x,S_y`$ are disjoint and their union meets every edge.
3. If $`i\in S_x`$, there is a vertex $`w`$ adjacent to both $`x,i`$. Thus $`S_w`$ is disjoint from both rows and, together with either one, meets every edge.

These follow from the absence of short odd closed walks and the line diameter, as in the quotient reduction.

**Lemma.** There cannot be a 7-cycle labeled $`0,1,\ldots,6`$ in cyclic order, a vertex $`h`$ and three further vertices $`p,q,r`$, all eleven distinct, with paths

```math
 0\,p\,h,\qquad 2\,q\,h,\qquad 4\,r\,h .
```

**Proof.** Compare edges $`56`$ and $`2q`$. Neither $`5`$ nor $`6`$ belongs to $`S_2`$, so exactly one belongs to $`S_q`$. Reflecting the cycle by $`i\mapsto4-i`$ modulo seven and interchanging $`p,r`$ if needed, take $`5\in S_q`$. Comparing $`01`$ with $`4r`$ forces $`1\in S_r`$ since the other three pairs have three-step walks. Similarly $`34`$ against $`0p`$ forces $`3\in S_p`$. On the eleven displayed vertices we therefore have

```math
 S_3=S_r=\{1,3,5,p,q,r\},\qquad S_6=\{1,4,6,p\}.
```

Indeed the indicated memberships follow from the paths and comparisons, and the exclusions from three-step walks and $`6\notin S_q`$.

Here is the useful consequence of $`S_6`$. Whenever $`6\in P=S_x`$, take a common neighbor $`w`$ of $`x,6`$ and put $`R=S_w`$. The row $`S_6`$ misses the whole path

```math
 3,\ 2,\ q,\ h,\ r .
```

So $`R`$ meets every edge of this path, and by independence it contains exactly one of its two color classes on the path.

We claim that any row $`P=S_x`$ containing just one of $`3,r`$ must contain $`5`$. Suppose it contains $`3`$ but neither $`r`$ nor $`5`$. It misses $`4`$ by independence.

* It misses $`6`$. Otherwise the preceding row $`R`$ misses $`3`$, so it misses $`r`$ as well. Since $`4\in S_6`$ it also misses $`4`$, and $`P\cup R`$ misses the edge $`4r`$.
* It misses $`1`$. Otherwise use a common neighbor of $`x,1`$. Its row misses $`6,r`$ since both are in $`S_1`$. To cover $`56,4r`$ together with $`P`$ it would have to contain both $`5,4`$.

Now take a common neighbor of $`x,3`$, with row $`Q`$. Then $`2,4\in Q`$ and $`Q`$ misses $`S_3`$. The edges $`56,01`$ force $`6\in Q`$ and $`0\in P`$, since $`Q`$ cannot contain both $`6,0`$. Apply the path observation to $`Q`$ in place of $`P`$. The resulting row misses $`2`$ and hence $`h`$. It misses $`p`$ as well since $`p\in S_6`$. Covering $`ph`$ forces $`h\in Q`$ because $`p\in S_3`$. In particular $`h\notin P`$.

Finally the row of a common neighbor of $`x,0`$ misses $`5,h`$ since both are in $`S_0`$. Covering $`45,rh`$ together with $`P`$ requires both $`4,r`$, impossible. The configuration and the chosen condition $`5\in S_q`$ are invariant under simultaneously interchanging $`1,p`$, $`2,h`$ and $`3,r`$. Thus the claim holds in both directions.

A five-step walk $`3\,a\,b\,c\,d\,r`$ would have $`3\in S_b`$ and $`r\in S_c`$. Since $`S_b,S_c`$ are disjoint they each distinguish $`3,r`$ and so both contain $`5`$. This contradiction proves the lemma.

## Counting from a 7-cycle

Fix a 7-cycle $`v_0,\ldots,v_6`$, using indices modulo seven. Write $`U`$ for the vertices off the cycle adjacent to it. Each has a unique attachment since the girth is at least six. For $`u\in U`$ attached to $`v_0`$, its row contains $`v_1,v_6`$ and exactly one of $`v_3,v_4`$. Indeed the latter edge is missed by $`S_{v_0}`$. These are the only cycle vertices in its row by independence.

Consequently $`u`$ has exactly one neighbor in $`U`$. It must have one attached at the indicated index $`3`$ or $`4`$. Any attachment at distance at most two from $`0`$ gives a cycle of length at most five, and two neighbors at one attachment give a 4-cycle. Thus $`U`$ induces a matching. Orient each matched pair $`s,t`$ by writing its path in the form

```math
 v_i,\ s,\ t,\ v_{i+3}.
```

Call this a path of index $`i`$ and let $`a_i`$ count such paths. In particular

```math
 \deg(v_i)=2+a_i+a_{i-3}.
 \tag{1}
```

Let $`D`$ contain the remaining vertices. Each $`z\in D`$ has exactly two cycle vertices in $`S_z`$. Zero would be impossible since any neighbor's row meets the cycle in at most three vertices and a cover needs four. If the only one were $`v_0`$, the row of a common neighbor of $`z,v_0`$ would contain just $`v_1,v_6`$ and one of $`v_3,v_4`$ on the cycle, leaving an edge uncovered together with $`S_z`$. Three would form an independent triple, necessarily $`v_0,v_2,v_4`$ after rotation. The three middle vertices would be distinct members of $`U`$, contradicting the eleven-vertex lemma. Four are impossible by independence.

Thus each $`z\in D`$ is adjacent to just two members of $`U`$, since two neighbors with the same attachment would give a 4-cycle. Consider a neighbor $`s`$ starting a path of index zero. On the cycle $`S_s`$ consists of $`v_6,v_1,v_3`$. The other index in $`S_z`$ besides $`0`$ is $`4`$ or $`5`$, since the edge $`v_4v_5`$ needs covering. The other neighbor of $`z`$ in $`U`$ must be the **end** of a path of index one or two, respectively. A start at $`4`$ has $`v_0`$ in its row, and the row of a start at $`5`$ together with $`S_z`$ misses $`v_2v_3`$. The reversed orientation gives the corresponding rule for a specified end.

Conversely, take two paths with indices $`i`$ and $`i+1`$ or $`i+2`$. Their two matching edges have four distinct attachments. Some two endpoints, one from each edge, have a common neighbor. This vertex cannot be on the cycle or in the matching, so it is in $`D`$. By the preceding rule it joins the start of the first path to the end of the second. It is unique by the absence of 4-cycles.

We have now counted every vertex. For any path $`s,t`$ of index $`i`$,

```math
\begin{aligned}
 |V(H)|&=7+2\sum_j a_j+\sum_j a_j(a_{j+1}+a_{j+2}),
 \\ \deg(s)&=2+a_{i+1}+a_{i+2},
 \\ \deg(t)&=2+a_{i-1}+a_{i-2}.
\end{aligned}
\tag{2}
```

## Changing the cycle

For any $`a_i\gt0`$ we may replace $`v_{i+1},v_{i+2}`$ by $`s,t`$ and keep the other five cycle vertices. The new list of counts is obtained by **interchanging $`a_{i-2},a_{i+2}`$**. Indeed this interchange in (1) gives exactly the two new degrees in (2), leaving the other five degrees unchanged. The counts are uniquely determined by (1), since the difference of two possible lists would alternate in sign around an odd cycle of step three.

Put $`b_j=a_{3j}`$. We can therefore interchange $`b_{j+3},b_{j+4}`$ whenever $`b_j\gt0`$. The sum

```math
 \sum_j b_j b_{j+1}=\sum_i a_i a_{i+3}
```

is unchanged by every allowed interchange. It is the sum of all unordered products of different positions minus the product sum in the vertex count (2). In particular

```math
 b_j\gt0 \quad\Longrightarrow\quad
 (b_{j+3}-b_{j+4})(b_{j+2}-b_{j+5})=0 .
 \tag{3}
```

Assume the minimum degree is at least three. By (1) no two consecutive entries of $`b`$ can be zero in any reachable list. There cannot be two zeros at all. With two zeros their cyclic distance is two or three. For positions $`0,2`$ one can switch $`0,1`$ using position $`4`$, creating adjacent zeros. For $`0,3`$ the same switch first gives distance two. With three zeros, rotate to zeros at $`0,2,4`$ and switch $`2,3`$ using position $`6`$. Four zeros already require adjacency.

If every entry is positive all permutations are possible by adjacent switches. Thus all entries are equal with at most one exception. Otherwise two disjoint unequal pairs could occupy the middle and outside positions of four consecutive entries in violation of (3). Such pairs exist whenever no value occurs six times, by pairing two occurrences of a most frequent value with two different positions of other values, or by using four distinct values when there are no repeats.

If there is one zero, take it at $`0`$. Positions $`1,2,3`$ can be permuted arbitrarily and so can $`4,5,6`$, without moving the zero. Applying (3) to the switch of $`0,1`$ forces $`b_2=b_6`$ for every such permutation. Again all six positive entries agree.

## Eliminating the exception

Suppose $`a_0=l`$ and all other counts equal $`k\ge1`$, with $`l\ne k`$. The two exceptional degrees $`2+l+k`$ occur at $`v_0,v_3`$. All other cycle degrees equal $`2+2k`$. Count the neighbors of exceptional degree at two positions, using (2).

* At $`v_4`$ only $`v_3`$ has exceptional degree among the neighbors. The starts of index four and ends of index one all have degree $`2+2k`$.
* At $`v_5`$ there are $`2k`$ such neighbors. They are the starts of index five and ends of index two. Neither cycle neighbor has exceptional degree.

Replace the interior of a path of the cycle by the alternative of index one, available since $`k\ge1`$. The exceptional count is now at index six. The vertex $`v_4`$ stayed in place, and after rotating index six to zero it occupies position five. Its number of neighbors of exceptional degree must be both one and $`2k`$. This is impossible.

The counts are therefore constant. Every cycle reached by the replacements has the same constant counts and all its vertices have the same degree. Every neighbor of each cycle vertex belongs to a reachable cycle, since any matching edge can be used for a replacement. Connectedness now gives regularity on the whole graph. This finishes the classification.

## Occurrence and embedding

A single edge and the 7-cycle give themselves as quotients. For $`B`$ label positions modulo twelve. From $`0,1`$ the two-step sets are respectively

```math
 \{0,2,5,7,10\},\qquad \{1,3,6,8,11\}.
```

The five-step sets from each are all positions except the start, as seen by taking neighbors three more times. Rotating by even shifts and reflecting covers all vertices. These rows also verify the edge-cover condition for the two kinds of edges $`01,06`$. Thus $`B`$ qualifies and has singleton classes.

For $`O_4`$ the line diameter and girth are recorded in the [regular classification](GIRTH-SIX.md). There is a 7-cycle of triples $`\{i-2,i,i+2\}`$ modulo seven. Any two-edge path with distinct ends can be moved by a permutation to two consecutive steps of this cycle, since the two ends are distinct triples in the same four-set. This yields the five-step walk for pairs at distance two. For distances one and three simply pad a shortest path. Thus $`O_4`$ also has singleton classes.

Around this cycle in $`O_4`$ all counts $`a_i`$ are one by (1) and uniqueness. For $`B`$ take the 7-cycle through positions zero through six, with the chord closing it. All counts are at most one by (1). The sum of the seven degrees minus fourteen equals four, so there are two matching paths and just one vertex of $`D`$. Its adjacencies are prescribed by the rule preceding (2). Choosing those same two paths in $`O_4`$ and their unique connecting vertex gives the embedding. This proves the homomorphism assertion by composition.

## Scope and checks

The theorem completes the quotient classification with no hypothesis on the original degrees. It is a partial result toward [Kumar, Mohar and Pragada, Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4). Neither an unrestricted edge bound nor an exact lift of the truncated Witt graph follows from it.

In an extension of the [source screen](SOURCES.md) on 12 December 2026, searches included odd girth seven with line diameter three, homomorphisms to odd graphs, maximal triangle- and pentagon-free graphs and cores. [Letzter and Snyder](https://shohamlet.github.io/papers/hom.pdf) study a different hypothesis of minimum degree greater than a fifth of the order. The odd graph here has degree four on 35 vertices. I found no matching classification in that bounded search. This is a written argument by OpenAI Codex for Cinna Davis's collection, without independent mathematical review or Lean verification.

Run `python3 research/erdos-934-line-diameter/check_odd_cores.py` from the repository root. It checks the local obstruction by enumerating possible intersections of two-step sets with the eleven vertices. It also checks the counting, cycle changes and embeddings on explicit graphs. The proof uses no finite search assumption.
