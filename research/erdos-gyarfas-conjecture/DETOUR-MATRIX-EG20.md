# Exposing all attachment points on a longest cycle

Research draft for [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026. This is a partial result toward the separation problem in [eg17's longest cycle argument](https://github.com/1337isnot1337/solved-conjectures/blob/1a0c367d3eec22a9b5857f4d62669c8f2cf26048/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md). No dyadic exclusion is needed in this note. The problem of producing a power of two remains open here.

**Theorem.** Let $C$ be a longest simple cycle or a longest simple path between specified endpoints in a finite simple graph. Write $c$ for its number of vertices. Consider $t$ pairwise vertex-disjoint tripods, each consisting of three paths of length at least $h\ge1$ from one vertex to three distinct tips on $C$. The paths have only the center in common and meet $C$ only at their tips. Then, for an absolute constant,

```math
                      t=O((c/h)^{3/2}).
```

For an integer $h$, with $s=\lceil c/h\rceil$, we also have the explicit $t\le s(s-1)$. There is no hypothesis on maximum degree, treewidth, or how the attachments occur in cyclic order. In particular, the first estimate gives $t=o(c)$ for $h/c^{1/3}\to\infty$. It does not give that conclusion for arbitrarily slowly diverging $h$.

The starting point is the question shared by eg17 and eg09 about many simultaneously disjoint tripods. The two-tripod switch and the partition into short arcs are already in the linked work. The [prior label argument](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/0558528cf94227361abff0641592f71fba6b61ad/attacks_landmark/chords_of_longest_cycles/output.md) and [eg09's attachment gaps](https://github.com/1337isnot1337/solved-conjectures/pull/1973) provide comparison points for the label elimination. Worker eg05 also reported an independent exposed-end condition from weak domination. Here a symmetric matrix over characteristic two produces a common order of the triples on a bounded number of subintervals. We then combine two switches which might each disconnect the cycle. A counting argument related to formation-free sequences bounds the total. See the [source register](EG20-SOURCES.md).

## Reduction to a cycle with required edges

Take $t\gt0$ and round $h$ up to an integer. The arms of one tripod between any two of its tips give a path of length at least $2h$ outside $C$ except for those tips. Replacing the intervening segment or either of the two cycle arcs cannot increase length. Thus $c\ge 2h$ and the rounding does not affect the asymptotic assertion. Split the vertices of $C$ in order into $s$ blocks, each of at most $h$ vertices. No two tips of the same tripod are in one block.

Retain just the tips in their order and drop empty blocks. In the path case close the list cyclically with a required last-to-first edge. Make an abstract cycle $B$ on the $3t$ tips. Require every edge between successive nonempty blocks, including the last-to-first edge. Write $F$ for this nonempty set of edges. Put a distinct label on each tripod, giving each of its three tips the same label. Add a star for each label, with a new center and one edge to each of its tips.

**Claim.** The only simple cycle containing every edge of $F$ is $B$.

Indeed a different cycle uses some $q\ge1$ stars, once each, between two of their tips. The missing edges of $B$ form $q$ nonempty intervals between consecutive selected tips, each lying inside a block since it avoids $F$. To see this, at any tip incident to a used spoke exactly one adjacent edge of $B$ is missing, and at every other tip either both or neither are missing. Thus the missing intervals have distinct ends. They cost less than $qh$ physical edges. The new passages use at least $2qh$ physical edges and are disjoint from the retained portions except at their ends. Restoring all retained arcs gives a longer simple cycle. For a path, open the result at the required last-to-first edge and restore the two terminal portions, giving a longer path with the same endpoints. This proves the claim.

## A binary matrix test for exposure

This section works with any partition into labels and any nonempty required edge set on a cycle with the associated stars. Assume the uniqueness claim holds.

Color both ends of every required edge black and all other tips white. Apply this rule until it no longer applies.

> A black tip whose whole label is black and which has a black cycle neighbor can color its other cycle neighbor black.

**Lemma 1.** Every tip becomes black.

**Proof.** Suppose there is a nonempty white remainder. Use a matrix over the polynomial ring over the field of two elements. Index rows and columns by tips and centers. It is symmetric except at one distinguished required edge $e=uv$. Give every other required edge $f$ a separate indeterminate $z_f$ in both positions. Put $z_e$ in position $(u,v)$ and zero in $(v,u)$. Give all remaining cycle edges weight one in both directions. Center diagonal entries are one. We may choose spoke weights and tip diagonal entries arbitrarily in the binary field, keeping spoke weights symmetric. All other entries are zero.

The coefficient of $`\prod_{f\in F}z_f`$ in the determinant is **one** for every such choice. Indeed in a contributing permutation the distinguished edge lies in a cycle of length at least three. Every other permutation cycle of length at least three cancels with its reverse, by reversing the one with least index among them. No required edge can occur in a transposition since every variable occurs to power one. Thus the cycle through $e$ must contain all required edges, so it is $B$ in the specified direction by uniqueness. The remaining centers can only contribute their diagonal entries. This proves the coefficient assertion.

We can instead make the matrix singular. Assign vector entry one at each white tip and zero at each black one. Call a black tip needy if exactly one of its cycle neighbors is white. By termination each needy tip has a white tip of the same label. For any label with a needy tip, put entry one at its center and weight one on the spokes to **all** needy tips of this label and to **one** white tip of this label. Put zero on all remaining spokes and at all remaining centers.

Each center row now annihilates the vector, since a center with entry one sees exactly one nonzero entry via its chosen spokes. Each black tip row also annihilates it, since required edges have black endpoints and the spoke cancels exactly the odd cycle-neighbor contributions. At each white tip choose the diagonal entry to cancel its row sum against the vector. This is possible over the binary field since no white tip meets a required edge. The resulting nonzero kernel vector contradicts the determinant coefficient. This proves the lemma.

## A simple graph of pairs

The black tips grow into each block from its ends. Assign each newly colored tip to the growing interval from which it was reached. This partitions each block into at most two consecutive lists, a left list read forwards and a right list read backwards. A singleton can be assigned either direction.

Order labels by the time at which all their tips have become black, breaking ties arbitrarily. This order increases strictly along **each** list in its growth direction. Indeed to color the next tip one must already have finished the preceding label, whereas the next label still has a white tip just before the step. Thus in cycle order the labels are increasing on all the forward lists and decreasing on all the backward lists.

For each tripod, choose two of its three tips which lie in lists of the same direction. Draw an edge between these two lists carrying that label. This produces two graphs, one on the forward lists and one on the backward lists, each with at most $s$ vertices. Neither has a parallel pair. If two labels used the same two lists, they would occur in the same order in both. Removing the two intervals between their tips on the two lists and connecting the corresponding tips through their stars would give a single cycle containing $F$, contradicting the claim. This proves the explicit bound.

Each graph inherits the order of its lists around $B$ and a local order of the incident edges at each vertex, given by the order of their tips around $B$ starting from the beginning of that list. For the remainder of the proof we need only the simplicity of the graphs, the disjointness of the lists and the absence of the following exchange.

* Select a nonempty set of edges of even degree at every list. In each list remove the intervals from the first selected tip to the second, the third to the fourth, and so forth. Insert the two-spoke path for each selected edge.
* The result cannot be a single cycle. All required edges survive and every selected label belongs to just one edge. Distinct intervals of one list are disjoint.

To test connectedness, write the names of the selected edges once at each end, in the linear order of the lists and then in local order, starting at any boundary between lists. Each name occurs twice. If the word is $`w_1,\ldots,w_{2q}`$, join names

```math
                w_{2j}\ \text{ to }\ w_{2j+1}
                \qquad (1\le j\le q,\ w_{2q+1}=w_1).
```

The resulting multigraph on names is exactly the result after contracting inserted passages and suppressing internal vertices of the retained arcs. Hence connectedness is the test for a forbidden exchange.

## Two simultaneous exchanges

In one graph restrict to edges between two consecutive sets of lists, called rows and columns. The rows precede the columns around $B$. Fix two rows. In each column adjacent to both, record the sign $+$ if the edge going to the earlier row occurs first in its local order, and $-$ otherwise.

Consider two such columns with a common sign $z$. Write $x,y$ for the two signs of the comparisons along the earlier and later row respectively, with $+$ meaning that the edge to the earlier column comes first. Name the four edges by rows, $a,b$ and $c,d$, in order of the columns. The word consists of

```math
                (ab)_x,\ (cd)_y,\ (ac)_z,\ (bd)_z
```

where a minus reverses the pair. Testing the eight words by the preceding rule leaves only

```math
                      +++,\quad ---,\quad +--,\quad -+-
                      \tag{1}
```

as possible types $(x,y,z)$. The other four words give a connected graph on the four names.

Now use two disjoint row pairs and four distinct columns, two for each row pair. Suppose both four-edge selections have the same type in (1). Use $A,B$ for the two selections. The row pairs can occur in six relative orders, as can the column pairs. Number these orders from zero through five as

```math
         AABB,\quad ABAB,\quad ABBA,\quad BAAB,\quad BABA,\quad BBAA.
```

The following table gives a column order yielding **one cycle** in each case.

| Type | Row order 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| `+++` | 4 | 2 | 1 | 1 | 0 | 1 |
| `---` | 1 | 0 | 3 | 2 | 5 | 4 |
| `+--` | 0 | 1 | 3 | 0 | 4 | 3 |
| `-+-` | 0 | 1 | 0 | 2 | 4 | 2 |

For a direct check write the two copies of the four pairs above, with names $a,b,c,d$ and $e,f,g,h$, and interleave the row pairs and the column pairs as specified. The even-to-next-odd joins form one eight-cycle. For example type `+++`, row order 0 and column order 4 give

```math
                ab,\ cd,\ ef,\ gh,\ eg,\ ac,\ fh,\ bd .
```

The joins are $bc,de,fg,he,ga,cf,hb,da$, a single cycle. [The finite check](verify_eg20_detours.py) implements this word test for all entries and also checks exposure on small systems.

## Counting common neighbors

For column $j$ write $V_j$ for its set of neighboring rows and $A_j$ for the set of unordered pairs in $V_j$. A pair occurs in an interval of columns if it belongs to at least one $A_j$ in that interval.

**Lemma 2.** For some absolute integer $p$ it is impossible to have five pairwise vertex-disjoint row pairs and $p$ disjoint increasing intervals of columns such that each pair occurs in every interval.

**Proof.** Choose one witnessing column per pair in each interval. Within an interval the witnesses for different pairs may coincide. Pass to many intervals on which the vector of five column signs is constant by pigeonholing. For each two of these intervals, color their pair by the vector of ten row comparisons for the five chosen pairs. By finite Ramsey there are four intervals on which this coloring is constant pairwise if $p$ was sufficiently large. For example one can use $`p=2^5 R_{2^{10}}(4)`$, with the multicolor graph Ramsey number.

Each row pair now has a fixed type from (1) for **any two** of these four intervals. Two of the five pairs have the same type. Give them two intervals apiece according to the table for their row order. Using one witness per interval ensures four distinct columns. The resulting connected exchange is impossible.

Here is the counting step, in a form allowing arbitrary sublists of pairs. It uses the split into local and repeated symbols familiar from [formation-free sequences](https://arxiv.org/abs/0807.0484), keeping the matching restriction on the repeated symbols.

**Lemma 3.** Take $n$ ordered columns, row sets $V_j$ and arbitrary $`A_j\subseteq\binom{V_j}2`$. Under the exclusion in Lemma 2 with parameter $p$, put $`a=|\bigcup_j A_j|`$ and $`m=\sum_j|V_j|`$. Then

```math
               \sum_j|A_j|\le C_p\big(a+m(1+\lceil\log_2 n\rceil)^{p-1}\big).
```

**Proof.** When $p=1$ the union has matching number at most four, so the ends of a maximal matching cover all pairs using at most eight rows. Thus $|A_j|\le8|V_j|$. Also when $n=1$ the left hand side equals $a$.

For $p\ge2$ bisect the columns into two consecutive parts differing in size by at most one. Pairs occurring exclusively in one part still avoid the configuration for $p$. On each part, pairs occurring on both sides avoid it for $p-1$, since we could supply the entire other part as an extra interval. Apply induction on $p$ and then $n$. Put $`l=\lceil\log_2 n\rceil`$, let $a_0$ count pairs occurring on both sides, and use the original sets $V_j$ even for the sublists. The resulting bound is

```math
            C_p(a-a_0+ml^{p-1})+
            C_{p-1}(2a_0+ml^{p-2}) .
```

This suffices with $C_1=8$ and $C_p=2C_{p-1}$ since $`(l+1)^{p-1}-l^{p-1}\ge l^{p-2}`$.

## The exponent

For a split with at most $u$ lists in total, the number of edges across the split is $m$. Apply Lemmas 2 and 3 to the full sets of row pairs. For $u\ge2$, Cauchy–Schwarz gives

```math
 \frac{m^2}{2u}-\frac m2
       \le \sum_j\binom{|V_j|}2
       \le C_p\left(u^2+m(1+\lceil\log_2 u\rceil)^{p-1}\right).
```

Hence $`m=O(u^{3/2}+u(1+\log u)^{p-1})=O(u^{3/2})`$ since $p$ is absolute. Split each graph of lists recursively in halves. Padding with empty lists to a power of two, the sum of the bounds at level $i$ is $O(s^{3/2}2^{-i/2})$. Sum over levels and both directions to obtain the theorem.

The absolute constants from Ramsey and the asymptotic absorption of the logarithm are large. This argument bounds **disjoint** tripods. It does not give a transversal for all deep paths in arbitrary graphs. A bound of order $c/h$ would in particular address the slow-growth issue in the count, but a separate step would still be needed to obtain the required disjoint passages and their lengths.
