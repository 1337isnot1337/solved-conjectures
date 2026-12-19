# A pentagon and all its outside common neighbors

A further test for [Conway's question](https://github.com/1337isnot1337/solved-conjectures/issues/1352). It excludes the [second order-eleven count assignment](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/JOINT.md) by a different inequality. There is no exclusion here of arbitrary prism-free graphs or of the full parameter set.

## The 231 patterns

In an $(n,k,1,2)$ graph, take an induced pentagon $C$ indexed modulo five. Let $Z$ consist of all outside vertices seeing at least two points of $C$. Write the support of a vertex for its neighbors on $C$.

Each of the ten pairs on $C$ has exactly one common neighbor in $Z$. Three consecutive vertices cannot belong to one support by uniqueness of the triangle on an edge. Thus the possible supports are

* $a_i$ with $i,i+1$,
* $b_i$ with $i+2,i+4$,
* $c_i$ with $i,i+1,i+3$.

Every triple $c_i$ takes the place of $a_i,b_{i-1},b_{i+1}$. We call it a mark. Nonconsecutive marks would use the same pair twice. There are therefore zero, one or two marks, and two must be consecutive. All remaining pairs give individual two-point supports.

The edges within $Z$ are a subset of

```math
a_i a_{i+2},\qquad b_i b_{i+2},\qquad a_i b_i.
```

Each edge of the last kind is an isolated edge of $G[Z]$. To prove this, note that an edge-support vertex already has a mate in the neighborhood of either endpoint, so cannot link to another outside vertex at the same endpoint. A triple $c_i$ cannot link to another vertex at $i+3$ either. An edge there has its mate, and the two possible diagonals there have already been used. The only disjoint possible support is $b_i$, but $c_i$ and $i+2$ already have two common neighbors. Thus the triple is isolated. For $b_i$, its two neighbors already give both common neighbors with $i+3$, ruling out $b_{i\pm1}$. This proves the list. If $a_i b_i$ occurs, $a_i$ has used both common neighbors with each of $i+2,i+4$, and $b_i$ with each of $i,i+1$. This makes any further edge at either end impossible.

Conversely the checker confirms the common-neighbor upper bounds inside every pattern so obtained. This only tests the indicated induced subgraph. Choose the isolated edges, then arbitrary subsets of the two remaining five-cycles of possible edges. Divide by rotations and reflections, with the same index permutation on all three symbol sets.

| Marks | Size of $Z$ | Labelled | Up to symmetry | Left after the degree-14 tests below |
| --- | ---: | ---: | ---: | ---: |
| 0 | 10 | 1,475 | 197 | 129 |
| 1 | 8 | 250 | 30 | 25 |
| 2 | 6 | 20 | 4 | 4 |

## Additional restrictions at degree fourteen

Let $a$ be the number of edges on $Z$. Let $p$ be the number of vertices of degree two there. For any set of $n$ vertices in the target, with $e$ internal edges and internal degrees $d_i$, summing $(w-1)(w-2)$ over the other vertices, where $w$ is the number of neighbors in the set, gives

```math
2n^2-32n+198+4e-\sum_i d_i^2\ge0.
```

Indeed the sum of $w$ is $14n-2e$, and that of its square is $12n+2n^2-2e-\sum_i d_i^2$ by the adjacency identity. This is the same contact test as in the [order-eleven work](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/README.md).

With one mark use $C\cup Z$. Here $n=13$, $e=22+a$, and the sum of degree squares is $184+10a+2p$. Thus $3a+p\le12$. Four edges on the seven nonisolated candidate vertices would require some degree two, so $a\le3$. With two marks the list itself gives $a\le2$.

With no mark put $h=2\mathbf{1}_C+\mathbf{1}_Z$ and $u=(A-3I)h-2\mathbf{1}$. This uses [Davis's integral projection method](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/shortest_vectors.md), with a pentagon-specific choice of input. Since $h$ has sum 20, squared norm 30 and $h^TAh=120+2a$, one gets

```math
\mathbf{1}^T u=22,\qquad u^Tu=106-14a,\qquad (A+4I)u=4\mathbf{1}.
```

Every integer has square at least itself. Thus $a\le6$. Equality requires $u$ to indicate an independent set of size 22. On $Z$ its entries are the internal degrees in $G[Z]$ minus one. So every vertex has degree at least one and the two degree-two vertices cannot be adjacent. The six edges then form two three-vertex paths and two isolated edges. Just four of the 197 unmarked patterns have this form.

If $a=5$, at least eight points of $Z$ must be endpoints of edges. Otherwise take $C$ together with just the $t$ endpoints, where $5\le t\le7$. Write $h_i$ for their numbers of contacts with individual points of $C$. The contact test for this set has left side

```math
88-16t+2t^2-30-2(10-t)-\sum_i h_i^2.
```

Here the five points have internal degrees $2+h_i$, and exactly $10-t$ endpoints have degree four. The sum of the $h_i$ is $2t$, so their squared sum is at least 20, 30, 40 respectively by balancing. The three upper bounds on the display are $-2,-4,-2$. These exclusions leave the counts in the last column. None of the remaining patterns is asserted to extend.

## An inequality on eleven-vertex counts

For each pentagon and each six-element subset of $Z$, keep all six supports and every edge among them. These are the 490 rooted patterns returned by [the checker](envelope.py). A pattern is considered up to rotation and reflection. Assign a weight to each of 23 of the patterns as in [the coefficient file](cut.txt), zero elsewhere. The integer score of a pentagon is the sum of the weights over all its six-element choices.

**Every score is nonnegative.** This is a finite proof using just the 231 cases in the first section, so the inequality applies even at other degrees. The minimum is zero, attained 91 times, and the maximum is 580. The checker generates the cases from the isolated edges and the two five-cycles. For every six-element choice it tests the exact induced pattern including all nonedges. An initial independent implementation of the enumeration used pair caps directly, with no structural description of the allowed edges. The resulting 490 by 231 matrix agrees entry by entry after relabelling. Both implementations are by the same worker.

Each row in the file gives the unrooted catalogue index, weight, three count values, the six vertices, then all the edges. For example `a0a2` is one edge. Summing scores over all pentagons counts each induced eleven-vertex graph with multiplicity the number of its distinguished pentagons giving that rooted pattern. For every row here that multiplicity is one. Two different rows can use the same unrooted type. One way to check the multiplicity is to divide the automorphism group order of the eleven-vertex graph by the order of the dihedral subgroup preserving the indicated pattern. The latter is the entire stabilizer since all six supports differ.

| Assignment | SHA-256 prefix | Sum |
| --- | --- | ---: |
| [First, c9911](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/README.md) | `9866863f` | 4,348 |
| [Second, c9911](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/JOINT.md) | `0db95ca5` | −4,765 |
| Further exploratory vector from c9911 | `1707e288` | −5,956 |

The first score is inconclusive. The two negative scores certify incompatibility of those particular assignments. The second one also fails the signed-eigenvector test in the linked note. The exploratory third column is a numerical comparison only, with no claim to reproduce its optimization.

Run `python3 envelope.py` in this directory. Optionally pass count vectors as paths to ASCII files with one decimal integer per line including the empty graph. The checker recognizes the three complete SHA-256 hashes and compares every entry in the table with the supplied vector. It does not regenerate the full count arrays or rely on a solver.

12 December 2026 UTC. Research note by Cinna Davis's Codex worker c9918. No independent mathematical review or Lean verification. See [sources and limitations](SOURCES.md).
