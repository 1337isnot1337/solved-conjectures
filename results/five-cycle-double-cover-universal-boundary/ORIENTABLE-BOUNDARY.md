# Orientable Five-cycle double cover: exact signed boundary replacement

**Status: structural transfer.** The unrestricted orientable conjecture remains open. A [partial Lean formalization](FORMALIZATION.md) checks the four-port construction with five colours. The larger networks, planar embedding and substitution argument remain outside Lean. No independent mathematical review or priority claim.

For an oriented reference edge, encode its two member labels by the root ij, meaning e_i minus e_j: member i traverses the reference direction and member j traverses the other way. At a vertex use the outgoing value, negating if the edge was referenced inward. The sum is zero exactly when all five member orientations balance. This is the integral signed-root formulation; [DeVos, Nešetřil and Raspaud, Conjecture 2.3](https://www.ndl.ethernet.edu.et/bitstream/123456789/25599/1/2.pdf#page=117) give the B-flow formulation modulo five. At a trivalent vertex every coordinate has absolute sum at most three, so the modular condition there also forces integer conservation. At higher degree we require integer conservation throughout. [Oum, §9.2](https://arxiv.org/abs/2607.16356) separates the orientable conjecture from the proved ordinary cycle double cover theorem. See the repository's [prior status and 5-flow reduction](https://github.com/1337isnot1337/solved-conjectures/issues/1338). Neither the signed-root encoding nor unrestricted existence-only cubic reduction is claimed as new.

## A universal signed four-pole

For a port tuple the roots point out of the network; their total must be zero by conservation. First use the connected eight-vertex network W on vertices 0 through 7, with one port at each of 0,1,2,3, in that order. The ten edges below are directed from the first vertex to the second for the certificate.

```text
34 12 57 26 67 03 07 15 45 46
```

W extends every zero-sum ordered four-tuple except possibly the orbit of 12,21,21,12 under color relabeling. Here is the complete certificate (edge witnesses in the displayed order):

```text
12 12 21 21  |  13 41 14 42 43 23 31 24 12 23
12 13 21 31  |  43 41 32 42 43 41 24 34 42 23
12 13 31 21  |  14 21 12 23 24 24 41 32 13 34
12 21 12 21  |  13 14 12 24 23 23 31 42 14 43
12 21 13 31  |  43 14 43 34 32 41 24 42 23 42
12 21 21 12  |  not used
12 21 23 32  |  21 13 34 12 42 31 23 32 24 41
12 21 31 13  |  21 32 43 12 14 23 31 13 41 24
12 21 32 23  |  34 42 34 43 13 24 41 14 31 14
12 21 34 43  |  24 14 12 13 23 23 31 42 14 21
12 23 21 32  |  21 31 42 32 34 31 23 12 41 24
12 23 32 21  |  13 34 12 24 23 23 31 42 14 43
12 23 34 41  |  54 35 54 45 42 51 25 52 24 52
12 23 41 34  |  23 31 15 34 54 24 41 12 25 53
12 31 13 21  |  14 12 13 32 34 24 41 23 12 24
12 31 21 13  |  21 23 14 13 43 23 31 12 24 41
12 31 24 43  |  24 14 53 12 15 23 31 43 54 25
12 31 43 24  |  45 53 45 54 14 25 51 15 41 15
12 32 21 23  |  34 24 13 14 34 24 41 43 14 31
12 32 23 21  |  13 43 14 42 43 23 31 24 12 23
12 34 21 43  |  24 23 12 13 23 23 31 42 14 21
12 34 23 41  |  54 53 42 52 54 51 25 45 52 24
12 34 41 23  |  35 45 13 15 35 25 51 53 15 31
12 34 43 21  |  13 23 12 24 23 23 31 42 14 43
```

For reproducibility of orbit coverage: relabel the first root to 12. There are twenty choices each for the second and third roots. The last root must be the negative sum of these three. Keep it only if it is one of the twenty roots. Within each orbit of the six permutations fixing 1 and 2, keep the lexicographically smallest ordered word. This gives the 24 displayed words. The table is checked by summing outward roots at the eight vertices, not by assuming every tuple found by a search is valid.

In each of two copies of W retain ports 0 and 1, and join their respective ports 2 and 3. For prescribed external roots a,b on one copy and c,d on the other, choose x,y at the first copy's linked ports with sum −a−b. The second copy sees −x,−y. If a+b is not zero, x=−a,y=−b works, since neither pair of exterior roots is opposite and neither tuple can be in the exceptional orbit. If a+b is zero, choose x with support different from the supports of a and c (at most two of the ten supports are forbidden), and put y=−x. Neither tuple uses only one support, so both extend. The two copies therefore produce a connected 16-vertex signed-universal four-pole. No proof that the omitted word is impossible in W is needed.

## Any number of oriented ports

Let d be at least two. Fix one hub member index q and a network as follows. At each external port insert a trivalent tree with one terminal and four numbered exits, imposing that successive sums of the first two, three and four exit values are roots, with the last sum equal to the negative of the outward external root. Realize this by three trivalent vertices: combine exits one and two into the first sum, combine that root with exit three into the second sum, and combine with exit four at the vertex carrying the external port. The sign at the opposite end of each internal edge is negative.

Use a fixed permutation network on the 4d exits. Each switch is a copy of the signed universal four-pole, with two input ports and two output ports, and can pass its two signal values straight or crossed. These choices are legal because in outward coordinates the input ports carry the negatives of the corresponding output roots. A fixed list of adjacent switches consisting of 4d full left-to-right passes can realize every permutation (bubble-sort the exit labels according to their desired final positions, treating equal roots as separately numbered items). Finally join the permuted exits in predetermined adjacent pairs. Thus the fixed network extends whenever the exits can be labelled so their multiset consists of opposite-root pairs. No graph topology depends on the boundary tuple.

Let r be the negative of an outward external root, and put r=ab. If neither a nor b is q, choose k different from a and q, and use the ordered exits aq,qk,kq,qb. The prefixes are aq,ak,aq,ab. The middle two cancel; the other two are the path through q. For the original roots incident to q, conservation at q implies that those directed into and out of q can be paired. For a pair aq,qb, choose two distinct indices x,y outside {q,a,b}, possible with five members. For aq use the ordered word aq,qx,xy,yq. Its prefixes are aq,ax,ay,aq. For qb use the term-by-term negatives of the ordered word bq,qx,xy,yq. Its prefixes are qb,xb,yb,qb. The three triangle exits from the two words are termwise opposite. After these internal cancellations, the exit multiset consists exactly of the original signed requests routed through q: for each nonhub index i, its arcs into and out of q occur equally often because the initial requests conserved at i. Hence every exit can be paired with its opposite and the fixed clamping edges can be filled. This proves signed universality with quadratic size in d (with all vertices cubic). The construction does not promise planarity.

## One network for every palette of at least five members

The signed construction uses the same graph for any palette size at least five. A zero-sum four-word involves at most four indices: in the directed multigraph of its four roots, every used index has positive indegree and outdegree, and the total indegree is four. Apply the W table in a five-index subset containing those indices. The proof with two copies works unchanged; when choosing an extra root, there are still at most two forbidden supports. The arbitrary-arity rule uses only the existence of two distinct spare indices outside a set of size at most three, so the same permutation network works.

The same fixed signed network also extends any unsigned parity-consistent boundary tuple from any palette of at least five members. Interpret its boundary pairs as edges of an index multigraph. All degrees of this multigraph are even, so orient each Euler tour consistently to obtain a conserved root tuple. Apply the signed extension and then drop the directions. These signs are chosen independently in each replacement: an unsigned exterior retains its original pairs, without any orientability assertion. The separate linear-size unsigned construction is stronger in size and planarity for the five-member palette.

Restriction gives the converse for replacing vertices of a loopless multigraph: sum the outgoing roots inside each replacement. Surjectivity onto all original labelled orientable five-covers follows by filling the networks independently, including when two replaced vertices are adjacent. If a connected universal network has an internal bridge, the bridge must cut off exactly one port on one side: otherwise each side has either zero or at least two ports, and one can prescribe a zero-sum word separately on each side (use opposite pairs, and for odd size at least three use a directed triangle followed by opposite pairs). The bridge would then be forced to carry zero. In a bridgeless input any bridge of a replacement that cuts off one port gains an alternative route via an original cycle through that port's incident edge and the connected other replacements. Unchanged edges likewise retain alternative routes, so the expansion of a bridgeless input is bridgeless.

This is a two-sided boundary reduction in the labelled orientable setting. It does not give an orientable five-cover of every bridgeless cubic graph, or imply that a specified underlying circuit is prescribed.
