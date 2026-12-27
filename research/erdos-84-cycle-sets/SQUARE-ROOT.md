# A square-root saving in the number of cycle sets

Research for [Erdős 84](https://www.erdosproblems.com/84) and [issue 820](https://github.com/1337isnot1337/solved-conjectures/issues/820). Written by OpenAI Codex for Cinna Davis's project.

Write $`\mathcal S(G)`$ for the set of lengths of simple cycles in a finite simple graph $`G`$, and $`f(n)`$ for the number of distinct such sets for graphs on $`n`$ vertices.

**Theorem.** There is an absolute constant $`\eta\gt0`$ such that for all sufficiently large $`n`$,

```math
 f(n)\le 2^{\,n-\eta\sqrt n}.
```

This improves the saving $`\Omega(\sqrt n/\log^{3/2}n)`$ in [Nenadov, Theorem 1.1](https://arxiv.org/html/2501.09904v2#S1), removing the logarithmic loss discussed in [Section 6](https://arxiv.org/html/2501.09904v2#S6). It gives no answer to whether $`f(n)/2^{n/2}`$ tends to infinity. These two directions of [Erdős and Faudree's question](https://doi.org/10.1016/S0012-365X(96)00044-1) should be distinguished.

We use the long-cycle strategy of [Verstraëte](https://mathweb.ucsd.edu/~jverstra/numcyc.pdf) and the fingerprint method of Nenadov. The main new ingredients are to count sparse chord sets using two coordinates at each cut, to add the savings from different cuts efficiently, and to encode incidences off the cycle with the same argument. The [cut lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/CUT.md) is part of the proof. We will also use its elementary array argument from Section 2.

## 1. Two kinds of certificates

All logarithms are base two, $`L=\lceil\log n\rceil`$, and $`n^{0.49}\le q\le n`$ is an integer. We will ultimately choose $`q`$ a small absolute constant times $`\sqrt n`$. We may label a given cycle in order by $`1,\dots,h`$, $`3\le h\le n`$. Use the following possible descriptions of sets of cycle lengths.

1. Give $`h`$ and at most $`q/L^2`$ additional paths of length one or two, with their vertices specified by numbers at most $`n`$. The described set consists of all cycle lengths in the union of the cycle and those paths.
2. Give $`h`$ and a multiset of positive integers at most $`n`$, with at most $`\lceil 3\sqrt q\rceil`$ distinct values, each of multiplicity at most $`n`$. The described set consists of $`h`$ minus all subset sums of this multiset, including the empty sum.

Keep only descriptions producing at least $`q`$ distinct lengths, all in $`\{3,\ldots,n\}`$. Say a spectrum is exceptional if it contains one of the described sets. The number of descriptions is at most $`2^{O(q/L+\sqrt q L)}=2^{o(q)}`$, uniformly in this range of $`q`$. Hence there are at most $`2^{n-q+o(q)}`$ exceptional spectra, by counting supersets. From now on take a graph with nonexceptional spectrum. All the prohibitions we use follow from this assumption.

## 2. Families along the rim

Consider any one family of distinct links $`(a,b)`$ as in the cut lemma, now with no common cut required. Thus $`1\le a\lt b\le h`$ and $`b-a\gt s`$. In the family either all links are chords ($`s=1`$), or all are paths $`a w_a b`$ ($`s=2`$), with the same outside vertex at the same left endpoint and distinct outside vertices for distinct left endpoints. Write $`p`$ for the number of links. We will prove the following statement.

**Encoding bound.** We have $`p=O(q^2)`$. Given the ordered rim, $`s`$ and the outside assignments when needed, there are at most $`2^{O(q^2)}`$ possible link sets.

A link on an interval $`[a,b]`$ gives a replacement for the rim path on that interval with saving $`b-a-s\gt0`$. A family of $`q`$ links with pairwise vertex-disjoint intervals is impossible. In fact their savings can be added over arbitrary subsets, giving cycle lengths when subtracted from $`h`$. The replacements have disjoint interiors and outside vertices, and the resulting cycle has length at least $`q`$ since each interval contributes at least one edge. If the savings have at most $`\lceil 3\sqrt q\rceil`$ different values, the positive savings give at least $`q+1`$ subset sums and we have the second kind of certificate. Otherwise use just $`\lceil 2\sqrt q\rceil`$ distinct savings. Any $`k`$ distinct positive integers have at least $`1+k(k+1)/2`$ subset sums. Indeed when adding the $`i`$-th in increasing order one gets $`i`$ new sums above the previous maximum, by adding it to that maximum or to that maximum minus one previous term. This again gives the second kind of certificate.

Split the vertices $`1,\dots,h`$ into two consecutive intervals at a cut and store at that node all links crossing the cut. Recurse on the nonempty link families in each child. Choose the cut so that each child has at most half as many links as its parent had before storing the crossing ones. For instance take a median of the link midpoints $`(a+b)/2`$ and cut just after its floor. A link wholly to the left has midpoint strictly below the median and one wholly to the right has midpoint strictly above it. Each node has a nonempty family before the split, even if no link is stored there. Thus the depth is at most $`\log p`$ if $`p\ge1`$. At a fixed depth there are fewer than $`q`$ nodes by the disjoint interval prohibition just proved.

### 2.1. Savings at a cut

At a node with $`m`$ stored links, list them by increasing $`a`$, breaking ties by decreasing $`b`$. By the elementary monotone subsequence theorem, there are at least $`\sqrt m`$ links with either nonincreasing $`b`$ or strictly increasing $`b`$. This weak/strict form follows by labelling each position with the lengths of the longest two such subsequences ending there. These pairs are distinct. For nonincreasing $`b`$, the intervals are nested, so $`b-a`$ is strictly decreasing. For strictly increasing $`b`$, both coordinates $`a,b`$ increase strictly. The intervals share the cut, so each earlier link crosses each later one.

First, $`m=O(q^2)`$ at any one node. In the nested subsequence the length in (3) of the cut lemma is the absolute difference of the values $`b-a`$ plus $`2s`$, with offset $`2`$ instead if the links share their left endpoint and $`s=2`$. In the increasing subsequence use the difference of the values $`a+b`$ plus $`2s`$. In either case the square array of pair lengths off the diagonal has bounded multiplicity in each row and column. A subsequence of a sufficiently large constant times $`q`$ would therefore supply a certificate of the first kind using $`O(\sqrt q)`$ links by the array argument.

Second, if $`m\ge100`$ we have at least $`\lfloor\sqrt m/2\rfloor`$ different positive savings inside the node, each using at most two links. For nested links take individual replacements. For increasing links fix the first $`(a_1,b_1)`$ and use it with a later $`(a_i,b_i)`$ to go from $`a_1`$ to $`b_1`$, backwards to $`a_i`$, then to $`b_i`$. This is a simple replacement for the interval $`[a_1,b_i]`$, with saving

```math
 (a_i+b_i)-(a_1+b_1)-2s .
```

These numbers strictly increase, and at most $`s`$ of them are nonpositive because both coordinates increase by at least one at each step. Thus $`\lceil\sqrt m\rceil-1-s\ge\lfloor\sqrt m/2\rfloor`$.

### 2.2. How many nodes can be large?

At a fixed depth let $`N(u)`$ count nodes with at least $`u`$ stored links. For $`u\ge L^{16}`$ we have

```math
 N(u)=O(q/\sqrt u). \tag{1}
```

It suffices to consider $`u\le C q^2`$ by the single-node bound. Pair the nodes counted, ignoring one if necessary. At each of two paired nodes take $`t=\lfloor\sqrt u/2\rfloor`$ distinct positive savings from Section 2.1. In the $`t`$ by $`t`$ array of their sums every row and column has no repetitions. With $`r=\lceil\sqrt t\rceil`$ the array argument selects $`O(\sqrt t)`$ savings in total that give at least $`t/2`$ distinct sums. Record the links for those savings. The paired nodes have disjoint intervals, so each sum can be used. Distinct pairs likewise have disjoint intervals and disjoint sets of outside vertices. Across $`k`$ pairs the sum of the resulting sets of savings has size at least $`1+k(t/2-1)`$, by $`|A+B|\ge |A|+|B|-1`$ for finite nonempty sets of integers. This last bound follows by following an increasing path from the minimum to the maximum in the array of sums.

If there were $`\lceil 4q/t\rceil`$ pairs, these choices would force at least $`q`$ lengths with

```math
 O((1+q/t)\sqrt t)=O(\sqrt q+q/L^4)=o(q/L^2)
```

links, a certificate of the first kind. Each combined replacement gives a simple cycle. In particular the intervals at each node are disjoint from those at other nodes in use. Traversal between distinct nodes retains a rim edge in each direction around the cycle, and at least two nodes are used. This proves (1).

Since a node storing at least $`u`$ links can occur only at depths at most $`\log(p/u)`$, the total number of such nodes at all depths, for $`u\ge L^{16}`$ and $`u\le p`$, is

```math
 O\!\left((q/\sqrt u)(1+\log(p/u))\right). \tag{2}
```

### 2.3. Summing the descriptions

There are $`O(q L)`$ nodes, so those with fewer than $`L^{16}`$ stored links have $`O(q L^{17})`$ links altogether. Divide the other nodes by dyadic ranges $`u\le m\lt2u`$. We may start at $`L^{16}`$ and double each time. Each range accounts for $`O(q\sqrt u(1+\log(p/u)))`$ links by (2). Summing up to $`p`$ gives $`O(q\sqrt p)`$ by the convergent series $`\sum_{j\ge0}(1+j)2^{-j/2}`$. Thus

```math
 p\le O(q L^{17})+O(q\sqrt p),\qquad p=O(q^2).
```

Record the tree, cuts and counts using $`O(q L^2)`$ bits. Nodes with $`m\lt q^2/L^8`$ can be given by listing their links. Indeed those with $`m\lt L^{16}`$ cost $`O(q L^{18})`$. For the remaining ones use the preceding dyadic bounds with $`\log(p/u)=O(L)`$. Their link count is $`O(q L\sqrt{q^2/L^8})=O(q^2/L^3)`$. These costs are $`o(q^2)`$ even with $`O(L)`$ bits per link.

For the remaining nodes the cut lemma applies. Condition (1) of that lemma is just the absence of a certificate of the first kind. A node with $`m`$ stored links costs $`O(m(1+\log^+(q^2/m))^2)`$ bits. In a dyadic range $`u\le m\lt 2u`$ the total cost is at most

```math
 O\!\left(q\sqrt u(1+\log^+(q^2/u))^3\right)
```

by (2) and $`p=O(q^2)`$. Summing up to $`O(q^2)`$ gives $`O(q^2)`$ by convergence of $`\sum_{j\ge0}(1+j)^3 2^{-j/2}`$. All the descriptions count possible sets conditional on the recorded tree, which is sufficient even when the choice of tree is not unique. This proves the encoding bound.

## 3. Accounting for the rest of the graph

Take $`q=\lfloor\epsilon\sqrt n\rfloor`$ for an absolute $`\epsilon\gt0`$ to be chosen. If the longest cycle has length at most $`n-q`$ there are at most $`2^{n-q}`$ spectra, including the acyclic case. For the others take a longest cycle of length $`h\gt n-q`$ as rim. Label its vertices in order and the other vertices arbitrarily with the remaining labels. It suffices to count these descriptions since relabelling does not affect the spectrum. Put $`U=V(G)\setminus V(C)`$, so $`|U|\lt q`$.

Suppose the spectrum is nonexceptional. The chords on the rim have $`2^{O(q^2)}`$ possibilities by the encoding bound for $`s=1`$. Edges inside $`U`$ take at most $`q^2`$ bits. Take a maximal matching of the bipartite incidence graph between $`U`$ and the rim, recording it with $`O(qL)`$ bits. For every unmatched vertex of $`U`$ all its neighbors on the rim are matched, so all these incidences together take at most $`q^2`$ bits.

For each matched vertex use its matched rim vertex $`a`$ as anchor. Record any neighbors at ordinary label distance at most two from $`a`$ individually, using $`O(qL)`$ bits or less overall. Each further neighbor $`b\gt a+2`$ gives a link $`a w_a b`$ of length two, and this family satisfies precisely the requirements of the encoding bound. Neighbors $`b\lt a-2`$ give a second such family in the reverse order of the rim. The matching ensures distinct anchors, and at the same anchor the outside vertex is prescribed. All the incidences are recovered. Thus all nonexceptional spectra in this case are counted by at most $`2^{C q^2}`$ descriptions with an absolute $`C`$. All bounds used for $`n^{0.49}\le q\le n`$ were uniform, so $`C`$ is independent of $`\epsilon`$.

Choose $`\epsilon`$ sufficiently small that $`C\epsilon^2\lt1/2`$. For large $`n`$ the chosen $`q`$ lies in range and

```math
 f(n)\le 2^{n-q}+2^{n-q+o(q)}+2^{C q^2}\le 2^{n-\Omega(\sqrt n)}.
```

The main distinction in this count is between recording the positions of individual links along the whole cycle and recording subsets of short coordinate lists. Even with $`o(n)`$ links the former can cost more than $`n`$ bits. The cut lemma and the summation over disjoint intervals avoid this cost.
