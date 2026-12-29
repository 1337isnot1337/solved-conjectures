# Two reductions for the exact Erdős–Sauer problem

**Finite case of [Erdős #719](https://www.erdosproblems.com/719).** [Rafik Zeraoulia, 7 September, Theorem 1.1](https://zenodo.org/records/22568303/files/Zeraoulia_Erdos_Sauer_3Graphs_n9_FINAL_WITH_DECLARATIONS.pdf#page=2) proves the exact decomposition bound for every three-uniform hypergraph on at most nine vertices. The reductions below are designed for unrestricted order.

**Earlier multiplicity range.** [Yi Yu, 3 December, Corollary 2](https://zenodo.org/records/24766617/files/ext_erdosproblems_719_erdos_719_sc_ext2.pdf#page=2) proves the decomposition when each edge is in at most $`1+\lfloor r/2\rfloor`$ simplices. In particular this covers multiplicity four for $`r\ge6`$ and five for $`r\ge8`$. The [later project estimates](MULTIPLICITY.md) cite and extend that range.

**Update, 29 December 2026.** Javi Lopez subsequently proved the exact bound at every order in high rank. The [written Corollary 2](https://github.com/Javilop/erdos-719/blob/69bb43f8622b1102a768cbc9881cd54a67a9cbc0/supplements/marked-pairs/paper.pdf) assumes $`r\ge16\,383`$ and the [Lean theorem](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/formal/Explicit.lean#L49-L56) assumes $`r+1\ge2^{1024}`$. His [rank-three paper](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.pdf) covers 27 vertices. The papers cite this project’s [link reduction](LINK-REDUCTION.md). See the [comparison of the ranges](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-sauer-research.md#subsequent-results-on-the-exact-bound). Lower ranks at arbitrary order remain a separate question.

**Research checkpoint, 12 December 2026.** The original question remains open. We prove a local deletion rule in every rank and an exchange criterion with a saving for certain four-set families. They do not require bounded multiplicity or a bound on the number packed. [Source and scope](SOURCES-719.md) · [Issue 72](https://github.com/1337isnot1337/solved-conjectures/issues/72)

Let $F$ be a finite family of $k$-sets. Its faces have size $k-1$. A packing consists of members sharing no faces. A cover consists of faces, with at least one contained in each member. Write $\nu$ and $\tau$ for their respective maximum and minimum sizes. For a packing $P$, write $N[P]$ for the members sharing a face with some member of $P$, including $P$ itself.

The target sufficient inequality is $\tau\le(k-1)\nu$. Applied to the vertex sets of all simplices of an $r$-graph, $k=r+1$, a cover deletes one or more edges of every simplex. The remaining graph has at most the extremal number of edges. A maximum packing saves $r\nu$ pieces compared with using all single edges. This gives the required decomposition. The [link reduction](LINK-REDUCTION.md) already shows that the inequality for arbitrary four-set families would suffice in all higher ranks.

## 1. Only the other members of a link need a cover

Let $R$ be a fixed set of $k-s$ points, where $2\le s\lt k$. Work in the link $L$ of members containing $R$, with $R$ removed. Suppose that a nonempty packing $P$ of $L$ satisfies

```math
\tau\bigl(N_L[P]\setminus P\bigr)\le(s-1)|P|.
```

Here the cover uses faces of size $s-1$. The packing need not be maximum. There is a set $D$ of at most $(k-1)|P|$ faces of $F$ meeting every member of $N_F[\widehat P]$, where $\widehat P$ puts $R$ back on each member of $P$.

Indeed, take a link cover as in the inequality and adjoin $R$ to each of its faces. Also take **all** faces of every member of $\widehat P$ obtained by removing a point of $R$. This uses $(k-s)|P|$ further faces. A member sharing one of those faces is covered, including every member of $\widehat P$ because $R$ is nonempty. A remaining neighbor shares a face containing $R$, so is covered by the lifted link cover.

Delete every member containing a face of $D$. Any packing in the remainder extends by $\widehat P$. Thus if the remainder satisfies the target inequality, so does $F$. This step can be iterated with a different $R$ each time.

**Consequence.** It would suffice to prove that every nonempty family of triples admits a nonempty pair-disjoint packing $P$ for which the *other* triples sharing a pair with $P$ have a pair cover of size at most $2|P|$. Apply the rule with a one-point core in a four-set family and induct on the number of members. In particular, when $P$ is maximum, one only needs to cover the family with $P$ removed. We have no proof of this sufficient statement for arbitrary triples.

**A necessary condition in graph links.** Suppose $F$ is a counterexample to the sufficient inequality with as few members as possible at its rank. For any nonempty graph link on a core of size $k-2$, discard isolated vertices. For every nonempty matching $M$ the edges incident to its endpoints other than $M$ require strictly more than $|M|$ vertices to cover. In particular every nonempty independent set $I$ has strictly more than $|I|$ neighbors.

To see the last assertion take an inclusion-minimal violating $I$ and put $B=N(I)$. For each nonempty $S\subseteq B$, at least $|S|$ vertices of $I$ have a neighbor in $S$. Otherwise removing those vertices leaves a nonempty proper subset with at most as many neighbors as vertices. Hall's theorem gives a matching of $B$ into $I$. The set $B$ is nonempty and covers every edge touching a matched endpoint, contradicting the rule. This is the graph-link argument from the Tuza literature, here used with a larger core. See [Eriksson, Lemma 2.4 and the following paragraph](https://airr.science/papers/ARR-2026-0PKPPVR9PP97M8VC/) and [Puleo on reducible sets](https://arxiv.org/abs/1308.2211).

## 2. Four-set exchanges in disjoint regions

Now let $k=4$. Two members *touch* if they share a triple, counting a member as touching itself. Use the following regions of members of $F$. Different regions must have disjoint triple supports, even for members not chosen in a particular option. The regions need not have disjoint ground sets.

* A single member gives one option of size one.
* A touching pair of distinct members gives two options, either member alone.
* An induced path $A,B,C,D$ of four distinct members, where just consecutive members touch, gives three options of size two, namely $AC,AD,BD$. Here each option denotes a pair of members.

Assume the sum of the option sizes over regions equals $\nu$. Hence every independent choice of one option per region gives a maximum packing. Let $u$ be the number of single members used as regions. Let $b$ count the pair regions for which the five points of their union do not support all five four-sets in $F$. Let $c$ count the path regions whose four members have fewer than two common points. Then

```math
\tau\le 3\nu+u-b-c.
```

In particular $u\le b+c$ suffices. The use of independent options follows [Vuong, Lemma 2.2 and Section 2](https://arxiv.org/abs/2612.12882), which treats ordinary triangles. The triple costs below are calculated for four-sets.

A member $T$ is anchored in a region if it touches some member of every option there. Every $T$ has an anchor. Otherwise one could choose options avoiding $T$ everywhere and add $T$ to the packing. It suffices to cover all anchored members separately in each region. A single member costs four triples.

For a pair, take its common triple. Any anchored member avoiding that triple must contain both points outside the triple and two of its three points. These three possible members pairwise share triples. Two further triples always suffice, and one suffices if at most two of the three members occur. This proves the saving counted by $b$.

For a path, a member is anchored exactly when it touches both $A,B$, both $C,D$, or both $A,D$. Indeed, to meet the three options it must meet $A$ or $C$, $A$ or $D$, and $B$ or $D$. Relabel the first three members as 0123, 0124, 0145, with strings denoting sets of distinct points. The third member keeps two points of 012 and the point 4, since otherwise it touches the first member. Its new point cannot be 3. To form $D$, drop a point of 014 from 0145 and add a point outside 0145, subject to avoiding contact with the first two members. A fresh point is called 6. The resulting five choices and covers are as follows.

| Last member | Cover triples |
|---|---|
| 1345 | 012, 145, 034, 135, 234 |
| 1456 | 012, 145, 014, 056, 234 |
| 0345 | 012, 045, 134, 035, 234 |
| 0456 | 012, 045, 014, 156, 234 |
| 0156 | 012, 015, 134, 016, 234, 456 |

For a direct check take any of the three pairs in the anchor test. A four-set touching both contains their common triple if it uses the same triple for both contacts. Otherwise it is the union of two distinct contact triples, one from each member. The first two triples in each list cover the common triples. Testing the unions gives the displayed covers. Only the last row has two points common to the whole path. Summing the costs gives the bound.

## Limit of the local calculation

A six-member induced path already shows why a proof for longer regions needs further information. Consider 0123, 0124, 0145, 0156, 1567, 1357. Use all options of three non-touching members. Covering **every possible** four-set touching each option, allowing arbitrarily many fresh points, requires ten triples. A triple common to the supports of every option must be taken because one can extend it by arbitrarily many fresh points. There are three such triples. All other obligations lie within the eight displayed points by the same two-contact argument. Fourteen remain, of cover number seven. Omitting any one of the fourteen lowers that last cost to six.

This is a failure of a universal local rule. The unrestricted list with the path members allows the packing 0123, 0156, 1345, 1367 of size four. Thus the example does not refute the desired inequality or show that every listed obligation can occur in an isolated maximum region of size three.

The [standalone check](check_exchanges.py) enumerates the normalized endings, verifies all contacts and covers, and computes minima by branching on a triple of the first uncovered member. Run from the project root with Python 3.

```sh
python3 research/erdos-719-clique-decomposition/check_exchanges.py
```
