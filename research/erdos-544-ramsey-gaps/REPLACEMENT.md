# Limits of a fixed replacement in a triangle-free graph

The [four-cycle rule](four/PROOF.md) adds four vertices at the cost of at most one in the independence number. This note proves that four is best possible in a class of rules in which the replaced subgraph can be arbitrarily large. Equality forces the four-cycle and its eight-vertex replacement inside the rule.

This is a restriction on one method for [Erdős–Sós 544(i)](https://www.erdosproblems.com/544). It gives no upper bound on the Ramsey difference. The [daily working report](https://erdosproblemaday.com/report/544) discusses a replacement of a single vertex. The proof below concerns general induced subgraphs. See also the [sources for the construction](four/REVIEW.md).

## The rules

Take finite simple triangle-free graphs $`A`$ and $`F`$. Call the vertices of $`A`$ labels. An outside vertex with neighborhood $`X`$ on an induced copy of $`A`$ is said to have contact $`X`$. Fix a family $`\mathcal C`$ of allowed contacts, all independent in $`A`$, containing at least the empty set and every singleton. A rule prescribes a set $`T_X\subseteq V(F)`$ for each $`X\in\mathcal C`$.

For **every** triangle-free graph $`G`$ with that induced copy and only allowed contacts, replace $`A`$ by $`F`$. Keep the outside graph unchanged and give each outside vertex of contact $`X`$ the neighborhood $`T_X`$ on $`F`$. Require the resulting graph $`H`$ to be triangle-free with $`\alpha(H)\le\alpha(G)+1`$. The same sets $`T_X`$ must work in all such graphs.

Define $`C`$ on the labels by putting in the edge $`ij`$ exactly when $`\{i,j\}\in\mathcal C`$.

**Theorem.** The gain satisfies

```math
|V(F)|-|V(A)|\le 2+\alpha(C).
```

In particular, if every independent pair is an allowed contact, the gain is at most four, since then $`C`$ is the complement of $`A`$. If the gain is four in this case, four labels induce a four-cycle and the eight vertices in their singleton images induce the Wagner graph. Up to relabeling, all contacts contained in these four labels have the [prescribed images](four/PROOF.md#replacing-a-four-cycle) on the eight vertices. The four-cycle construction attains the bound.

This quantifier on the outside graph matters. The [separated-neighborhood construction](four/PROOF.md#when-the-graph-has-no-four-cycle) uses an independent set of $`d`$ labels and forbids all pair contacts and larger contacts. It attains the general bound $`d+2`$ before accounting for a deleted center.

## Testing the rule

Each $`T_X`$ is independent, by testing a single outside vertex. If $`X\cap Y=\varnothing`$, then $`T_X\cap T_Y=\varnothing`$, by testing two adjacent outside vertices. In particular $`T_\varnothing=\varnothing`$. These conditions also suffice for triangle-freeness.

For an independent set $`J`$ of $`F`$, define the labels it protects by

```math
P(J)=V(A)\setminus\bigcup_{\substack{X\in\mathcal C\\T_X\cap J=\varnothing}} X.
```

The condition on the independence number is equivalent to

```math
\alpha(A[P(J)])\ge |J|-1\qquad\text{for every independent }J\subseteq V(F).
```

Indeed, in an independent set using $`J`$ on $`F`$, none of the selected outside vertices sees any label of $`P(J)`$ in the original graph. So the inequality suffices. For necessity, for each contact missed by $`J`$ put $`|V(A)|+1`$ outside vertices of that type in $`G`$, with no edges between outside vertices. A maximum independent set of $`G`$ takes all the outside vertices. Omitting a whole type costs more than the number of labels, and taking only some copies of a type is never optimal. It can then take exactly $`\alpha(A[P(J)])`$ more vertices. In $`H`$ all outside vertices can be taken together with $`J`$, proving the inequality. This argument includes the case of no missed types.

## Counting the labels

Write $`D_i=T_{\{i\}}`$. These sets are disjoint and independent. Only labels whose $`D_i`$ meets $`J`$ can belong to $`P(J)`$. In particular $`|D_i|\le2`$ by testing $`J=D_i`$. Call $`i`$ doubled if equality holds, and call vertices of $`F`$ outside all the $`D_i`$ unassigned.

For a doubled label $`i`$, each allowed pair $`\{i,j\}`$ has image $`T_{\{i,j\}}`$ meeting $`D_i`$, by the same test. Write $`T_{ij}`$ for that image. Call a vertex in $`D_i`$ weak if it misses at least one such image, and call a doubled label strong if neither of its vertices is weak.

**First observation.** Every unassigned vertex and every weak vertex has a neighbor in each doubled set other than its own.

For an unassigned vertex $`x`$, a stable triple $`\{x\}\cup D_j`$ could protect only $`j`$, which is impossible. Now let $`x\in D_i`$ be weak and suppose it sees no vertex of a different doubled set $`D_j`$. The triple $`\{x\}\cup D_j`$ must protect both $`i`$ and $`j`$. Hence any pair image witnessing weakness of $`x`$ must be $`T_{ij}`$, as every other pair image involving $`i`$ is disjoint from $`D_j`$.

Every $`y\in D_j`$ lies in $`T_{ij}`$. Otherwise the independent pair $`\{x,y\}`$ protects neither label. Also the other vertex of $`D_i`$ lies in $`T_{ij}`$. This makes $`D_i\cup D_j`$ independent, which is impossible since four vertices could protect at most two labels.

**Second observation.** All unassigned vertices, together with one weak vertex from each doubled label that has one, form a clique in $`F`$.

If two such vertices $`x,y`$ are independent, they must protect at least one label $`i`$, say with $`x\in D_i`$. Then $`x`$ is weak. For a pair image $`T_{ij}`$ missed by $`x`$, the vertex $`y`$ must lie in $`T_{ij}`$ to protect $`i`$. The other vertex of $`D_i`$ also lies in $`T_{ij}`$, so $`y`$ has no neighbor in $`D_i`$, contradicting the first observation.

The clique has size at most two. Also the strong labels are independent in $`C`$, since an allowed pair between two such labels would put all four of their vertices in one independent image. Thus there are at most $`\alpha(C)`$ strong labels. The gain equals the number of doubled labels plus the number of unassigned vertices minus the number of empty singleton images. This proves the bound.

## Equality when all independent pairs are allowed

Suppose the gain is four. There are two strong labels $`a,b`$, adjacent in $`A`$, no empty singleton images, and two vertices $`x,y`$ in the clique from the second observation. Each sees a vertex in each of $`D_a,D_b`$ by the first observation. Since $`x,y`$ are adjacent, these neighbors are disjoint, so write

```math
D_a=\{a_1,a_2\},\quad D_b=\{b_1,b_2\},
\qquad x\sim a_1,b_1,\quad y\sim a_2,b_2.
```

The triple $`\{x,a_2,b_2\}`$ is independent. It must protect two independent labels, which $`a,b`$ alone cannot supply. Thus $`x`$ belongs to a weak doubled label $`c`$ and this triple protects $`c`$. Likewise $`y`$ belongs to a different weak doubled label $`d`$. Every pair image missed by $`x`$ must involve $`c`$ with $`a`$ or $`b`$, because it must meet this triple. The same conclusion holds for $`y`$ with $`d`$ in place of $`c`$.

Write $`D_c=\{x,x'\}`$ and $`D_d=\{y,y'\}`$. The vertices $`x',y'`$ are not weak. Indeed, if $`x'`$ were weak, it too would be adjacent to $`y`$ by the second observation. Its independent triple with $`a_2,b_2`$ would again force its missed pair image to involve $`c`$ with $`a`$ or $`b`$. It cannot miss the same image as $`x`$, since each meets $`D_c`$. If $`x`$ misses the image involving $`a`$, then that image contains both vertices of $`D_a`$ and $`x'`$, contrary to the first observation for $`x'`$. The argument with $`b`$ is identical, as is the argument for $`y'`$.

Consequently $`c,d`$ are adjacent in $`A`$. Otherwise $`T_{cd}`$ must contain all four of their vertices, including the adjacent $`x,y`$. The four labels induce a graph with independence number two, so their eight vertices in $`F`$ have no independent four-set.

The label $`c`$ has at most one neighbor among $`a,b`$ by triangle-freeness. If it has none, then $`x'`$ lies in both $`T_{ca}`$ and $`T_{cb}`$, so sees neither $`D_a`$ nor $`D_b`$. This gives the independent four-set $`\{x,x',a_2,b_2\}`$. Thus $`c`$ has exactly one such neighbor, as does $`d`$, and the neighbors are different because $`c,d`$ are adjacent. We may take the edges to be $`ab,bc,cd,da`$.

For any two adjacent doubled labels, every vertex of each set has a neighbor in the other. Otherwise there is an independent triple protecting at most two adjacent labels. We now determine the remaining edges.

* Between $`D_a,D_b`$ the only possible edges are $`a_1b_2,a_2b_1`$, since the other two pairs have a common neighbor. Both edges are required.
* Since $`T_{ca}`$ contains $`x'`$ and $`D_a`$, there are no edges from $`x'`$ to $`D_a`$. Likewise there are none from $`y'`$ to $`D_b`$.
* The vertex $`b_2`$ needs a neighbor in $`D_c`$, which must be $`x'`$. Similarly $`a_1`$ must see $`y'`$. Thus $`x'y`$ and $`y'x`$ are forbidden by triangles, forcing $`x'y'`$.
* The edge $`x'b_1`$ is required to break the independent four-set $`\{x',b_1,a_1,y\}`$. Similarly $`y'a_2`$ breaks $`\{y',a_2,b_2,x\}`$.

In cyclic order $`x,a_1,y',a_2,y,b_2,x',b_1`$ these are exactly the cycle edges and antipodes. The two pair images on these vertices are $`D_a\cup\{x'\}`$ and $`D_b\cup\{y'\}`$. The singleton images are the four sets by definition. This is exactly the [four-cycle rule](four/PROOF.md#replacing-a-four-cycle) with $`c,a,d,b`$ playing the roles of $`A,B,C,D`$, respectively.

The proof uses no enumeration. In particular, a larger fixed subgraph with all singleton and independent pair contacts available cannot by itself yield an unbounded gain. It remains possible to exploit restrictions on the contacts, the outside edges, or the independent sets that are actually close to maximum in a specified graph.

## Several units of independence number

[Zhu, Xu and Radziszowski, Conjecture 11 in the preprint](https://arxiv.org/pdf/1507.01133#page=8) ask whether some fixed positive integer $`h`$ gives $`R(3,k+h)-R(3,k)\to\infty`$. A construction for this question can spend $`h`$ units in the independence number. Even with this allowance, the rules considered here have bounded gain if all independent pairs are allowed.

**Proposition.** For $`h\ge1`$, put $`m_h=R(3,h+1)-1`$. Suppose a rule permits every singleton and independent pair and guarantees $`\alpha(H)\le\alpha(G)+h`$. Then

```math
|V(F)|-|V(A)|\le 4m_{2h}+2m_h.
```

In the opposite direction one can always gain $`m_h`$ by adjoining a disjoint triangle-free graph of that order with independence number at most $`h`$. By the [classical order of the triangle Ramsey numbers](https://arxiv.org/pdf/1507.01133#page=2), the upper and lower bounds have the same order as $`h\to\infty`$.

**Proof.** The same outside test gives $`\alpha(A[P(J)])\ge |J|-h`$. In any singleton image $`D_i`$, of whatever size, call a vertex weak if it misses a pair image involving $`i`$. Write $`w`$ for the total number of weak vertices, $`b`$ for the number of unassigned vertices and $`s_i`$ for the number of remaining vertices in $`D_i`$.

For each weak vertex in $`D_i`$ choose one missed pair image $`T_{ij}`$. Color the labels independently red or blue with equal probabilities. Keep only the weak vertices for which the chosen pair has $`i`$ red and $`j`$ blue. An independent set of kept vertices can protect only red labels, by the singleton test. If exactly one vertex of the independent set lies in $`D_i`$, its chosen $`T_{ij}`$ misses the whole independent set. Indeed, it is disjoint from every other red singleton image. Consequently each label protected by an independent set $`J`$ of kept vertices needs at least two representatives in $`J`$. This gives

```math
|J|-h\le\alpha(A[P(J)])\le |P(J)|\le |J|/2.
```

The kept vertices therefore induce a triangle-free graph with independence number at most $`2h`$. There are at most $`m_{2h}`$ such vertices for every coloring and their expected number is $`w/4`$. Separately, the unassigned vertices induce a graph with independence number at most $`h`$, as no independent set of them protects any label. Thus $`w\le 4m_{2h}`$ and $`b\le m_h`$.

Finally, replace each label $`i`$ of $`A`$ by an independent set of size $`\max\{s_i-1,0\}`$, joining two sets completely when their labels were adjacent. This blow-up is triangle-free. For any independent set $`S`$ of labels with $`s_i>0`$, take in $`F`$ all the nonweak vertices assigned to these labels. They are independent since any two from distinct such labels lie in a common pair image. They can protect only labels of $`S`$, so

```math
\sum_{i\in S} s_i\le |S|+h.
```

Every independent set in the blow-up uses labels of this kind and has size at most $`h`$. The order of the blow-up is therefore at most $`m_h`$. Adding the weak and unassigned counts proves

```math
|V(F)|-|V(A)|
=b+w+\sum_{i\in V(A)}(s_i-1)
\le 4m_{2h}+2m_h.
```

Thus allowing several units in this model still cannot establish the fixed-length conjecture. This statement imposes no such restriction on a construction taking advantage of a particular outside graph.
