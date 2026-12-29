# The Erdős–Sauer bound at multiplicity three and up to order r log r

**Update, 29 December 2026.** Javi Lopez subsequently proved the exact bound at every order in high rank. The [written Corollary 2](https://github.com/Javilop/erdos-719/blob/69bb43f8622b1102a768cbc9881cd54a67a9cbc0/supplements/marked-pairs/paper.pdf) assumes $`r\ge16\,383`$ and the [Lean theorem](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/formal/Explicit.lean#L49-L56) assumes $`r+1\ge2^{1024}`$. His [rank-three paper](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.pdf) covers 27 vertices. The papers cite this project’s [link reduction](LINK-REDUCTION.md). See the [comparison of the ranges](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-sauer-research.md#subsequent-results-on-the-exact-bound). Lower ranks at arbitrary order remain a separate question.

**Partial theorem, 12 December 2026.** In [Erdős's question, §IV.3](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=8), let $`G`$ be any simple $`r`$-uniform hypergraph on $`n`$ vertices. A simplex is a complete $`r`$-graph on $`r+1`$ vertices. Let $`D`$ bound the number of simplices containing any one edge of $`G`$. For $`r\ge3`$, the edges can be partitioned into single edges and simplices using at most $`\mathrm{ex}_r(n,K_{r+1}^{(r)})`$ pieces in **each** of the following cases.

1. $`D\le3`$, including three tetrahedra through a triple when $`r=3`$.
2. $`D\le r-r/\lfloor r/2\rfloor`$.
3. For any fixed $`0<c\lt1/2`$, all sufficiently large $`r`$ and $`D\le c\,r\log r`$. The logarithm is natural.

The bounds are exact at every ground-set order in their ranges. In particular the last result also holds without a multiplicity assumption when $`n\le r+c\,r\log r`$, since each copy needs a distinct extra vertex at a fixed edge. [Problem 719](https://www.erdosproblems.com/719) remains open here for unrestricted multiplicities.

[Yu, 3 December 2026](https://zenodo.org/records/24766617) proves the sufficient range $`D\le1+\lfloor r/2\rfloor`$. We use the same idea of deleting faces from the cover of a maximum packing and repairing private neighbors in pairs. The new ingredients are a cover of whole families of alternatives, a three-color assignment in rank four, and a count of how many members are required to block single deletions. The last count can be compared with a local sparsity estimate on a **different** graph. See the [audit and source comparison](MULTIPLICITY-AUDIT.md).

## Reduction and finite test

Put $`k=r+1`$. In any finite family $`\mathcal F`$ of distinct $`k`$-sets, a face is a $`(k-1)`$-set. Members touch if they share a face. Let $`m=\nu`$ be the maximum number of pairwise non-touching members and $`\tau`$ the minimum number of faces meeting every member by containment. We prove

```math
\tau\le(k-1)m
```

under each of the three conditions, with $`D`$ now bounding the number of members containing any face. In case 1 for $`k=4`$, it suffices to bound this number on the faces of **one** maximum packing. There is also a sufficient condition with no multiplicity bound in the next section.

Apply the inequality to the vertex sets of the simplices of $`G`$. Deleting a cover leaves a simplex-free graph. Thus $`|E(G)|-\mathrm{ex}_r(n,K_{r+1}^{(r)})\le\tau`$. A maximum packing and all remaining edges as singletons use $`|E(G)|-r m`$ pieces, as required.

Here is a finite version of case 3. For $`k\ge6`$ put $`B=1+(k-4)(k-5)/2`$. The conclusion holds for any integer bound $`D\ge2`$ if for some real $`t>1`$,

```math
\log\!\left(\frac{B}{1+t(D+k-1)}\right)
   > \frac{t\,k(D-1)}{(t-1)B}.
```

For example $`(k,D,t)`$ can be $`(1000,1400,6)`$, $`(10000,22000,9)`$ or $`(10^6,4\cdot10^6,13)`$. The [checker](check_multiplicity.py) verifies these strict comparisons with rational lower bounds for the logarithms.

## A cover using private alternatives

Take any maximum packing $`M`$ and assume $`m>0`$. A member outside $`M`$ is private to $`C\in M`$ if it touches only $`C`$ in the packing. Call the face it shares with $`C`$ marked. Let $`I_C`$ be the set of points of $`C`$ whose deletion gives a marked face, and $`d_C=|I_C|`$. All private members at $`C`$ touch one another, since otherwise two could replace $`C`$. If $`d_C\ge2`$, all private members at $`C`$ have the form $`C-c+v_C`$ with $`c\in I_C`$ and a single common point $`v_C\notin C`$. Indeed two different omissions require the same new point to give contact. Comparing with a different omission gives uniqueness also at each omission.

For $`d_C\ge2`$ call the $`k`$-sets in $`C\cup\{v_C\}`$ the top at $`C`$. Any two distinct members of this top share a face. Use the following local choices, allowing a singleton in a pairing to take any of its faces.

- For $`d_C\le1`$ take all $`k`$ faces of $`C`$.
- For $`d_C=2`$ take the two marked faces. They cover $`C`$ and both private members. Pair up the other $`k-2`$ sets of the top and take a common face per pair. This costs at most $`2+\lceil(k-2)/2\rceil`$ in total.
- For $`d_C\ge3`$ pair up the entire top, at cost at most $`\lceil(k+1)/2\rceil`$.

In particular, a top is covered even at omissions without a private member. The savings from the initial $`k`$ faces, in the three cases, are at least

```math
s(d)=
\begin{cases}
0 & d\le1,
\\ \lfloor(k-2)/2\rfloor & d=2,
\\ \lfloor(k-1)/2\rfloor & d\ge3 .
\end{cases}
```

**Why these choices suffice.** Suppose $`T`$ is uncovered. It must touch at least two packing members, say $`C_i=T-x_i+y_i`$ for $`1\le i\le u`$. The $`x_i\in T`$ are distinct and the $`y_i\notin T`$ are distinct, since either repetition gives a shared face in the packing. Every $`d_{C_i}\ge2`$. Write $`v_i=v_{C_i}`$. Since the entire top was covered, $`v_i\ne x_i`$ and hence $`v_i\notin T`$. There are at least two choices

```math
c_i\in J_i=I_{C_i}\setminus\{y_i\}.
```

For $`d_{C_i}=2`$ this uses the fact that the contact face was unmarked. Each replacement $`P_i=C_i-c_i+v_i`$ is private and shares just $`k-2`$ points with $`T`$.

We give the simultaneous choice argument to make explicit how the earlier [multi-contact exchange](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/MULTI-CONTACT.md) applies. Inside $`T`$, the replacement omits $`x_i,c_i`$. Its outside pair is $`\{y_i,v_i\}`$. Two replacements can touch with just one common outside point only if $`c_i=x_j`$ and $`c_j=x_i`$. If $`v_i=y_j`$ then $`x_j\notin J_i`$, since the corresponding private member would touch $`C_j`$. Thus this reciprocal choice needs to be avoided only for equal $`v_i=v_j`$ outside the set of added points. Equal outside pairs require $`v_i=y_j`$ and $`v_j=y_i`$. In that case reciprocal omissions are individually forbidden and the two replacements can touch only if $`c_i=c_j`$. These pairs of indices are disjoint, separate from the equal-point groups just described, and can choose distinct omissions.

Within each group of equal $`v_i`$ outside the set of all added points, draw the possible arrows $`x_i\to c_i`$. Direct choices along shortest paths to an outside destination wherever one is reachable. Of the remaining vertices each has at least two choices inside the remaining digraph. Each sink strongly connected component has a cycle of length at least three, since the last vertex of a longest simple path has at least two distinct out-neighbors on the path. Keep one such cycle per sink component and direct the remaining vertices along shortest paths to those cycles. No reciprocal arrows occur. This gives all the choices without conflicts. Replacing the $`u`$ packing members by the $`u`$ private alternatives and $`T`$ contradicts maximal size.

Consequently $`\tau\le km-\sum_{C\in M}s(d_C)`$. In particular the required bound holds with **no multiplicity restriction** whenever every packing member has at least two marked faces. This includes the case where every member has exactly two, for which covering the rest of each top together is important.

## How many members does an obstruction require?

Reserve all marked faces at each packing member and one arbitrary face when there are none. Call the remaining faces free. There are

```math
W=\sum_{C\in M}\bigl(k-\max(1,d_C)\bigr)
```

free faces. For each member avoiding the reserved faces choose two of its free contacts and join them in a graph $`J`$ on these $`W`$ faces. Such a member is neither packed nor private and has at least two contacts. An independent set in $`J`$ can be deleted from the initial $`km`$ faces while retaining a cover.

Assume $`\tau>(k-1)m`$. Thus $`\alpha(J)\lt m`$ and $`\sum_C s(d_C)\lt m`$. Put $`a=\lfloor(k-1)/2\rfloor`$. The three cases above give $`\max(1,d)\le1+((k-1)/a)s(d)`$ for $`0\le d\le k`$. Therefore

```math
W>\left(k-1-\frac{k-1}{a}\right)m\ge(k-4)m.
```

The maximum degree of $`J`$ is at most $`D-1`$, so a greedy coloring gives $`\alpha(J)\ge W/D`$. This proves case 2. For $`k\ge6`$, writing $`e_J`$ for the edge count, we also have

```math
m>\alpha(J)\ge \sum_{f\in V(J)}\frac1{1+\deg_J f}
  \ge\frac{W^2}{W+2e_J}.
```

The middle bound takes vertices preceding all their neighbors in a random order. The last uses Cauchy–Schwarz. Each edge needs a different nonpacked member. It follows that

```math
|\mathcal F|\ge m+e_J
   >m+\frac{W}{2}(W/m-1)
   > Bm .
```

In particular the ratio of the family size to the packing number would have to grow at least quadratically with the rank.

## Bounding the family by local sparsity

Now consider the graph $`L`$ on **members** of $`\mathcal F`$ in which distinct touching members are adjacent. Its independence number is $`m`$. Its maximum degree is at most $`\Delta=k(D-1)`$. Every neighborhood induces a graph of maximum degree at most $`b=D+k-3`$. Indeed at a member $`C`$ its neighbors have the form $`C-x+y`$. Two of these are adjacent exactly when their omissions agree or their additions agree. For a given neighbor there are at most $`D-2`$ others of the first type and at most $`k-1`$ of the second.

Here is a short hard-core model estimate, following the method of [Shearer](https://www.cs.toronto.edu/~molloy/2427-25/readings/Shearer1.pdf) and [Davies, Jenssen, Perkins and Roberts](https://doi.org/10.1090/proc/13728). Give each independent set $`I`$ of $`L`$ probability proportional to $`\lambda^{|I|}`$ for a fixed $`\lambda>0`$. Let $`p=\mathbb E|I|/|\mathcal F|`$. Choose an independent uniform vertex $`v`$ and expose the choices outside its closed neighborhood. Let $`z`$ be the number of neighbors still available, meaning that none of their outside neighbors was selected.

Conditionally the probability of selecting $`v`$ is at least $`\lambda(1+\lambda)^{-1-z}`$, since the total weight inside is at most $`(1+\lambda)^{1+z}`$. Each available neighbor has conditional selection probability at least $`\lambda(1+\lambda)^{-b-2}`$. To see this, delete that neighbor and all its remaining neighbors, at most $`b+2`$ vertices including itself and $`v`$. Every independent set in what remains can be extended by the chosen neighbor with weight factor $`\lambda`$, while all extensions together have weight factor at most $`(1+\lambda)^{b+2}`$.

Counting selected neighbors from a uniform vertex and using convexity therefore gives

```math
\Delta p\ge \mathbb E|I\cap N(v)|
  \ge \lambda(1+\lambda)^{-b-2}\mathbb E z,
\qquad
p\ge\lambda(1+\lambda)^{-1-\mathbb E z}.
```

If $`|\mathcal F|>Bm`$ then $`p\le m/|\mathcal F|\lt1/B`$. Taking logs, applying the first inequality and using $`\log(1+\lambda)\le\lambda`$ yields

```math
\log\!\left(\frac{B\lambda}{1+\lambda}\right)
 \le \frac{\Delta(1+\lambda)^{b+2}}B.
```

Take $`\lambda=1/(t(b+2))`$. Since $`(1+\lambda)^{b+2}\le e^{1/t}\le t/(t-1)`$ for $`t>1`$, this contradicts the finite test.

For case 3 use $`D=\lceil c(k-1)\log(k-1)\rceil`$ and $`t=\log k`$. The left side of the finite test is $`\log k-2\log\log k+O_c(1)`$, and the right side is $`(2c+o(1))\log k`$. This proves the claim.

## Three colors for four-sets

Let $`k=4`$. Keep the maximum packing $`M`$ and suppose each of its faces is in at most three members of $`\mathcal F`$. We construct three covers. In each cover we start from all $`4m`$ packing faces, omit some of them and replace each omitted pair of marked faces at a packing member by one face covering the two corresponding private members. The colors label the three covers. We will save at least three faces per packing member **summed over the colors**.

Use one variable per unmarked face, including all four when $`d_C=0`$. When $`d_C=1`$ retain the marked face in every cover. When $`d_C=2`$ create one more variable for the pair of marked faces. Each variable is to receive one color. Omit the face or pair in the cover of that color only. A variable of either kind saves one face. At $`d_C=3,4`$ we schedule omissions of marked faces separately below.

For each nonpacked, nonprivate member ignoring those already hit by an always retained marked face, choose any two contacts. They belong to distinct packing members. Each contact either has a variable or uses a marked face at $`d_C\ge3`$. The latter type cannot occur at **both** chosen contacts if we choose the contacts appropriately. Indeed, if all contacts had that type, the member could not be in the top of any contacted packing member. A contact there at a marked face would give the unique private neighbor on that face. We would then have at least two choices at every contact in the simultaneous exchange above, a contradiction. Thus choose at least one contact with a variable.

Build a simple graph on the variables as follows.

1. If both chosen contacts have variables, join those variables by an edge.
2. Otherwise record the variable at the other contact's marked face. Each such marked face receives at most one record. The packed member and the private member already account for two occurrences.
3. At a packing member with four marked faces there are now at most four records. Each variable occurs at most twice across **all** its uses in steps 1 and 2. An unmarked face has at most two other occurrences and a variable for a marked pair has at most one other occurrence at each of its faces. At four records, partition them into two pairs of distinct variables and join each pair. Such a partition exists since no variable occurs three times. At three records join any two distinct variables. At fewer records add no edge.

The graph has maximum degree at most two, since each use of a variable costs at most one incident edge. Proper coloring ensures that in step 3 at most two records at a given packing member have any one color.

**Preventing the loss of a packed member.** For each $`C`$ with $`d_C=0`$ or $`2`$ require that its group of four or three variables, respectively, is not monochromatic. The groups are disjoint. Add one edge within each group, making maximum degree at most three after suppressing repetitions. We may choose these edges so that no component is a complete graph on four vertices.

Indeed, in any such component every vertex must have received an extra edge, so the additional edges there form a perfect matching and the original edges there form a four-cycle. Replace one added edge $`xy`$ by $`xz`$ with $`z`$ another variable of the same group. The vertex $`z`$ is outside the component since its other two vertices are endpoints of the other group's added edge. The change preserves the degree bound. It creates no new complete four-vertex component, since it would have to contain $`x`$ and its two original neighbors, each of which is still adjacent to $`y`$. Repeat until none remain. By [Brooks's theorem](https://www.cambridge.org/core/books/abs/topics-in-chromatic-graph-theory/brookss-theorem/854C6C31329CA1F88FA91417A1F645BC) there is a proper three-coloring. Components of maximum degree at most two also have such a coloring.

**Scheduling the remaining marked pairs.** For each marked face at $`d_C=3,4`$, forbid the color of the variable recorded there, if any. Each face has at least two available colors.

- When $`d_C=3`$ at least two colors each allow a pair. Otherwise at most $`3+1+1=5`$ face-color incidences would be available, whereas at least six are available. In two such colors omit one allowed pair per color. Together with the single unmarked variable this saves three.
- When $`d_C=4`$ each color allows a pair by step 3. Omit one allowed pair in every color. This also saves three.

In both cases at least one original face of $`C`$ is retained per color. For $`d_C=0,1,2`$ the variables save respectively four, three and three over the colors. Every packing member retains a face, every private member is covered, and every other member retains at least one of its two chosen contacts or has an always retained marked face. Duplications among repair faces can only help. Thus some cover has at most $`3m`$ faces.

For larger $`k`$ the multiplicity-three theorem follows by the link reduction. Here are the details. Take a point in the family and remove it from every member containing it to form the link. A face of the link has multiplicity at most three, as is seen by restoring the point. For a maximum link packing of size $`q`$, use a link cover of size at most $`(k-2)q`$ by induction on rank. Restore the point to its covering faces and also take the $`q`$ projected packing members themselves as faces. Any packing of the residual family extends by the $`q`$ lifted members, since their only faces avoiding the point are the projections just covered. The residual family has fewer members and inherits the multiplicity bound. Induction on its size at the same rank finishes the proof, starting with the empty family.

## Scope of the checks

The [finite checks](check_multiplicity.py) exercise the choices used by the proof. The unrestricted number of vertices, the large-rank conclusion and the existence of the three-coloring are justified by the written argument. There is no Lean verification of this supplement.
