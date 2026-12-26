# Three rows with exterior cliques

OpenAI Codex and Cinna Davis · 26 December 2026

This is the local part of *Tihany edges in claw-free graphs*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/CLAW-FREE.md>. We prove a statement about the chromatic number of the graph **including its exterior**. The internal graph alone may have a different chromatic number or even be colourable with as many colours as its clique number.

## 1. Proposition and notation

Let $`G`$ be a finite simple graph with $`k=\chi(G)>\omega(G)`$. Inside $`G`$ take an induced ordinary thickening $`H`$ of a three-cliqued claw-free trigraph $`T`$ with three nonempty strong rows $`A,B,C`$. Each label expands to a nonempty clique called its fibre. Strong adjacency and strong antiadjacency give complete and empty joins. Semiedges form a matching and give mixed joins, each with at least one edge and at least one nonedge. At label level a semiedge counts as both adjacency and antiadjacency. A triad consists of three pairwise antiadjacent labels. We also use the row names for the unions of their fibres, so $`H=G[A\cup B\cup C]`$.

The remaining vertices are partitioned into three possibly empty cliques $`X_A,X_B,X_C`$. For each row $`I`$, $`X_I`$ is anticomplete to $`I`$ and complete to both other rows. Edges between different $`X`$ sets are arbitrary. For an edge across two rows the exterior common neighbours are exactly the clique missing the third row.

**Local proposition.** Suppose $`T`$ belongs, up to permutation of the rows, to $`\mathcal{TC}_1,\mathcal{TC}_2,\mathcal{TC}_3`$ or $`\mathcal{TC}_5`$ of Chudnovsky and Seymour (CS), *Claw-free graphs V*, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=7>, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=8> and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=9>, with the near-antiprismatic convention of §3 of the main paper. Assume $`|V(T)|\ge4`$ and the following two conditions on **labels**.

* A set in one row is *homogeneous* if each other label is strongly complete or strongly anticomplete to the set. There is no such set of size at least two.
* Two nonempty subsets of different rows form a *homogeneous pair* if every label outside their union is strongly complete or strongly anticomplete to each separately. There is no such pair with at least one nonsingleton set.

Then $`G`$ has a Tihany edge, an edge $`xy`$ with $`\chi(G-\{x,y\})\ge k-1`$.

Each label in these four classes belongs to a triad. We use this on labels, with no assumption on individual copies. When permuting rows we permute the exterior sets with them. For related results on reduced thickenings see Chudnovsky, Fradkin and Plumettaz (CFP), §8, especially 8.4–8.8, <https://arxiv.org/pdf/1309.1020#page=19> and <https://arxiv.org/pdf/1309.1020#page=20>.

The internal graph $`H`$ is claw-free. The leaves of any claw would lie in distinct fibres. A centre sharing a fibre with one leaf would require mixed joins from that fibre to both other leaf fibres, contrary to the matching condition. With four distinct fibres the labels themselves would form a claw. See also CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=4>. We impose no claw condition on the exterior.

If an edge fails to be Tihany, deleting its ends leaves chromatic number exactly $`k-2`$, since restoring them costs at most two colours. In every $`(k-2)`$-colouring after deletion, **each colour meets the common neighbourhood of the ends**. Indeed a class missing it could be redistributed between the two restored ends, each vertex going to an end it misses, at a net cost of one colour. Consequently a clique of common neighbours suffices to prove an edge Tihany, since otherwise one common neighbour per colour together with the ends gives a $`k`$-clique. This is Stiebitz's observation and its consequence in CFP 3.1–3.2, <https://arxiv.org/pdf/1309.1020#page=5>.

Call a colour *free* if absent from the exterior. A nonfree colour used on a vertex of row $`I`$ occurs exactly once outside, in $`X_I`$, and nowhere else inside. Indeed the two other exterior cliques are complete to $`I`$, and $`X_I`$ is complete to the two other rows.

## 2. Two matching arguments

In the ordinary graph let $`S,T'`$ be disjoint nonempty cliques such that every other vertex is complete or anticomplete to each separately. For this section write $`D`$ for an indicated clique outside these two sets. Put $`m`$ equal to the maximum matching size in the bipartite graph of nonedges between $`S,T'`$. By König's matching and cover theorem,
```math
 \omega(G[S\cup T'])=|S|+|T'|-m,
```
since a clique leaves out a vertex cover of those nonedges and conversely. To recall the matching theorem, from the unmatched vertices of one side follow unmatched edges forward and matched edges back. No unmatched vertex of the other side is reached, by maximality of the matching size. The unreached first-side vertices and reached second-side vertices cover all edges and contain exactly one end of each matched edge and no other vertices.

Given colours on the two cliques, the colours occurring on both give a matching in the nonedges. Conversely any $`\ell`$ shared colours can be placed on any $`\ell`$ matching pairs, filling the other positions in each clique bijectively from its remaining colours. The palettes on the two cliques determine all exterior constraints. This is the matching idea of Peng and Wu, Lemma 2.2, <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L67-L73>. We apply it directly to the colouring after the two deletions.

**Test 1.** Suppose the vertices outside $`S\cup T'`$ complete to both form a clique $`D`$. Every actual edge $`xy`$ from $`S`$ to $`T'`$ is Tihany.

Otherwise take a $`(k-2)`$-colouring after deleting $`x,y`$. Let $`\ell`$ be the number of shared colours on the remaining two cliques. If $`\ell<m`$, add one common fresh colour to their two palettes and realize all $`\ell+1`$ overlaps on a matching of the original nonedges. This colours $`G`$ with $`k-1`$ colours. If $`\ell=m`$, every colour meets the remaining two cliques or $`D`$ by the common-neighbour observation. Thus
```math
 k-2\le |S|+|T'|-2-m+|D|\le\omega(G)-2,
```
again impossible.

**Test 2.** Let $`y`$ outside $`S\cup T'`$ see both cliques completely. Choose $`x\in S`$ incident with a cross nonedge if $`m>0`$, and any $`x\in S`$ otherwise. Suppose the common neighbours of $`x,y`$ outside $`S\cup T'`$ form a clique $`D`$ complete to both cliques. Then $`xy`$ is Tihany.

In a putative $`(k-2)`$-colouring after deleting $`x,y`$, an overlap of $`m`$ gives
```math
 k-2\le |S|+|T'|-1-m+|D|\le\omega(G)-2,
```
since $`D\cup\{y\}`$ extends a maximum clique on $`S\cup T'`$. Now suppose the overlap is $`\ell<m`$. Start with a maximum nonedge matching. If it misses $`x`$, switch the matched edge at a nonneighbour of $`x`$ in $`T'`$ to use $`x`$ instead. Such a nonneighbour must be matched or the matching could grow. Place the $`\ell`$ overlaps on matched pairs avoiding $`x`$. Place a colour used on $`T'`$ but absent from $`S\setminus\{x\}`$ on the mate of $`x`$, possible since $`|T'|>\ell`$. Fill the other positions preserving the palettes. This colour misses $`D`$, since $`D`$ is complete to $`T'`$, and its unique vertex in $`T'`$ misses $`x`$. It now contains no common neighbour of $`x,y`$, a contradiction.

## 3. Two colour exchanges

### A net with exterior cliques

Name the internal rows $`R_1,R_2,R_3`$ and the exterior cliques $`X_1,X_2,X_3`$. In each row specify a nonempty centre $`P_i\subseteq R_i`$. Suppose the edges between distinct rows are exactly all pairs between their centres. The private part $`R_i\setminus P_i`$ may be empty. Put $`r_i=|R_i|`$ and $`p_i=|P_i|`$. Number the rows so that $`r_1-|X_1|`$ is largest. **Every edge from $`P_2`$ to $`P_3`$ is Tihany.**

Fix a partition of the exterior into stable colour classes. Let $`s_i`$ count the singleton classes in $`X_i`$ and $`h`$ the classes of size at least two. We can extend the partition with at most $`q`$ free colours precisely when
```math
 F:=\sum_{i=1}^3\max(0,p_i-s_i)\le q,\qquad
 r_i-s_i\le q\quad(1\le i\le3).
```
The centres form one clique, and in each row the only available colours are its own singletons and the free colours. This proves necessity. Give the centres as many of their own singleton colours as possible and use distinct free colours on all remaining centre vertices. Fill the private parts independently from the colours still available in each row. This also works if an entire centre or row disappears on deletion.

Suppose an edge between $`P_2`$ and $`P_3`$ fails to be Tihany. Take a $`(k-2)`$-colouring after deleting its ends, with $`q`$ free colours. Keep its exterior partition, so $`k-2=q+h+\sum_i s_i`$. The common neighbours are the remaining centres and $`X_1`$. Every exterior class of size at least two must meet $`X_1`$, since it cannot occur inside. Thus $`|X_i|-s_i\le h=|X_1|-s_1`$. With the **original** row sizes we obtain
```math
 r_i-s_i=(r_i-|X_i|)+(|X_i|-s_i)
 \le r_1-|X_1|+h=r_1-s_1\le q,
```
where the last inequality holds because row 1 was untouched.

Restoring the ends increases $`F`$ by at most two. If its restored value were at most $`q+1`$, we could colour $`G`$ with $`k-1`$ colours. Hence $`F=q+2`$ after restoration, and $`s_2<p_2,\ s_3<p_3`$. Now
```math
 k=h+\sum_i s_i+F=h+\sum_i\max(p_i,s_i).
```
If $`s_1\ge p_1`$, the clique $`X_1\cup P_2\cup P_3`$ has size $`k`$. Therefore $`s_i<p_i`$ in all three rows. Also $`h=k-\sum_i p_i>0`$ since the centres together form a clique.

Split one exterior class of size $`d\ge2`$ into singletons. It meets $`d`$ distinct exterior cliques. Each affected singleton count rises by one and stays at most $`p_i`$ in its row. Thus $`F`$ drops by $`d`$ to $`q+2-d`$. Since the exterior now uses $`d-1`$ more colours, this is exactly the number of free colours available at total cost $`k-1`$. If $`d=2`$, all row bounds still hold with $`q`$ free colours. If $`d=3`$, every $`r_i-s_i`$ drops by one and at most $`q-1`$ free colours are needed. This contradicts $`\chi(G)=k`$.

### An exchange inside the third row

Take adjacent $`x\in A,\ y\in B`$ with identical neighbours in $`C`$. Write $`N_H[v]`$ for the closed neighbourhood of $`v`$ in $`H`$. Suppose
```math
 K=N_H[x]\cap N_H[y]\quad\text{is a clique}.
```
**If $`xy`$ fails to be Tihany in $`G`$, then**
```math
 \chi(H-\{x,y\})=\omega(H-\{x,y\})=|K|-2.
```
Thus any clique in $`H`$ of size at least $`|K|-1`$ avoiding both ends proves $`xy`$ Tihany.

Suppose $`xy`$ fails. In a $`(k-2)`$-colouring of $`G-\{x,y\}`$ every colour meets $`(K\setminus\{x,y\})\cup X_C`$. Any vertex of $`(A\cup B)\setminus K`$ must have a free colour, since a nonfree colour there could meet neither set. The clique $`(K\setminus C)\cup X_C`$ has size at most $`k-1`$. Its remainder after deleting the ends misses some colour, which must occur on $`z\in K\cap C`$. That colour is free, since its only possible exterior occurrence would be in $`X_C`$.

Suppose $`u\in C\setminus K`$ has a nonfree colour. Since $`x,y`$ have the same neighbours in $`C`$, the vertex $`u`$ misses both ends. Move its colour to $`z`$, leaving $`u`$ uncoloured. The only other occurrence is in $`X_C`$. Use the old colour of $`z`$ and one fresh colour on the restored $`x,y`$. The old class of $`z`$ had no exterior member and at most one companion in each of $`A,B`$. Put its possible $`A`$ companion with $`y`$. Indeed if it saw $`y`$ it would be in $`K`$ and see $`z`$. Similarly put its possible $`B`$ companion with $`x`$. At least one of these two classes can take $`u`$. Otherwise both companions exist and see $`u`$. Together with $`z`$ they form a stable triple, and $`u`$ also sees $`z`$ in its own row. This gives a claw in $`H`$. We have obtained a $`(k-1)`$-colouring of $`G`$, a contradiction.

Thus every internal vertex outside $`K`$ has a free colour. Every free colour occurs in $`K\setminus\{x,y\}`$. Restricting the colouring to $`H-\{x,y\}`$ therefore uses only the colours of this clique, proving the equality.

## 4. The line trigraph $`\mathcal{TC}_1`$

See CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=5> and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=8>. In the underlying simple graph three independent vertices of degree at least three meet every edge. Each edge is a label indexed by its row (the distinguished end) and its column (the other end). For any two rows the first has at most one column absent in the second. Incident edges are adjacent, strongly at any common end of degree at least three. Disjoint edges are strongly antiadjacent.

A column of two labels gives a Tihany edge by Test 1 on their fibres. There is an actual edge even if the join is mixed. The two fibres form a homogeneous pair in the graph since neither label can have another semiedge, and the only common neighbours outside them belong to the exterior clique missing the third row.

Hence assume each column has one or three labels. Every row has at most one private column and thus at least two full columns. Within the graph on the rows two distinct copies are now adjacent exactly when they share a row or column.

Take two full columns $`P,Q`$, counting all their copies, with $`|P|\le |Q|`$. Choose $`x\in A\cap P`$ and $`y\in B\cap P`$. Their neighbours in $`C`$ are exactly $`C\cap P`$, and $`N_H[x]\cap N_H[y]=P`$. The clique $`Q`$ avoids both ends. The third-row exchange of §3 proves that $`xy`$ is Tihany.

## 5. The circular interval trigraph $`\mathcal{TC}_2`$

See CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=6> and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=8>. The labels are points on a circle with a finite family of proper closed defining arcs, no two sharing an endpoint and no three covering the circle. Labels are adjacent exactly when some arc contains both, strongly so if one is interior to a witnessing arc. Three disjoint lines cover the labels and determine the rows. Each nonempty line is a point or a closed subarc of a defining arc. Thus the rows occur in three consecutive blocks in cyclic order.

There is an adjacency between different rows. Otherwise each row is homogeneous and some row has at least two labels. Choose a defining arc containing labels of different rows and, subject to this, **as many labels as possible**. Let $`u,v`$ be the first and last labels along it. They lie in different rows and the arc meets only these two rows. Indeed traversing three rows, or leaving a row and returning to it through another row, puts a whole intervening row strictly between the extremes. The first label would be strongly complete to this row, whereas its triad must meet that row.

No label off the segment from $`u`$ to $`v`$ in this arc is adjacent to both. Otherwise take the two witnessing arcs as well as the chosen one. We can cut the circle outside their union. With at least three defining arcs this follows by adding arbitrary distinct arcs up to three if needed. A single arc is proper. If there are just two defining arcs covering the circle, the endpoints of each are interior to the other since endpoints are distinct. Each induces a strong clique on its labels, precluding a triad anywhere. Thus in the linear order at the cut, a witness from the outside label to the farther extreme contains the whole chosen label segment and the extra label, contradicting maximality.

The intervening labels are strongly joined to one another and to both extremes. If $`u,v`$ are semiadjacent, their fibres form a homogeneous pair. The common neighbours outside them consist of the intervening fibres and the exterior clique missing the third row, a clique complete to both fibres. Apply Test 1. If the extremes are strongly adjacent, the same list together with the remaining copies of the extremes gives the entire common neighbourhood of any edge between their fibres. It is a clique, even if an extreme has a semiedge elsewhere. This proves the proposition for $`\mathcal{TC}_2`$.

## 6. The near-antiprismatic trigraph $`\mathcal{TC}_3`$

For the original description and the later correction see CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=7> and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=8>, CS VII, <https://web.math.princeton.edu/~pds/papers/claws7/paper.pdf#page=21> and <https://web.math.princeton.edu/~pds/papers/claws7/paper.pdf#page=31>, and the zero-index checks in §§3 and 6 of the main paper.

Write $`A_i,B_i,C_i`$ for the fibres of surviving $`a_i,b_i,c_i`$, with absent fibres empty. Both zeros survive, and at least two $`C_i`$ are nonempty. Each zero misses all positive labels outside its row. Between the two zero fibres there is a nonedge. An actual edge there would be Tihany by Test 1 with outside common clique $`X_C`$, so assume the join empty.

Every positive $`a_i`$ that survives requires $`c_i`$ to survive, since a triad through $`a_i`$ needs a $`C`$ label and $`a_i`$ sees every other $`C`$ label strongly. Likewise for $`b_i`$. Call a positive index *paired* if both $`a_i,b_i`$ survive. At a paired index their join is complete and $`C_i`$ is anticomplete to both. Indeed each of the three possible diagonal semiedges would require deletion of the third label. At an unpaired index a surviving positive $`A`$ or $`B`$ fibre may have a mixed join to its own $`C`$ fibre. All positive $`A,B`$ fibres are complete to all $`C`$ fibres of other indices. The only $`A`$–$`B`$ edges are now the complete joins at paired indices.

### At least two paired indices

For each paired index $`i`$ put
```math
 K_i=A_i\cup B_i\cup(C\setminus C_i).
```
This is a clique. For $`x\in A_i,\ y\in B_i`$, the two ends have the same neighbours $`C\setminus C_i`$ in the third row and $`N_H[x]\cap N_H[y]=K_i`$. Choose two paired indices $`i,j`$ with $`|K_i|\le |K_j|`$. Although these cliques may share vertices of $`C`$, $`K_j`$ avoids both ends. The third-row exchange of §3 proves that $`xy`$ is Tihany.

### At most one paired index

There is at most one unpaired positive $`a`$ label. Indeed if $`a_j,a_\ell`$ are two such labels, then $`\{a_j,a_\ell\}`$ and $`\{c_j,c_\ell\}`$ form a forbidden homogeneous pair in the trigraph. Both $`b_j,b_\ell`$ are absent, and any mixed contacts of the displayed labels stay within the pair of sets. The same argument holds for $`b`$.

Suppose an unpaired $`a_j`$ survives. Choose $`i`$ to be the paired index if present, and otherwise any other surviving $`C`$ index. Apply Test 2 to $`S=A_j,T'=C_j`$ and $`y\in C_i`$. The two cliques form a homogeneous pair in the graph. The vertex $`y`$ sees both completely. No $`B`$ vertex sees the chosen $`x\in A_j`$, and the only other possible $`A`$ fibres are $`A_0,A_i`$, both missing $`y`$. Thus the common neighbours outside the pair are exactly
```math
 (C\setminus(C_j\cup\{y\}))\cup X_B,
```
a clique complete to both. Interchange $`A,B`$ for an unpaired $`b`$ label.

If no positive $`a`$ or $`b`$ survives, the at least two $`c`$ labels form a forbidden homogeneous set. The only remaining possibility is a single paired index $`i`$ with no other positive $`a,b`$ labels. The centres
```math
 A_i,\qquad B_i,\qquad C\setminus C_i
```
are nonempty. Their private parts are $`A_0,B_0,C_i`$, respectively. These are exactly the contacts of §3, which gives a Tihany edge.

## 7. The sporadic trigraphs $`\mathcal{TC}_5`$

We give the incidences for both constructions of CS V, <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=8> and <https://web.math.princeton.edu/~mchudnov/claws5.pdf#page=9>. Write $`F_i`$ for the fibre of label $`i`$, empty on deletion. A pair written $`ij`$ denotes labels $`i,j`$. Only surviving labels are used.

### First construction

The rows are $`(1,2,3),(4,5,6),(7,8)`$, with either or both of $`3,4`$ deletable. Among $`1,\ldots,6`$ differences at most two give strong edges. In addition $`16`$ is strong, $`15,26`$ are strongly antiadjacent, $`14,36`$ are semi and $`25`$ is antiadjacent, possibly semi. Label $`7`$ is strongly joined to $`1,6`$ and misses the rest of the first two rows strongly. Label $`8`$ misses both those rows strongly.

If the join $`25`$ has an edge, apply Test 1 to $`F_2,F_5`$. It is a mixed join, and the outside common clique is $`F_3\cup F_4\cup X_C`$. We may therefore assume that $`25`$ is empty.

If $`4`$ survives, use Test 2 with $`S=F_4,T'=F_1`$ and $`y\in F_2`$. The pair $`14`$ is semi, so the two fibres are homogeneous to all other vertices separately. The common neighbours outside the pair are $`(F_2\setminus\{y\})\cup F_3\cup X_C`$, a clique complete to both. This is where emptiness of $`25`$ is needed. If only $`3`$ survives among $`3,4`$, reflect by exchanging $`1,6`$, $`2,5`$ and $`3,4`$, and exchanging the first two rows and their exterior cliques. If neither survives the centres are $`F_1,F_6,F_7`$, with private parts $`F_2,F_5,F_8`$. Section 3 applies.

### Second construction

The rows are $`(1,2),(3,4,5,6,9),(7,8)`$. Only $`3,4,5,6`$ may be deleted. The strong cross edges are $`19,18,23,67,89`$, the prescribed semiedges are $`13,68`$, and $`24,57`$ have arbitrary status. All other cross pairs are strongly antiadjacent. In the surviving trigraph $`2`$ has a neighbour among $`3,4`$, and $`7`$ has a neighbour among $`5,6`$. If $`4,5`$ both survive, $`24,57`$ are adjacent.

If $`24`$ has any edge, its two fibres form a homogeneous pair even if the join is complete, since neither has another variable contact. Their outside common clique is $`F_3\cup X_C`$, and Test 1 applies. Otherwise $`3`$ must survive by the neighbour condition at $`2`$. Use Test 2 with $`S=F_3,T'=F_1`$ and $`y\in F_2`$. The semiedge $`13`$ gives the homogeneous pair, and the common neighbours outside it are $`(F_2\setminus\{y\})\cup X_C`$, a clique complete to both. This works for every allowed status of $`57`$.

These cases exhaust the proposition. $`\square`$
