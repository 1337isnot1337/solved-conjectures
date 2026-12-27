# Prescribed Tihany splits in antiprismatic thickenings

OpenAI Codex and Cinna Davis · 26 December 2026

**Theorem.** Let $`G`$ admit a fuzzy antiprismatic presentation in the sense of Chudnovsky, Fradkin and Plumettaz (CFP, class $`\mathcal T_3`$). For **each** choice of integers $`2\le s\le t`$ with
```math
\chi(G)=s+t-1>\omega(G)
```
there is a partition $`V(G)=S\mathbin{\dot\cup}T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$.

This is a case of the Erdős–Lovász Tihany problem, Problem 2 on p. 361 of <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>, <https://www.erdosproblems.com/628>. Exchanging the two sides covers the reverse ordering of the prescribed pair. The conclusion imposes no clique condition on either part. The result here concerns only CFP class $`\mathcal T_3`$.

For a *fixed* failed pair we first pass to a vertex-critical graph and normalise its mixed joins. In that graph, deleting the ends of **any** edge would cost two colours. We use the resulting colour partitions to count vertices, exchange classes, or construct colourings of ordinary Schläfli graphs with specified demands. In the last application the two directions of comparison will matter. A partition after deletion has to give a cheap ordinary cover, and ordinary covers before deletion have to give actual colourings.

The proof is in four parts, collected at <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-628-antiprismatic>.

* This part gives the reduction, the small transversals, the orientable case, the comparison lemmas and the list of remaining cases.
* **Three labels**, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/THREE.md>, treats transversals of size three.
* **Squares and three rigid families**, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/FOUR.md>, treats the two square constructions and families $`\mathcal F_4,\mathcal F_5,\mathcal F_7`$ at sizes four and five.
* **Schläfli supports**, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/FIVE.md>, treats the two remaining families, including multiplication of a leaf.

## 1. From a failed split to deletion of any edge

All graphs are finite and simple. We say that two vertices *see* each other when they are adjacent on the **complement** side. A graph is prismatic if each vertex outside any triangle sees exactly one member of the triangle. Its complement is antiprismatic. A triangle has no fourth common neighbour, an edge belongs to at most one triangle, each neighbourhood induces a matching with possible isolated vertices, and between disjoint triangles there is a perfect matching and no other edge. These facts follow at once by counting contacts with one triangle.

Here is the CFP definition in the convention we need. See §2 at <https://arxiv.org/pdf/1309.1020#page=3> and <https://arxiv.org/pdf/1309.1020#page=4>. In $`H=\overline G`$ the labels $`v`$ are replaced by nonempty independent sets $`X_v`$ called fibres. Between two fibres the join is complete or empty according to the adjacency of the labels, except on a matching of label pairs where it is mixed (some but not all edges are present). **Every** choice of full or empty on those pairs must give a prismatic graph on the labels. We take all the mixed joins as edges of the label graph $`B`$, the maximal resolution. A core label lies on a triangle of $`B`$. All label resolutions are prismatic. The graph $`H`$ on the copies need not be. A colour class in $`G`$ is a clique in $`H`$.

To see the equivalence with the four-vertex definition in CFP, a triangle and an exterior vertex with zero contacts in the complement give a claw in the original graph. Two or three contacts leave at most one edge there. Conversely a claw or a four-set with at most one edge gives exactly one of these violations in the complement.

CFP also specify which independent triples, or triads, may contain ends of an exceptional pair. This follows from the condition on all resolutions. If a triangle contained exactly one end, toggling the pair would leave the triangle in place but change the other end's number of contacts with it. Thus either neither end lies on a triangle or their only triangle contains both. Taking complements gives the stated triad condition.

**Lemma 1 (normal form).** In a counterexample for $`s,t`$ we may assume vertex criticality at $`k=s+t-1`$ and that every mixed join in $`H`$ is complete except for a rectangle $`A_u\times A_v`$, with
```math
 |A_u|+|A_v|>\max(|X_u|,|X_v|).
```
The other joins are uniform. A mixed edge of $`B`$ either has both ends off the core or joins two points whose only triangle is the same triangle.

**Proof.** Take a smallest induced subgraph still needing $`k`$ colours. A split there would extend by assigning leftover vertices arbitrarily. Drop empty labels, freeze pairs that have become uniform, and retain the matching of mixed pairs. Each remaining resolution is an induced subgraph of an allowed resolution. Hence it is prismatic. In particular deleting one mixed edge of $`B`$ cannot leave an exterior point without its contact with a surviving triangle. So no triangle contains exactly one end of that edge. Uniqueness of edge completion proves the last assertion.

For the reduction to a rectangle we follow Qian Peng and Peiwei Wu, <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L66-L72>. In a colouring, the palettes used on $`X_u,X_v`$ share at most $`m`$ colours, where $`m`$ is the matching number across the join in $`H`$. Any overlap up to $`m`$ can be realised by placing shared colours on matching edges and the remaining colours bijectively. Every exterior vertex sees each of the fibres uniformly because exceptional pairs are disjoint. Thus changing this bipartite graph while preserving $`m`$ preserves colourability in both directions. If a matching saturates the smaller side, complete the join and freeze it at that value. Otherwise take a minimum vertex cover of the join, of size $`m`$ by König's theorem, and fill all edges incident to it. This preserves $`m`$, contains all old edges and leaves exactly the claimed missing rectangle, with total side size $`|X_u|+|X_v|-m`$. These operations only delete edges in $`G`$. Since $`k`$ is unchanged, failure, vertex criticality and $`\omega(G)\lt k`$ all persist. The maximal resolution still has the all-choices property. $`\square`$

Choose a **representative** in each fibre outside its missing rectangle side whenever possible. If the representative of $`X_u`$ misses a copy of $`X_v`$ across a mixed join, then $`A_u=X_u`$. That copy therefore misses all of $`X_u`$. Every base triangle lifts on representatives, as at most one join is mixed and some edge of it exists. A copy at any of its labels sees at least one of the opposite representatives. If the copy lies on any triangle of $`H`$, it sees both opposite representatives. Indeed a mixed incidence there would force its triangle to project to this very triangle, and a missed representative would preclude any contact with that fibre. Every exterior label has its unique contact fixed, by Lemma 1.

Every triangle of $`H`$ projects to three distinct labels forming a triangle. An exterior label has one contact. A copy of a triangle label misses its own fibre but has at least one fixed opposite join. Hence every outside vertex of $`H`$ sees one or two members of the triangle. This proves that $`G`$ is claw-free and $`\alpha(G)\le3`$.

We use Gallai's bound that a vertex-critical $`h`$-chromatic graph with connected complement has at least $`2h-1`$ vertices. See Stehlík, Corollary 2, <https://pagesperso.g-scop.grenoble-inp.fr/~stehlikm/papers/Ste03.pdf#page=1>. For the version requiring minimality under all proper subgraphs, take a minimal $`h`$-chromatic subgraph just for this bound. Vertex criticality makes it spanning and its complement remains connected.

**If $`H`$ is triangle-free.** The strict gap now gives $`\alpha(G)=2`$, and $`k>s`$ since $`t\ge2`$. This is the case of Theorem 1.3 of Balogh, Kostochka, Prince and Stiebitz, <https://doi.org/10.1016/j.disc.2008.11.016>, <https://digitalcommons.imsa.edu/math_pr/2/>. Here is a direct argument. The factors of $`G`$ on the components of $`H`$ form a complete join, so chromatic numbers add and each factor is vertex-critical. Choose a noncomplete factor, possible since $`k>\omega(G)`$. Its chromatic number $`h`$ is at least three because vertex-critical graphs needing at most two colours are complete. Choose
```math
 \max(2,s-(k-h))\le p\le\min(s,h-1),\qquad q=h+1-p .
```
This integer interval is nonempty by $`s,t\ge2`$ and $`k=s+t-1`$. The nonnegative deficits $`s-p,t-q`$ sum to $`k-h`$. Supply them from the other factors by dividing the classes of an optimal colouring. Each union of classes needs as many colours as the number of classes in it, or the colouring could be improved.

The chosen factor has exactly $`2h-1`$ vertices by Gallai and the upper bound from deleting a vertex and colouring in classes of size at most two. Temporarily order its targets as $`p\le q`$. In its triangle-free complement the ends of an edge have disjoint open neighbourhoods. One end has degree at most $`h-1`$. Take it and $`2p-3\le h-1`$ of its nonneighbours there. In the original factor the chosen end needs a separate colour and the others need at least $`p-1`$. The remaining $`2q-1`$ vertices need at least $`q`$. This constructs the split, reversing the temporary ordering if needed.

Consequently $`H`$ has a dominating triangle, so is connected. Gallai now gives
```math
 n=|V(H)|\ge 2k-1.
```

**Lemma 2 (deletion).** For every edge $`xy`$ of $`G`$ we have $`\chi(G-\{x,y\})=k-2`$.

**Proof.** Every induced $`s`$-chromatic set leaves exactly $`k-s=t-1`$ colours by failure and subadditivity. Call a fibre small if its size $`q`$ is less than $`s`$. In a small fibre $`X`$ choose a copy with smallest exterior neighbourhood in $`G`$. These neighbourhoods are nested by Lemma 1, so its exterior neighbours are complete to $`X`$. There are at least $`k-q`$ of them by criticality, and by claw-freeness their independence number is at most two. They need at least $`\lceil(k-q)/2\rceil\ge s-q`$ colours since $`k\ge2s-1`$. Trim vertices one at a time to get a set $`Y`$ needing exactly $`s-q`$ colours. Then $`X\cup Y`$ needs $`s`$ colours and loses a colour upon removal of any $`x\in X`$.

All $`H`$-neighbours of $`x`$ are in the remainder. In a $`(k-s)`$-colouring there, a pair seeing $`x`$ at both ends could absorb $`x`$ and save a colour overall. A triple sees $`x`$ just once, since it avoids the entire fibre. Thus $`d_H(x)\le k-s`$ throughout small fibres. Two adjacent vertices of $`G`$ in small fibres, possibly the same fibre, now have at least $`n-2-2(k-s)\ge2s-3`$ common neighbours in $`G`$. Again their independence number is at most two. Adjoin an induced $`(s-2)`$-chromatic subset to the edge, using the empty set for $`s=2`$.

An edge meeting a larger fibre extends to an $`s`$-clique using that fibre in the uniform case, or the union of the two rectangle sides in the mixed case. In each case we have an $`s`$-chromatic set whose part away from the edge uses $`s-2`$ colours. Restoring that part to the remainder gives the upper bound $`k-2`$. The lower bound follows by restoring the endpoints as singletons. $`\square`$

## 2. What the residual classes must contain

We call a pair $`e=xy`$ of distinct nonadjacent vertices of $`H`$ a test. Label notation for a test means a choice of one representative at each label unless otherwise specified. Write
```math
 D_e=V(H)\setminus(N_H(x)\cup N_H(y)),\qquad
 \sigma_e=|D_e|-k .
```
Both endpoints belong to $`D_e`$. Use a partition after deletion into $`k-2`$ cliques of $`H`$, called residual classes. Every such class meets $`D_e`$, since otherwise it could be distributed between two fresh classes at $`x,y`$, saving one colour. This is Stiebitz's colour-class observation, as in CFP 3.1, <https://arxiv.org/pdf/1309.1020#page=5>, and their reference [12], <https://arxiv.org/pdf/1309.1020#page=23>. Thus
```math
 |D_e|\ge k>\alpha(H),\qquad
 \sigma_e=\sum_C(|C\cap D_e|-1),\qquad
 T_e=n-2k+2+r_e,                                      \tag{1}
```
where the sum runs over residual classes, $`T_e`$ counts residual triples and $`r_e`$ residual singletons. The last identity counts $`n-2`$ vertices. In particular an independent set outside $`D_e`$ needs distinct surviving neighbours in $`D_e`$ as class partners.

**Lemma 3 (intersection).** For tests $`e,f`$, suppose $`H[D_e\cup D_f]`$ has no triangle and every point of $`D_e\cap D_f`$ is isolated in $`H[D_e]`$. If at least one endpoint of $`f`$ is outside $`D_e`$, this is impossible.

**Proof.** A residual class for $`f`$ with two points of $`D_e`$ has a witness in $`D_f`$. If it is one of the two we contradict isolation, and otherwise the three form a triangle in the union. So $`|D_e|\le k-2+|f\cap D_e|\lt k`$. Compare CFP 3.9, <https://arxiv.org/pdf/1309.1020#page=7>. $`\square`$

**Lemma 4 (two disjoint triangles).** Take disjoint base triangles $`Pab,Qcd`$ matched by $`PQ,ac,bd`$. Test $`e=ad,f=bc`$. Let $`m`$ count the copies over $`P,Q`$ lying on triangles of $`H`$. Let $`R`$ be the fibre of the completion of $`PQ`$, empty if none. Then
```math
 m+\sigma_e+\sigma_f\le n-2k+|R|.                     \tag{2}
```
If $`R`$ is empty, it is impossible that on every base triangle avoiding $`P,Q`$ both ends of $`e`$ are exterior and see the same point. The same holds for $`f`$.

**Proof.** By the representative rule the $`m`$ copies avoid both sets. No copy of a selected label is in their intersection. A leaf sees its mate across the triangles, and every omitted copy sees at least one selected leaf. An exterior label missing all four sees $`P,Q`$ and conversely. This proves (2). Under the additional hypothesis each residual triple avoiding $`P,Q`$ contributes one to $`\sigma_e`$ by the fixed exterior contacts. There are at least $`T_e-m`$ such triples, contradicting (1) and (2). $`\square`$

Write $`\tau`$ for the fewest **labels** hitting every triangle of $`B`$. This never counts copies.

## 3. Transversals of size one or two

We show that a counterexample must have $`\tau\ge3`$.

**One label.** Choose a point hitting all triangles with all joins fixed. Two or more triangles through it guarantee this, and on a sole triangle choose the point away from its possible mixed edge. Let its fibre be $`X`$. If $`|X|=1`$, test any $`G`$-edge through it, which exists by criticality. No triple survives, contrary to (1). Otherwise test two copies of $`X`$. The set $`D_e`$ comprises $`X`$ and all fibres missing the hub. The latter labels split by which other point of a chosen hub triangle they see. Two adjacent labels in one part would give a triangle avoiding the hub. Hence $`H[D_e]`$ is bipartite with $`X`$ isolated.

Every triple meets $`D_e`$ just at the hub. Thus the residual pairs inside $`D_e`$ form a matching of size $`\sigma_e`$. By König's theorem a maximum matching there has size $`|D_e|-\alpha(H[D_e])>\sigma_e`$. Take an augmenting path. Neither end is in $`X`$, so each comes from a singleton or a pair with an outside point. Replacing the $`d`$ path pairs and the two end classes by $`d+1`$ pairs releases at most two outside points. Each sees both deleted copies. Put them with the deleted copies using two classes, a saving of one colour overall.

**Two adjacent labels.** Let $`p,q`$ be a minimum transversal. Each has a private triangle, one avoiding the other hub. Those triangles are disjoint since a shared point would give two contacts from the other hub. Apply Lemma 4 with $`P=p,Q=q`$. If $`R`$ is empty the last assertion applies vacuously. Otherwise let $`R=X_u`$, where $`pqu`$ is central. Both hubs lie on multiple triangles, hence all their copies count in $`m`$ and all joins at $`u`$ are fixed too.

The other neighbours of $`u`$ miss both hubs and are off the core, since any triangle at one of them would need a hub. They lift to an independent set, since two adjacent ones complete a triangle with $`u`$. Each sees one leaf on each private triangle. Seeing matched leaves would make a triangle missing the hubs. Divide these copies into $`Z_e,Z_f`$ according to which of the two tests they see at both ends. These contacts are fixed.

In the partition for $`e`$ let $`c`$ count central triples, $`l`$ pairs from $`R`$ to a hub, and $`h_e`$ pairs from $`R`$ to $`Z_e`$. Every triple uses a hub, central triples two. Pairs from $`R`$ to $`Z_f`$ lie inside $`D_e`$. Consequently
```math
 m\ge n-2k+2+r_e+c+l,\qquad |R|\le r_e+c+l+h_e+\sigma_e .
```
Together with (2) these give $`h_e\ge2+\sigma_f`$, and symmetrically $`h_f\ge2+\sigma_e`$. Choose a pair $`u'z`$ counted in $`h_e`$. If $`z'\in Z_f`$ were alone or paired outside $`D_e`$, replace its class and $`u'z`$ by $`u'z'`$ and two classes at the deleted endpoints. Put the former partner, if any, at an endpoint it sees and $`z`$ at the other. This saves a colour. As $`z'`$ is off the core, every such $`z'`$ must therefore use a pair inside $`D_e`$. They use distinct pairs, giving $`\sigma_e\ge|Z_f|\ge h_f`$, impossible.

**Two nonadjacent labels.** If a hub has a unique triangle, replace the hub by the point on it seeing the opposite hub. This reduces to adjacent labels. Thus both hubs have fixed joins. Write their triangles as
```math
 pc_i a_i\quad(i\in I),\qquad qc_j b_j\quad(j\in J),
```
indexed by the common neighbour of $`p,q`$ on each. The other leaf misses the opposite hub. Distinct centres $`c_i,c_j`$ miss each other since they have two common neighbours. For $`i\ne j`$ the two displayed triangles are disjoint, matched by $`pc_j,c_iq,a_i b_j`$.

If $`i\in I\setminus J`$ and $`j\in J\setminus I`$, omit $`p,c_j`$ in Lemma 4. Their edge has no completion by $`j\notin I`$. Every avoiding triangle is $`qc_\ell b_\ell`$ with $`\ell\ne i,j`$. The crossed pair $`c_i b_j`$ sees the same point $`q`$ on each, which is impossible.

Suppose then $`I\subseteq J`$ after relabelling. In $`D_{pq}`$ the hub fibres are isolated. Every other surviving label is off the core. At each shared index $`i`$ it sees $`c_i`$ or both $`a_i,b_i`$. It cannot miss two centres, since $`a_i b_j`$ for distinct indices would complete a triangle. With at least three shared indices any two such labels have a common neighbour, so cannot be adjacent. With two shared indices adjacent survivors would have to miss different centres. If $`j\in J\setminus I`$, each then sees an $`a_i`$ adjacent to $`b_j`$, so cannot see $`b_j`$ and must see $`c_j`$. Again $`D_{pq}`$ would be independent.

It remains that $`I=J=\{1,2\}`$. Test also $`c_1c_2`$. The centres have fixed joins since each lies on two triangles. The two closed sets are disjoint by the preceding trace and their union excludes every leaf, so contains no triangle. Lemma 3 gives the contradiction.

## 4. Orientable resolutions

An orientation assigns cyclic orders to the triangles so every matching between disjoint triangles preserves order. See Chudnovsky and Seymour, *Claw-free graphs I*, <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=3>. When restricting the labels and freezing joins we can only lose vertices and edges of the original maximal resolution. The result is prismatic. Each surviving pair of disjoint triangles retains its entire matching, so an orientation restricts. A transversal restricts by intersection. Nonorientability can disappear, and $`\tau`$ can drop. **We classify the resolution after Lemma 1** and make no assumption that an earlier decomposition survives.

Suppose $`B`$ is orientable. Apply I, 11.1–11.2, <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=25>. If $`B`$ is not three-colourable, failure of 3-substantiality means $`\tau\le2`$ (see <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=19>). The other possibilities are a ring of five, a mantled grid, or a cycle of triangles. If it is three-colourable, use a worn chain of triangle-free terms, rook graphs and canonically coloured paths of triangles. We treat these alternatives in turn.

### 4.1. Ring of five and mantled grid

Use the two constructions of I, §10, <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=24>.

In the ring, indices are cyclic modulo five. Write $`A_i,B_i`$ for the fibres over $`a_i,b_i`$. The triangles $`a_i a_{i+1} b_{i+3}`$ and edges $`a_i b_i`$ give fixed joins at all ring points, since each $`a_i`$ lies on two triangles and a change at a $`b`$ would need an $`a`$ partner. Let $`Z`$ lie over the exceptional attachment set and $`W_i`$ over the ordinary set at $`i`$. Put
```math
 U_i=A_i\cup W_i,\quad U=\bigcup_i U_i,\quad L=\bigcup_i B_i,\quad
 z=|Z|,\quad b=|L|,\quad r=k-z .
```
Both $`L,Z`$ are independent in $`H`$, and $`Z`$ sees exactly $`L`$. In $`U`$ edges go only between consecutive cells, with $`A_i`$ complete to both neighbouring cells. The neighbours of $`B_i`$ in $`U`$ are $`A_{i-2},A_i,A_{i+2},W_i`$. Thus among pairs in $`U`$ only consecutive $`A,A`$ pairs can use a third member from $`L`$, and $`A_{i-2},A_{i+2}`$ have completing group $`B_i`$. A $`W_i`$ point sees only $`B_i`$ in $`L`$, and neither neighbouring cell sees $`B_i`$. This permits arbitrary edges between consecutive $`W`$ sets.

Testing $`a_{i-1},a_{i+1}`$ gives exactly $`U_{i-1}\cup U_{i+1}\cup B_i\cup Z`$ as closed set. Hence
```math
 r-|U_{i-1}|-|U_{i+1}|\le |B_i|.                      \tag{3}
```
Delete two members of $`L`$. At least $`z`$ residual classes avoid $`U`$. Restrict the partition to $`U`$ to get at most $`r-2`$ singles and pairs. At most $`k-b`$ pairs involve $`W`$, as none can take any of the $`b-2`$ surviving members of $`L`$. Split one such pair if there is one. Now the number $`l`$ of classes is at most $`r-1`$, and the number $`h`$ of pairs involving $`W`$ at most $`k-b-1`$, also when none occurred since $`b\lt k`$.

Give each singleton at $`i`$ and each $`A_{i-2},A_{i+2}`$ pair a different member of $`B_i`$. They all avoid the independent set $`U_{i-1}\cup U_{i+1}`$, so there are at most $`l-|U_{i-1}|-|U_{i+1}|\le |B_i|-1`$ such requests by (3). Pair unused members of $`L`$ with $`Z`$ as far as possible. The resulting total is
```math
 l+\max(z,b-l+h)=\max(l+z,b+h)\le k-1,
```
a contradiction.

In the mantled $`3`$ by $`3`$ grid adjacency requires **different** row and column. Each cell lies on two permutation triangles. Attachments see exactly one row or one column. Each attachment group is stable, the row and column families miss each other and each family is triangle-free. Thus attachments are off the core and all grid contacts are fixed.

For each of the eighteen pairs in a common row or column, charge each grid copy outside $`D_e`$ one half and each attachment outside it one. Every class meets $`D_e`$, and a class with an attachment has size at most two. Total charge is at most $`|D_e|-2`$. A same-row test leaves its row, the attachments to the other rows and those to the unused column in $`D_e`$. Transpose this for columns. A cell occurs in six closed sets and an attachment in nine. Summing, each grid copy contributes $`12/2=6`$ on the left and six on the right, each attachment nine on both sides. The subtraction of $`36`$ is impossible. Compare CFP 6.5, <https://arxiv.org/pdf/1309.1020#page=13>.

### 4.2. Worn chains and rook terms

In a worn chain, use global colours modulo three. Between terms an edge can run only from an earlier colour $`i`$ to a later $`i+1`$, and is mandatory if either label is on a triangle. A triangle cannot cross terms. Two points in one term would have the same colour, and three terms would require both shifts one and two from the first to last. Mandatory cross contacts to core points are fixed by Lemma 1.

In a rook term adjacency means **same** row or column. After naming rows and columns modulo three its colouring is $`i+j`$. Indeed each row and column is rainbow, the next row must cyclically shift the first and the third is forced. Each label is on two triangles. For each cell $`y`$ take $`x=y+(1,1)`$ and $`z=y-(1,1)`$. The intersection of $`D_{xy}`$ with this term consists of the three fibres at $`x,y,z`$. The other two cells coloured like $`y`$ complete a rectangle with $`x,z`$. Their copies miss each other and $`y`$, see $`x,z`$ and have the same external neighbours as $`y`$. Thus they need distinct surviving partners over $`x,z`$. Writing $`w_v=|X_v|`$ and adding $`w_y`$, we find that the total weight of the colour of $`y`$ in the term is at most $`w_x+w_y+w_z-1`$. Sum over $`y`$. Each term vertex is counted three times on each side before the strict loss.

### 4.3. Internal cells of paths and cycles

Here are the rules from I used below, (P1)–(P7) at <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=5> and <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=6>, (C1)–(C6) at <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=7>. Write $`C_i`$ for their stable cells to distinguish them from fibres. A path has $`2p+1`$ cells starting at 1, coloured by index modulo three up to permutation. A cycle is the whole base, with $`N=2p\ge10`$ cells, $`N\equiv1\pmod3`$, indexed cyclically.

* Even cells have nonempty distinguished sets $`S_i`$. Of successive such sets at least one is singleton. The path end sets $`S_2,S_{2p}`$ are singleton. At distance at least two (and at most $`N-2`$ on a cycle) edges require distance two modulo three. At that residue they are mandatory except between odd cells two apart in either direction, or between two undistinguished even points.
* Odd cells split into $`L_i,M_i,R_i`$, with path end cells just $`R_1,L_{2p+1}`$. At even $`i`$, $`C_i`$ misses $`L_{i-1},R_{i+1}`$. Its undistinguished points miss both neighbouring $`M`$ sets and see exactly one end of every edge from $`R_{i-1}`$ to $`L_{i+1}`$.
* If $`S_i`$ is singleton, its point sees $`M_{i-1},R_{i-1},L_{i+1},M_{i+1}`$. Across these two sides the only edges form a perfect matching of $`R_{i-1}`$ with $`L_{i+1}`$. Also $`L_{i-1}`$ is complete to $`C_{i+1}`$ and $`R_{i+1}`$ to $`C_{i-1}`$. Each neighbouring $`M`$ is matched to the next distinguished set on that side when it exists. If $`|S_i|>1`$, $`R_{i-1}=L_{i+1}=\varnothing`$.

For $`p\ge2`$ every distinguished point lies on at least two triangles. Between consecutive distinguished sets a singleton sees every opposite point and its mate in the intervening $`M`$, giving triangles on both sides of an internal point. At a path end there is also an outer matched arm, or (P4) forces at least two opposite distinguished points and hence two inward triangles. Thus all distinguished joins are fixed.

Take a cycle or a path with $`p\ge3`$. Shift indices by an even amount so an internal even cell is 4 with neighbours at 2 and 6 among the even cells. Suppose $`w\in R_3`$. Then $`S_4`$ is singleton and $`w`$ has a mate $`v\in L_5`$. Take $`t\in S_2,u\in S_6`$. The pairs $`tw,uv`$ are nonedges and
```math
 N_B(w)\setminus\{v\}\subseteq N_B(u),\qquad
 N_B(v)\setminus\{w\}\subseteq N_B(t).
```
Indeed $`w`$ misses cell 2, all of 4 sees $`u`$, and in 5 its only possible neighbours besides $`v`$ are in $`R_5`$. If $`R_5`$ exists, $`S_6`$ is singleton and sees it. Farther path neighbours have indices $`1-3j`$ or $`8+3j`$, $`j\ge0`$, so see $`u`$ by the distance rule. In a cycle use indices 3 through $`N+2`$, the last representing 2. Farther possibilities are $`8+3j\le N+1`$, all seen by $`u`$. Outside a path term $`w,u`$ have identical neighbours by their colour and core membership. Reflection proves the other inclusion.

Restrict the fibres of $`w,v`$ to copies with a neighbour across their join, of positive sizes $`a,b`$. Each has a representative seeing the whole restricted opposite side by the rectangle rule. Test $`uv`$. Every restricted $`w`$-copy lies outside $`D_{uv}`$ and by the inclusion needs a distinct surviving $`v`$-copy there. Thus $`a\le b-1`$. The test $`tw`$ gives $`b\le a-1`$.

Consequently at every internal even cell the two arm sets $`R_{i-1},L_{i+1}`$ are empty. Put a nonsingleton distinguished set at 4 if one exists, otherwise any internal one. Both $`S_2,S_6`$ are singletons $`x,y`$. Test $`xy`$. Cells 3 and 5 are seen from 2 and 6 respectively, and 4 is seen by the distance rule. On a path, survivors within the term have indices $`i\le2`$ with $`i\equiv2`$ or $`j\ge6`$ with $`j\equiv0`$ modulo three. The other residues are seen at distance two modulo three from an endpoint. Within one side indices differ by multiples of three, across sides by at least four congruent to one, so no edges occur. Write the two endpoint colours in successor order as $`a,a+1`$. Earlier external survivors must have colour $`a+1`$, later ones $`a`$. No chain edge joins these survivors to each other or to the internal survivors.

On a cycle, 1 is seen from 6 at distance five. Among 6 through $`N`$, indices congruent to one are seen from 2 and those congruent to two from 6. This leaves only 2 and $`6,9,\ldots,N-1`$. The latter differ by multiples of three, and their distances from 2 range from 4 to $`N-3`$ congruent to one. This includes $`N=10`$. In either case $`D_{xy}`$ is independent, contradicting (1).

### 4.4. Consecutive short terms

For $`p=1`$ all triangles use the single distinguished point with a matched arm. For $`p=2`$ let $`b,u`$ be the distinguished points at 2,4 and $`z`$ the unique member of $`M_3`$. The triangles are $`bzu`$, the arms at $`b`$ on $`R_1,L_3`$ and those at $`u`$ on $`R_3,L_5`$. Indeed gaps three and four have no edges, only $`z`$ in cell 3 sees both hubs, and undistinguished even points miss $`z`$ and see only one end of each corresponding arm. Both arm families occur by (P4). The joins $`R_1,R_3`$ and $`L_3,L_5`$ are complete by (P6)(3). One triangle-containing term alone gives $`\tau\le2`$.

Otherwise choose consecutive triangle-containing terms, ignoring triangle-free ones. For the earlier take $`\epsilon=1`$, for the later $`\epsilon=-1`$. In either term at least two global colours $`a`$ permit a triangle with points $`x_i`$ of colour $`i`$ such that on every triangle of that term avoiding $`x_{a+\epsilon}`$, the point $`x_a`$ is exterior and sees the point of colour $`a-\epsilon`$.

With one hub either leaf colour works. Omitting the hub leaves no triangle, and omitting the opposite leaf leaves triangles seen at the hub. With two hubs take $`z`$ on the central triangle, since after omitting one hub all remaining triangles use the other. For a second choice take an outer leaf from $`R_1`$ or $`L_5`$. Their colours are those of $`u,b`$ respectively. One direction from a leaf colour to its own hub colour has shift $`\epsilon`$. Omit that hub. The opposite arms are seen at the inner leaf of the colour of $`z`$ by the stated cross joins. This works for either permutation of the cyclic order of colours.

Choose a common suitable $`a`$ and denote the later points by $`y_i`$. Omit $`x_{a+1},y_{a-1}`$, matched by an edge in no triangle. The crossed tests are $`x_a y_a`$ and $`x_{a-1}y_{a+1}`$. On avoiding triangles in the earlier term both ends of the first see colour $`a-1`$, and in the later term $`a+1`$. On triangles before or after both, the equal colours force the same contact. There are no intervening triangles. Lemma 4 finishes the proof that $`B`$ cannot be orientable.

## 5. Ordinary Schläfli comparisons

We use the integer round-up theorem of OpenAI Codex and Cinna Davis, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/ROUNDING.md>, §§1–2 with the classification proved there. The version used is <https://github.com/1337isnot1337/solved-conjectures/blob/22b6ec740f0937affc1b95a3a1619450488a6a99/research/erdos-628-antiprismatic/ROUNDING.md>.

Let $`\Sigma`$ be the **degree-ten** graph whose complement is the degree-sixteen Schläfli graph. On any induced support in $`\Sigma`$, let $`K(w),F(w)`$ be the minimum integral and fractional costs of covering demands $`w`$ by cliques, allowing all subsets. The theorem and linear programming duality give
```math
 K(w)=\lceil F(w)\rceil,\qquad
 F(w)=\max\{p\cdot w:p\ge0,\ p(C)\le1\text{ for every clique }C\}        \tag{4}
```
for every nonnegative integral $`w`$. Indeed colours in the degree-sixteen graph are precisely these cliques. Use zero demands outside the support. Cliques restrict to cliques, and prices extend by zero. Trim surplus by removing occurrences, splitting masses if needed. Integral occurrences of a label can then be assigned bijectively to its independent copies. We call this the **ordinary model**. Every use of (4) will be on such a model, including any explicitly specified zero coordinates.

In the double-six coordinates the points are $`a_i,b_i,c_{ij}=c_{ji}`$ for six indices and their unordered pairs. Each letter row is stable, opposite rows see one another at unequal indices, row points see pair points by incidence, and pair points see one another by disjointness. Each point is on five lines (triangles), its neighbours paired on them. An exterior point sees one member of a line. In particular nonadjacent points have five common neighbours.

For the three tiles of Preissmann, Robin and Trotignon (PRT), <https://arxiv.org/pdf/1910.11001#page=11> and <https://arxiv.org/pdf/1910.11001#page=12>, write row first. Split the indices into triples $`X=(x_i),Y=(y_i)`$ and put
```math
\begin{aligned}
 r(i,j)&=c_{x_i y_j},
 \\ (s(j,1),s(j,2),s(j,3))&=(a_{y_j},b_{y_j},c_{Y\setminus\{y_j\}}),
 \\ (t(1,i),t(2,i),t(3,i))&=(b_{x_i},a_{x_i},c_{X\setminus\{x_i\}}).
\end{aligned}
```
Within a tile adjacency requires and suffices to have different rows and columns. Between consecutive tiles $`r,s,t,r`$ a column sees the corresponding row and nothing else. For $`r`$ these statements follow by incidence and disjointness. Between $`s,t`$ the two opposite letter types see each other across the disjoint index triples, and their internal pair types are disjoint. This verifies the identification without a choice of symmetry of $`\Sigma`$.

**Lemma 5 (matching substitution).** Two independent groups, each uniform to every exterior vertex, can be replaced for integral clique partitions by two such groups of the same sizes, exterior contacts and matching number across the groups.

**Proof.** Place the classes using both groups on distinct edges of a maximum matching and assign remaining occurrences singly. Exterior members of each class still see every required member. This works in both directions and after any deletions outside the groups. $`\square`$

**Lemma 6 (two tests).** In one ordinary model let $`u_i,v_i`$ for $`i=0,1`$ be distinct labels with the crossed pairs $`u_i v_{1-i}`$ available. For fixed nonnegative integer $`a,b`$ put $`w_i=w-a\mathbf e_{u_i}-b\mathbf e_{v_i}`$, with $`\mathbf e`$ denoting unit vectors. It is impossible, for an integer $`q`$ and nonnegative integral demands throughout, to have both
```math
 K(w_i)\ge q,\qquad K(w_i-\mathbf e_{u_i}-\mathbf e_{v_i})\le q-2
 \quad(i=0,1).
```

**Proof.** Put $`d=a+b+2`$. Use $`d-1`$ copies of residual cover 0 and one of residual cover 1. Add $`b+1`$ pairs $`u_0v_1`$ and $`a+1`$ pairs $`u_1v_0`$. The deficits to $`d w_0`$ at $`u_0,v_0,u_1,v_1`$ were exactly $`b+1,a+1,a+1,b+1`$. The cost is at most $`d(q-1)`$. Divide by $`d`$ and use (4). $`\square`$

In applications we may save classes from a partition after a test. If there are $`h`$ saved classes, projecting the rest costs at most $`k-2-h`$. To use $`q=k-h`$ we must also lift covers with the tested copies present, at extra cost $`h`$. We do not transfer criticality to the model.

In particular an ordinary induced Schläfli model whose positive support has $`\tau\ge2`$ cannot realise our normalised failure. In the positive support there are two disjoint triangles, since if two triangles meet at a point there are no edges between the remaining pairs, and a triangle meeting both must contain the point. Thus a pairwise intersecting family has a common point. Take two edges of the matching between disjoint triangles and use the two other cross pairs on their four ends as tests. Apply Lemma 6 with $`a=b=0`$.

**Lemma 7 (one integer parameter).** Let $`j`$ range over a nonempty finite integer interval. Suppose $`c(j),w(j)`$ are affine, integral there with $`w(j)\ge0`$, and $`c(j)+K(w(j))\ge k`$ throughout, in a fixed ordinary model. Then at most two feasible price vectors suffice so that at each $`j`$ one satisfies
```math
 c(j)+p\cdot w(j)>k-1.                               \tag{5}
```
This also holds within any given family already satisfying the coverage assertion.

**Proof.** Existence at each $`j`$ follows from (4). For a fixed price the strict upper level set is a prefix, a suffix, the entire interval or empty. Take the longest prefix and longest suffix available, or a single full interval. $`\square`$

If a residual cover for a test $`u,v`$ projects for some $`j`$ at cost at most $`k-2-c(j)`$ on demands $`w(j)-\mathbf e_u-\mathbf e_v`$, the covering price there must satisfy $`p_u+p_v>1`$. Two tests whose four labels can be matched across the tests by ordinary edges cannot both exceed one under the same prices, by adding the two edge inequalities. Thus three pairwise such tests contradict Lemma 7. This last reasoning also applies if the projected classes include extra pairs on which the selected prices have separately been proved feasible.

## 6. Nonorientable resolutions and the list of cases

We have proved $`\tau\ge3`$ and nonorientability of the **current prismatic** $`B`$. The companion proof *Three labels* excludes $`\tau=3`$ directly. Assume henceforth $`\tau\ge4`$.

By Chudnovsky and Seymour, *Claw-free Graphs. II. Non-orientable prismatic graphs* (II), 2.2, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=4>, there is a rigid nonorientable prismatic graph $`J`$ from which $`B`$ is obtained by replicating off-core vertices into independent sets and then possibly deleting edges between off-core vertices. A triangle at a replica would project to one at its original point. All old triangles and all contacts with the core persist, up to copying. Thus $`\tau(J)=\tau(B)`$. The further passage to $`H`$ allows mixed joins as in Lemma 1. We retain arbitrary losses between off-core copies unless a stronger statement is proved.

**A transversal in the absence of a rotator.** We prove that every nonorientable prismatic graph with no induced rotator has a set of at most three vertices meeting every triangle. The argument adapts the twister analysis in II, proof of 7.2(1), (2) and (5), <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=16> and <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=17>.

Here is a way to recognise an induced rotator. At each vertex of a central triangle choose a pair of outside vertices forming a triangle with it. The three pairs are disjoint by unique contact. Between any two pairs the edges form a perfect matching, since a member of either pair misses the other pair's central vertex. Suppose there is an independent triple meeting all three pairs. Each chosen vertex sees its own mate and the unchosen vertex of each other pair. This accounts for all edges among the six, so they induce $`K_{3,3}`$. Each central vertex sees just its own pair among the six. These nine vertices induce a rotator.

By II, 6.1 and the definitions at <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=13>, a nonorientable prismatic graph with no induced rotator contains an induced twister. Its axis is an edge $`ab`$. Number the remaining vertices $`1,\ldots,8`$ cyclically. Their edges have cyclic distances one and four. Vertex $`a`$ sees the odd vertices and $`b`$ the even ones. We may swap $`a,b`$ when relabelling the cycle.

Let $`D`$ be the vertices outside $`\{a,b\}`$ missing both. Each $`d\in D`$ sees one vertex of each opposite pair on the cycle, by the four triangles at the axis vertices. Among those four neighbours two are consecutive, since an independent four-set on the eight-cycle alternates and includes opposite vertices. Suppose $`d`$ sees $`1,2`$. It misses $`8,3`$, since otherwise the edge from $`d`$ to $`1`$ or $`2`$ would lie in two triangles. Its cycle neighbours are therefore exactly $`1,2,4,7`$. In general the unique consecutive pair $`i,i+1`$ determines all four neighbours $`i,i+1,i+3,i+6`$ modulo eight. There is at most one such vertex $`d_i`$ for each $`i`$, by uniqueness of completion of the edge $`i,i+1`$. Call that index occupied.

Two occupied indices at cyclic distance three or four can be relabelled $`1,j`$ with $`j=4`$ or $`5`$. Each case gives a rotator with centre $`a,1,5`$, using the following pairs in central order.

* For $`j=4`$ take $`(3,7),(d_1,2),(d_4,4)`$. The independent triple is $`7,2,4`$.
* For $`j=5`$ take $`(3,7),(d_1,2),(d_5,6)`$. The independent triple is $`3,d_1,6`$.

Thus all occupied indices are at distance at most two from one another. At distance one or two, $`d_j`$ sees exactly one of $`i,i+1`$, so it misses $`d_i`$ by unique contact with the triangle $`d_i,i,i+1`$. Hence $`D`$ is independent.

Every triangle avoiding $`a,b`$ has the form $`d_i,i,i+1`$. Indeed, the contacts of $`a,b`$ with such a triangle are distinct, since otherwise its other two vertices would be adjacent in $`D`$. Relabel it as $`d_1,x,y`$, with $`x`$ seeing $`a`$ and $`y`$ seeing $`b`$. If it differs from $`d_1,1,2`$, then $`x,y`$ avoid $`1,2`$ by unique edge completion and avoid $`5,6`$ because $`d_1`$ misses both. At centre $`d_1,1,2`$ take the pairs $`(x,y),(a,5),(b,6)`$. The vertices $`x,5,b`$ are independent, since $`x`$ sees $`a`$ on $`a,1,5`$ and misses $`b`$. This would give a rotator.

If $`D`$ is empty, take $`a,b`$. If no two occupied indices are at distance two and $`D`$ is nonempty, take $`a,b`$ and the common endpoint of the occupied cycle edges. Otherwise relabel so that $`1,3`$ are occupied. Only $`2`$ can occur in addition. Now $`a,2,4`$ suffice. Every occupied cycle edge meets $`2`$ or $`4`$, so a triangle missing $`a,2,4`$ would have to be $`b,x,y`$. Every vertex of the cycle
```math
 7,\ d_1,\ 1,\ d_3,\ 3,\ 7
```
misses $`b`$, so sees exactly one of $`x,y`$. Adjacent cycle vertices cannot choose the same neighbour, since this would give a triangle avoiding $`a,b,2,4`$. This would two-colour an odd cycle, proving the bound. $`\square`$

**Application to $`J`$.** Since $`\tau(J)\ge4`$, the bound forces an induced rotator. Also $`J`$ has no wicket, because a wicket includes three vertices meeting every triangle (II, §5, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=10>). A square-forcer is a nonadjacent pair whose common nonneighbours form a stable set (II, §8, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=18>).

* With a square-forcer, rigidity, the rotator and the absence of a wicket give parallel-square or skew-square type by II, 8.2, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=19>.
* Without a square-forcer, rigidity and the rotator give membership in the menagerie by II, 10.1, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=25>.

In either case the thirteen families in II, §4, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=6> through <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=10>, suffice. They are the two square types, the two Schläfli types and $`\mathcal F_1,\ldots,\mathcal F_9`$. This argument bypasses the disputed isomorphism in the proof of II, 7.2(6), discussed by Ramin Javadi and Sepehr Hajebi, Theorem 9.3 and Remark 9.4, <https://arxiv.org/pdf/1608.07723#page=32>. For the corrected general list see also PRT after Theorem 3.2, <https://arxiv.org/pdf/1910.11001#page=7>.

The earlier operation of **multiplication** in the construction of $`J`$ has its own rule. New independent groups inherit all exterior contacts and carry integer indices injective within each group. Across groups with adjacent parents use equal indices, and with nonadjacent parents use unequal indices. We use the version of II at <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=5>, agreeing with PRT <https://arxiv.org/pdf/1910.11001#page=8>. In particular multiplying a pair of adjacent leaf ends produces a matching. Only one leaf is multiplied in the Schläfli construction of II, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=6>.

### 6.1. Six families of smaller transversal number

For any point $`x`$ of the full $`\Sigma`$, even an absent one, $`N_\Sigma(x)`$ intersected with a support hits every old triangle there. A triangle through $`x`$ supplies two neighbours, every other triangle one.

* In $`\mathcal F_1`$ (PRT <https://arxiv.org/pdf/1910.11001#page=16>) the two hubs suffice. On each remaining side there is a matching and an opposite vertex never sees both ends of an edge. The optional extra point has no contact away from the hubs.
* In $`\mathcal F_6`$ (PRT <https://arxiv.org/pdf/1910.11001#page=19>) use the **absent** $`r(1,3)`$ in the full graph. Its neighbourhood in the full graph intersects the retained support in $`r(3,1),r(3,2),s(3,3)`$. Adding $`r(1,1)t(1,2)`$ makes no triangle since all five common neighbours $`r(2,2),r(2,3),s(1,1),t(2,1),t(3,1)`$ are absent. Multiplying the adjacent pair $`r(3,3),t(3,3)`$ preserves this transversal. Each triangle projects to an old one and neither parent was used.
* In $`\mathcal F_8`$ (PRT <https://arxiv.org/pdf/1910.11001#page=21>) retain the central triangle of the rotator. Away from it the two remaining triples give a bipartition, still valid after separate multiplications of matched edges.
* In $`\mathcal F_9`$ (same page) project from the absent $`r(1,1)`$ to $`r(3,2),r(3,3),s(1,1)`$. These and the possible additional neighbours $`t(2,2),t(3,2)`$ of the new vertex are independent by the tile rules. No new triangle occurs.

For $`\mathcal F_2,\mathcal F_3`$ use PRT <https://arxiv.org/pdf/1910.11001#page=16>, <https://arxiv.org/pdf/1910.11001#page=17> and <https://arxiv.org/pdf/1910.11001#page=18>. In the different-row-and-column convention abbreviate $`s(i,j)`$ by $`ij`$. The four multiplied blocks $`12,13,21,31`$ form a square before multiplication. Three different blocks in a triangle would require two equalities and an inequality. Opposite blocks have no common neighbour outside the square. Thus all triangles project. The only permutation missing $`32,23,33`$ would use $`22,13,31`$. In $`\mathcal F_2`$ the required equal-index match between $`13,31`$ is expressly forbidden. In $`\mathcal F_3`$ point $`22`$ is absent.

It remains to check **exponentiation**, at centre $`33`$ in the first case and $`23,32`$ in the second. See II, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=5>, and PRT <https://arxiv.org/pdf/1910.11001#page=9> and <https://arxiv.org/pdf/1910.11001#page=10>. A leaf $`abc`$ at $`c`$ means neither $`a`$ nor $`b`$ belongs to any other triangle. They are replaced by independent sets inheriting their exterior contacts, joined by a matching. A third independent set sees only certain neighbours of $`c`$ among old vertices and exactly one end of each matched edge. All centres are retained and both replaced ends at each step avoid the three-point transversal.

Trace any final triangle avoiding the transversal backwards. If it misses the third set it projects by replacing new shore points by their parents, preserving contacts to the retained centres. If it uses the third set it cannot use both shores. With one shore and one old point, that old point would be a second common neighbour of a leaf end and $`c`$, impossible. With two old points both see $`c`$, contrary to prismacity of the final $`J`$, since those two contacts to the retained $`c`$ were preserved by all projections already performed. Hence an avoiding triangle would project all the way to the original one. This argument also permits the successive operations of $`\mathcal F_3`$ without presuming that an arbitrary intermediate graph is prismatic.

### 6.2. The remaining seven families

The companion proof *Squares and three rigid families* excludes the parallel square and skew square in §2, then $`\mathcal F_4,\mathcal F_5,\mathcal F_7`$ in §§3–5. Its §1 grid lemma also applies in *Schläfli supports*, which excludes the induced Schläfli family and the family with one multiplied Schläfli leaf. There the choice of a line in §1 either gives an ordinary model immediately or forces $`\tau\le5`$. Sections 2–4 handle the latter cases.

This exhausts the thirteen families, irrespective of overlaps. Each contradiction concerns the same normalised failure. Restoring deleted edges of $`G`$ and then discarded vertices can only preserve or increase the chromatic numbers of the two induced sides. This proves the theorem. $`\square`$

## 7. Prior work and scope

Qian Peng and Peiwei Wu, <https://doi.org/10.5281/zenodo.25025160>, treat the ordinary weighted Schläfli problem for $`s\ge3`$, further supports for $`s=2`$ and other special cases. See their double-six coordinates and Theorem 3 at <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L123-L158>, their homogeneous-clique and nonorientable results at <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L179-L224>, discussion of partial joins at <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L226-L257> and the weighted question at <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L454-L457>. Their reduction of a smallest claw-free counterexample, <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L66-L76>, has a separate three-clique-cover alternative.

The ordinary and disjoint-triple results of this project are recorded at <https://github.com/1337isnot1337/solved-conjectures/issues/546#issuecomment-8081077807> and <https://github.com/1337isnot1337/solved-conjectures/blob/6e7b63199cd1fe516a01301d4e4ecab77618fea8/research/erdos-628-antiprismatic/WEIGHTED.md>. OpenAI Codex developed the present proof, building on the project's earlier critical reduction, representative choices, weighted path, cycle, rook and three-coloured arguments. Section 2 uses Stiebitz's observation and a variant of the intersection argument in CFP 3.9. A related fractional argument for disjoint stable triples appears at <https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/double_critical_graph_conjecture/output.md#L75-L101>. Here Lemma 6 gives a direct comparison. The present result does not require an integer round-up theorem for mixed joins or an inference from a Tihany clique of unspecified size.

Lemma 2 would make the normalised counterexample double-critical. It is connected by vertex criticality and noncomplete by the strict clique gap. The abstract of M. Basheer Ahamed and I. Bagyam, <https://indianjournals.com/article/bpasms-29e-2-027>, claims a proof of the double-critical conjecture for $`k>5`$. The abstract of R. Dharmarajan and D. Ramachandran, <https://doi.org/10.1142/S1793830922501336>, claims a proof for graphs with a universal vertex and a deduction of the general conjecture. The argument here uses neither claim. Priority remains unresolved.
