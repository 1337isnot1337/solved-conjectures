# Three labels meeting all triangles

OpenAI Codex and Cinna Davis · 26 December 2026

This part proves the three-label case of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/THICKENINGS.md>. References to Lemmas 1–7 and equations (1)–(5) are to that paper. We work in its normalised failure, with **nonorientable prismatic** resolution $`B`$ and $`\tau=3`$. Only §6 uses equation (4) of the main paper, deduced there from the ordinary Schläfli rounding theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/ROUNDING.md>.

Call the three labels of a minimum transversal hubs. Each has a private triangle containing neither of the other two, by minimality. All unqualified contacts and triangles are in $`B`$. In statements about $`H`$ and $`D_e`$ a label denotes its fibre unless a copy is specified. We consider possible shapes in order, so a change of transversal can return us to a case already excluded.

## 1. The transversal is a triangle

Write it as $`p_1p_2p_3`$ with fibres $`P_i`$. Each lies on multiple triangles, so has fixed joins. Group the other points according to their unique contact $`p_i`$. Each group induces a matching with possible isolates. Call a matching edge an arm. All three groups have arms. Between arms in different groups the two ends match bijectively, by the matching of the triangles through the two hubs.

Sign the ends of every arm oppositely so matches between groups always have opposite signs. Start with one arm of group 1, and propagate to groups 2 and 3. Equal signs joined between those two groups would have a common neighbour on the starting arm and form an avoiding triangle. Now propagate back from a fixed arm of group 2 to the remaining arms of group 1. The same obstruction using group 2 verifies the matches to group 3, then using group 3 verifies those to all of group 2. An isolate sees one end on every arm in each other group. All ends so seen have the same sign, since ends of opposite signs from those two groups see each other. Give the isolate the opposite sign. Isolates of the same sign in different groups share an arm neighbour in the third group and therefore cannot be adjacent.

Let $`A_i,B_i`$ denote the positive and negative copies in group $`i`$, and $`A,B'`$ their respective unions. Both unions are independent in $`H`$. Each arm representative sees all opposite-sign copies in the other groups by fixed exterior contacts. Test two positive arm representatives in groups 1 and 2. Then $`D_e=A\cup P_3`$. Include the two deleted singletons in the partition. Exactly $`k-|A|`$ classes avoid $`A`$ and must use $`P_3`$. Since $`(A\setminus A_3)\cup P_3`$ is independent of size less than $`k`$, some $`A_3`$ copy uses no $`P_3`$ in its class. It has at most one partner, necessarily negative.

A negative copy in a class avoiding $`A`$ would have to form a $`B_3,P_3`$ pair. Re-pair that $`P_3`$ with the chosen $`A_3`$ copy. Put the former partner of the latter, if any, at a deleted endpoint it sees, possible since it is outside $`D_e`$. The $`B_3`$ copy sees both endpoints and takes the other. This saves a class. Hence each negative needs a distinct positive other than the deleted endpoints, so $`|B'|\le |A|-2`$. Reversing signs is contradictory.

## 2. The transversal is a path

Let the path be $`p,r,q`$ with centre $`r`$. Write the private triangles at the ends as
```math
 P_i=p a_i b_i\ (i\in I),\qquad Q_j=q a_j c_j\ (j\in J),
```
indexed by the common neighbour of $`p,q`$ on each. The other leaves miss the opposite hub. All the leaves miss $`r`$, since it already sees the incident hub. A private triangle $`rxy`$ is disjoint from them and $`x,y`$ miss $`p,q`$. For $`i\ne j`$, the matching from $`P_i`$ to $`Q_j`$ is $`p a_j,q a_i,b_i c_j`$. The points $`a_i,a_j`$ must see opposite ends of $`xy`$, since otherwise the other end sees $`b_i,c_j`$, making a triangle avoiding all hubs.

If $`pr`$ has no completion, match $`P_i`$ to $`rxy`$ by $`pr,a_i x,b_i y`$. Omit $`p,r`$ in Lemma 4. On every avoiding triangle $`Q_j`$ the crossed test $`b_i x`$ is exterior and sees the same point, namely $`a_i`$ if $`j=i`$, and $`c_j`$ otherwise by the opposite-end rule. This is impossible. By symmetry $`qr`$ also has a completion. All three hubs now have fixed joins.

If $`i\in I\setminus J`$ and $`j\in J\setminus I`$, omit $`p,a_j`$ on $`P_i,Q_j`$. Their edge has no completion, since $`a_j`$ misses $`r`$ and a private completion puts $`j`$ in $`I`$. The test $`a_i c_j`$ sees $`q`$ on every remaining triangle through $`q`$, including the one with $`r`$. On a private triangle at $`r`$ it sees the same end by the opposite-end rule. Neither member of the test belongs to an avoiding triangle. Lemma 4 excludes this case.

Take $`I\subseteq J`$ by symmetry. Choose $`i\in I`$ and $`j\in J`$ different from $`i`$, possible since $`I=J=\{i\}`$ would give the transversal $`r,a_i`$. Use $`e=q b_i,f=p c_j`$. Both endpoints of $`f`$ are outside $`D_e`$ by fixed hub joins. The union excludes $`r`$ and all common neighbours of $`p,q`$, hence contains no triangle.

An intersection point $`z`$ misses $`p,q,b_i,c_j`$. In particular it is exterior to both selected triangles by the fixed hub joins, so sees $`a_i,a_j`$ even if some leaf joins are mixed. It must see $`r`$, since otherwise its contact on $`rxy`$ would close an avoiding triangle with one of $`a_i,a_j`$. It is off the core, since the only possible triangle through it would be private at $`r`$, contradicting the opposite-end rule.

If $`w\in D_e`$ sees $`z`$, it misses $`r,a_i,a_j`$ even in $`B`$, as $`z`$ is off the core. It misses $`q`$ as well. Thus it sees $`c_i,c_j`$ on $`Q_i,Q_j`$, and one end of $`xy`$. The two $`c`$ points see opposite ends of $`xy`$, again giving an avoiding triangle. This proves isolation in $`D_e`$, so Lemma 3 applies.

## 3. The only edge is $`pq`$

Let $`r`$ be the isolated hub. It lies on at least two triangles, or replacing it by the contact of $`p`$ on its sole triangle gives a previous shape. Write
```math
 P_i=p a_i b_i,\qquad Q_j=q c_j d_j,\qquad R_l=r x_l y_l,
```
where $`a_i,c_j`$ see $`r`$, and $`x_l`$ sees $`p`$, $`y_l`$ sees $`q`$. The exceptional possibility for an $`r`$-triangle is $`ruw`$ with $`u`$ seeing both $`p,q`$. Call it special. Such $`u`$ completes $`pq`$, and conversely any completion of $`pq`$ sees $`r`$, though $`ru`$ need not lie on a triangle. Include $`pqu`$ whenever present.

Call a nonspecial $`R_l`$ matched if $`x_l=a_i,y_l=c_j`$ for some $`i,j`$. The private $`P_i,Q_j`$ are disjoint by $`pq`$. Their matching besides $`pq`$ is $`a_i d_j,b_i c_j`$ unless $`a_i c_j`$ is present, which gives a matched triangle through $`r`$ and the other edge $`b_i d_j`$. A nonspecial $`R_l`$ meets $`P_i`$ only if $`x_l=a_i`$, because $`b_i`$ misses $`r`$ and $`y_l`$ misses $`p`$. Otherwise the matching is $`p x_l,a_i r,b_i y_l`$. Likewise when $`y_l\ne c_j`$ it is $`q y_l,c_j r,d_j x_l`$ from $`Q_j`$.

If neither special nor matched triangles occur these matchings orient $`B`$. In the displayed orders the disjoint $`P,Q`$ and $`P,R`$ matchings are odd, the $`Q,R`$ matchings even. Reverse the orders of $`Q,R`$. A possible $`pqu`$ needs to match only the $`R`$ triangles, in the order $`x_l,y_l,r`$, so reverse $`pqu`$ too. Within a family triangles meet and impose no condition. This contradicts nonorientability. A special triangle excludes a matched one, since $`w`$ sees every $`b_i,d_j`$ by matching to the private arms and an edge $`b_i d_j`$ would complete an avoiding triangle with $`w`$.

Let $`B_0,C_0`$ be nonhub points seeing just $`p`$, respectively just $`q`$, among the hubs, and $`Z`$ those seeing none. Each of $`B_0,C_0`$ is independent, since a private triangle through either hub needs one leaf seeing $`r`$. All $`Z`$ points are off the core. With fixed hub joins,
```math
 D_{pr}=p\cup r\cup C_0\cup Z,\qquad D_{qr}=q\cup r\cup B_0\cup Z .
```
The union contains no triangle, since it includes no nonhub seeing $`r`$ or both $`p,q`$. The intersection consists of $`r,Z`$. If $`Z`$ is independent and misses one of $`B_0,C_0`$, it is isolated with $`r`$ in the corresponding set. Lemma 3 applies with one endpoint outside and the shared endpoint $`r`$ inside.

### 3.1. A matched triangle

Take $`a=x_1,c=y_1`$ with other private leaves $`b,d`$. Then $`bd`$ is an edge. A point $`z\in Z`$ sees either $`b,c`$ or $`a,d`$, by its contacts with the three triangles. In the first case it sees every $`x_l`$ for $`l\ne1`$, since $`b`$ sees $`y_l`$ and $`z`$ cannot see adjacent points. In the second it sees all those $`y_l`$ since $`d`$ sees $`x_l`$. The joins at $`r,a,c`$ are fixed.

**Exactly two triangles at $`r`$.** Test $`e=x_1x_2,f=qr`$, using the representatives of §1 of the main paper at $`x_2`$ and $`q`$. The union of the closed sets misses $`p`$ and $`y_1`$. It misses all triangle-bearing copies of $`y_2`$, since those see the selected $`x_2`$ and $`r`$. This qualification allows a mixed $`x_2,y_2`$ join. Thus no realised $`R`$ survives and neither does any $`Q`$ meeting one of them. Any remaining $`Q_j`$ has $`d_j`$ seeing $`x_1`$ by matching and $`q`$ by a fixed join, since $`q`$ then has a second triangle. No $`P`$ or $`pqu`$ survives.

In $`D_f`$ there are only $`q,r,B_0,Z`$ and possibly copies of $`d`$ missed by the chosen $`q`$. Indeed $`q`$ could lose contact only on its sole triangle and $`c`$ is fixed. Such missed copies miss the whole $`q`$ fibre and see $`x_2`$. Every $`Z`$ point sees one of $`x_1,x_2`$, and $`r`$ sees both. Thus the intersection lies in $`q,B_0`$. Any intersection point in $`B_0`$ sees $`y_1,y_2`$, being exterior to both $`R`$ triangles and missing $`x_1,x_2`$. It therefore misses $`Z`$, whose members each see at least one of $`y_1,y_2`$. It also misses $`d`$, since $`d y_1`$ already has completion $`q`$. These points and the $`q`$ copies are isolated in $`D_f`$. Both endpoints of $`e`$ are outside $`D_f`$ by $`r`$. Use Lemma 3 with the sets interchanged.

**At least three triangles at $`r`$.** A $`z`$ seeing $`b,c`$ misses $`C_0`$. A neighbour there would have to see all $`y_l`$ for $`l\ne1`$, as it cannot share an $`x_l`$ with $`z`$. Its edge to $`q`$ would have two completions. Symmetrically a $`z`$ seeing $`a,d`$ misses $`B_0`$. Also a second private $`Q_j`$ rules out the first type of $`z`$. Indeed $`b c_j`$ forces it to see $`d_j`$, and some $`l\ne1`$ has $`y_l\ne c_j`$, giving $`d_j x_l`$, impossible. Interchange $`p,q`$ for the other type.

If each of $`p,q`$ has just the matched private arm and $`pqu`$ is absent, $`rac`$ hits all triangles and §1 applies. If $`pqu`$ is present, test $`pc,qa`$. All four labels are fixed. A common survivor would miss $`p,q,a,c`$, hence see both $`b,d`$, forming an avoiding triangle. The union misses $`u,r,b,d`$, so contains no triangle. Apply Lemma 3.

Otherwise assume $`q`$ has two private arms. Only the type seeing $`a,d`$ remains in $`Z`$, so $`Z`$ is independent by the shared neighbour and misses $`B_0`$. Use $`pr,qr`$ as above. If $`p`$ can lose an incidence it is only to $`b`$, so $`D_{pr}`$ can gain only copies already in $`B_0\subset D_{qr}`$. The union is unchanged and the enlarged intersection is isolated in $`D_{qr}`$ since $`B_0`$ is independent and misses $`Z`$. The endpoint $`p`$ is outside $`D_{qr}`$, and Lemma 3 applies.

### 3.2. A special triangle

All hubs have fixed joins. Each $`z\in Z`$ sees $`u`$ by $`pqu`$, so $`Z`$ is independent. There is no matched triangle. Each $`z`$ sees either all $`a_i,c_j`$ or all $`b_i,d_j`$. For example seeing one $`b_i`$ excludes every $`c_j`$, forcing all $`d_j`$ and excluding every $`a_i`$.

If only the first type occurs, every $`B_0`$ point sees $`w`$ on $`ruw`$, since it sees $`p`$ and cannot also see $`u`$ (the edge $`pu`$ already has completion $`q`$). As $`w`$ sees every $`d_j`$, that point cannot see any $`d_j`$ and must see each $`c_j`$ on $`Q_j`$. It cannot see $`z`$ by the common neighbour. The symmetric assertion holds for $`C_0`$. Use $`pr,qr`$.

Otherwise choose $`z`$ seeing all $`b_i,d_j`$ and a nonspecial $`R_l`$, which exists by the number of $`r`$-triangles. If $`z`$ sees $`x_l`$, every $`c_j`$ must equal $`y_l`$, since otherwise $`d_j x_l`$ is an edge. There is just one $`Q_j`$. Replace $`q`$ in the transversal by $`y_l`$. The only edge is now $`r y_l`$ with $`p`$ isolated, and $`pqu`$ is matched in the new notation. Indeed $`u`$ occurs on the private $`ruw`$ and $`q`$ on the private $`y_l q d_j`$. This is §3.1. If $`z`$ sees $`y_l`$ interchange $`p,q`$.

## 4. An independent transversal forces a grid

Now **every** minimum transversal is independent. Let it be $`T=\{1,2,3\}`$, with $`i,j,h`$ distinct indices. Each hub is on at least two triangles or we can replace it by another hub's contact on its only triangle. Thus all hub joins are fixed.

Among nonhubs let $`U`$ see all hubs, $`L_i`$ miss just $`i`$, $`S_i`$ see just $`i`$, and $`Z`$ see none. Each triangle has exactly one hub. Projecting the other two hubs shows that the triangles at $`i`$ are precisely of the forms
```math
 i\,u\,s_i(u)\quad(u\in U,\ s_i(u)\in S_i),\qquad
 i\,l_j\,l_h\quad(l_j\in L_j,\ l_h\in L_h).
```
Call these spokes and split arms, and let $`A_i`$ be the centres $`u`$ of spokes at $`i`$. Every edge between two $`L`$ groups completes a split arm by their common hub. Each such pair of groups is joined by a matching, by uniqueness of completion. Within one $`L`$ group, between $`U`$ and $`L`$, and within $`U`$, any edge would have two common neighbours. Each $`S_i`$ is independent by the list of triangles. No $`S_i`$ sees an $`L_j`$ for $`j\ne i`$ since they share $`i`$ and cannot form a listed triangle.

Every core $`l_i`$ sees all $`S_i`$ by projecting onto its split arm, whose other leaf and hub both miss $`S_i`$. Similarly $`s_i(u)`$ sees all $`S_j`$ except $`s_j(u)`$ when present, by projection onto the spoke. These contacts are exterior to triangles and fixed.

Two adjacent points in $`Z`$ would see disjoint independent sets on the core, since neither is on a triangle. Each chooses one nonhub on every triangle. Together they cover the nonhub core, giving with $`T`$ a three-colouring of the core. This orients the base by colour order, since every matching of disjoint triangles acts on colours by a derangement, necessarily even. Thus $`Z`$ is independent, and $`D_{jh}=T\cup Z\cup S_i`$ forces $`S_i\ne\varnothing`$ by (1).

Three distinct representatives of $`A_1,A_2,A_3`$ would give three mutually adjacent spoke leaves missing $`T`$. An off-core point of $`S_i`$ likewise precludes distinct representatives of $`A_j,A_h`$.

### 4.1. Two uses of Lemma 3

For a core $`l_i\in L_i`$ let $`e=i l_i`$. By the fixed contacts,
```math
 D_e=i\cup L_i\cup S_j\cup S_h\cup\{z\in Z:z\text{ misses }l_i\}.
```
Here the last contact is fixed as $`l_i`$ is core and $`z`$ off the core. Compare first with $`f=jh`$. The union misses $`U,L_j,L_h`$ and contains no triangle. The intersection is $`i`$ and the displayed $`Z`$ points. The endpoint $`i`$ **is** in $`D_f`$, whereas both $`j,h`$ are outside $`D_e`$. Thus it is impossible that no $`z`$ misses $`l_i`$. It is also impossible that $`L_i`$ is singleton and every such $`z`$ misses $`S_j,S_h`$, since then the intersection is isolated in $`D_e`$. The assertion about missing both $`S`$ groups holds if $`l_i`$ has neighbours in both other $`L`$ groups. Such a $`z`$ must see both neighbours, which in turn see every point of the corresponding $`S`$ groups. The singleton hypothesis is separate.

Second, if $`l_j,l_i,l_h`$ form a path, compare $`e`$ with $`j l_j`$. The union misses $`U,h,L_h`$ and has no triangle. Its intersection is $`S_h`$, since each $`z`$ sees exactly one of $`l_i,l_j`$. These $`S_h`$ points miss $`i,L_i`$ and every surviving $`z`$ in $`D_e`$ since it sees $`l_h`$. Both opposite endpoints are outside $`D_e`$. Therefore an edge between $`S_j,S_h`$ is necessary to avoid isolation.

### 4.2. The split arms

Call $`i`$ active if some split arm uses hub $`i`$.

* With none active, every $`A_i`$ has size at least two. Hall's theorem and the absence of three distinct representatives force their union to have size two. This gives a two-point transversal.
* With just $`i`$ active, $`A_j,A_h`$ have size at least two. Nonempty $`S_i`$ forces $`A_i`$ nonempty by the off-core observation. Hall again gives two centres, which with $`i`$ form a nonindependent transversal.
* With just $`j,h`$ active, disjoint split arms at these hubs would match the hubs to opposite $`L_i`$ points and the remaining leaves to one another, making an $`i`$ arm. Hence all such arms meet in one $`l_i`$, and there is one of each by the matchings. Their other leaves $`l_j,l_h`$ are alone in their groups. Another $`L_j`$ point must see $`l_i`$ or $`l_h`$ on the $`j`$ arm, either using an already occupied match or making an $`i`$ arm. The same holds for $`L_h`$. Now $`|A_i|\ge2`$ and $`A_j,A_h`$ are nonempty. If $`A_j\cup A_h=\{u\}`$, then $`i,u,l_i`$ is a forbidden transversal. Otherwise Hall gives two centres in total, both at $`i`$. Neither $`S_j`$ nor $`S_h`$ has an off-core point by the distinct representative obstruction. Any $`z`$ missing $`l_j`$ sees $`l_i`$, so misses $`S_i`$ and sees both centres through the spokes at $`i`$. It thus misses $`S_h`$ too. Apply the first test of §4.1 at $`l_j`$.

With all three active, any split edge between $`L_j,L_h`$ must see between its ends every $`L_i`$ point by projection. Thus each group has size at most two, with no isolated vertices. All edges of other group pairs connect to the chosen edge, and another edge of the same pair connects via an $`L_i`$ point. The graph on $`L`$ is connected of maximum degree two. Along any path the indices repeat cyclically by the matching rule. A cycle must have length six, since a triangle misses $`T`$. A path needs at least four vertices, and cannot have six because the last point must see one of the first two on their split arm. With four or five vertices an internal point is alone in its group, excluded by §4.1.

Hence the $`L`$ graph is a six-cycle. Its parity classes $`L^+,L^-`$ together with $`T`$ give grid rows, each with one point per column $`i`$. Adjacency is exactly different row and column. All grid points lie on multiple triangles. Every pair of $`S`$ groups has an edge by the second test of §4.1. Each $`z`$ sees precisely one parity class since it chooses one end of every cycle edge. Both types $`Z^+,Z^-`$ occur by the first test. No $`z`$ sees any $`S_i`$ by the common $`L_i`$ neighbour. Hence every $`z`$ sees all core $`U`$ through their spokes.

## 5. All possible departures from an ordinary grid model

Let $`U_0`$ and $`S_i^*`$ denote the off-core parts of $`U`$ and $`S_i`$. Every $`S_i`$ sees exactly grid column $`i`$, every $`U`$ the row $`T`$, and each $`Z`$ point its parity row. An edge from $`U`$ to $`S_i`$ gives a spoke. Between different $`S`$ groups the rule at a spoke leaf is the one proved in §4. Two off-core points in different $`S`$ groups cannot see each other if the third group has a spoke leaf, since both see it.

There must be at least two nonempty $`A_i`$. With none the core is the three-colourable grid, giving an orientation. With one the other two $`S`$ groups cannot have an edge. If just $`A_j,A_h`$ are nonempty, they are the same singleton $`\{u\}`$ since $`S_i`$ is nonempty and off the core. Then only $`S_j^*,S_h^*`$ may have edges between off-core groups.

Suppose all three are nonempty. No two can be the same singleton while the third has another member. In that case the first two $`S`$ groups could have no off-core points by the distinct representative obstruction, and their only leaves would miss each other. Hence either there is just one centre, or Hall forces exactly two. With two, each occurs at least twice, since otherwise the other occurs alone in two groups. Every two $`A`$ sets have distinct representatives, so all $`S_i^*`$ are empty. With a single centre the third spoke always forbids off-core edges between $`S`$ groups.

In particular every core centre lies on multiple triangles, fixing all its joins. Every spoke has two fixed labels and therefore all contacts to its third point are fixed too. The only departures from the following ordinary model are

1. edges from $`U_0`$ to $`Z^+`$ or $`Z^-`$,
2. when just $`A_j,A_h`$ are nonempty, edges from $`S_j^*`$ to $`S_h^*`$.

All endpoints of these edges are off the core. A class using any such edge has size two. We permit completely arbitrary actual bipartite graphs there.

Erase these edges. Use §5 of the main paper and the coordinates of Preissmann, Robin and Trotignon, <https://arxiv.org/pdf/1910.11001#page=11> and <https://arxiv.org/pdf/1910.11001#page=12>. The rows $`T,L^+,L^-`$ occupy $`r(1,i),r(2,i),r(3,i)`$. Number the core centres by $`a=1,2`$, using 1 for a sole centre. Centre $`a`$ occupies $`t(a,1)`$ and its spoke leaf at $`i`$ occupies $`s(i,a)`$. For $`S_i^*`$ use $`s(i,2)`$, needed only with a sole centre. Finally $`U_0,Z^+,Z^-`$ occupy $`t(3,1),t(3,2),t(3,3)`$. The within-$`s`$ rule gives exactly the different-centre leaf contacts across columns. The column of $`s`$ selects the centre row of $`t`$. The parity attachments see every centre and no $`s`$ point, whereas $`U_0`$ misses every centre and every $`s`$ point. All other contacts follow from the grid rows and columns. Thus the erased groups really are independent sets of twins. Write $`w`$ for the ordinary demands, allowing zero groups.

## 6. The simultaneous joins

Fix counts $`m_+,m_-`$ of disjoint edges of the first kind, with signs indicating their $`Z`$ ends. The feasible pairs form a finite set $`M`$ of lattice points given by nonnegativity, individual upper bounds by the separate matching numbers and an upper bound on the sum by the joint matching number. For sufficiency use a flow from a source to two sign nodes of capacities $`m_+,m_-`$, then unit arcs to individual $`Z`$ copies of the indicated sign. Use arcs of capacity greater than the total demand across actual contacts to $`U_0`$, and unit arcs from those copies to the sink. For any signs kept on the source side, a cut avoiding large arcs pays at least a vertex cover of the corresponding bipartite graph plus the demands of the other signs. König's theorem gives the required lower bound for every cut. Integral max flow gives the matching. In particular $`M`$ contains any integral midpoint of its points.

For $`m\in M`$ put $`b=m_++m_-`$ and subtract $`b,m_+,m_-`$ from the three demands at $`U_0,Z^+,Z^-`$ to obtain $`w(m)`$. Every ordinary cover lifts at cost $`b`$ more by setting aside an actual matching and assigning the remaining copies using the erased contacts. We can ignore all edges of the second kind on this lift. Thus $`b+K(w(m))\ge k`$. By (4), for every $`m`$ there is an ordinary price vector $`p`$ with
```math
 g_p(m)=b+p\cdot w(m)-(k-1)>0 .                        \tag{6}
```

**At most four prices cover $`M`$.** Start with one witness per point and remove redundant inequalities. These are strict affine inequalities on a finite set. Replace the thresholds zero by a sufficiently small positive common threshold with weak inequality, preserving the incidences of coverage. In turn raise each threshold to the largest value retaining coverage. This value is the minimum on points missed by all other inequalities, a nonempty set by irredundancy. Choose a point attaining it. Later increases preserve that point's equality and its strict misses of all other inequalities. Two chosen points of the same parity in both coordinates would have a midpoint in $`M`$ missed strictly by every inequality. This proves the bound by the four parity classes, and the selected original strict inequalities still cover $`M`$. This uses the parity argument of integer Helly theory. For the Doignon–Bell–Scarf bound see Aliev, Bassett, De Loera and Louveaux, <https://arxiv.org/pdf/1405.2480#page=1>.

For a test on grid or spoke labels, save its residual pairs of the first kind. The remaining $`k-2-b`$ classes are ordinary except possibly for pairs of the second kind. If there are none, or the selected price $`p`$ bounds each by one, then (6) at this $`m`$ forces the sum of the two deleted prices above one.

**Control of the second kind.** If such edges exist, the spokes at $`j,h`$ have the same centre $`u`$. Test the four pairs
```math
 (j,h),\quad(l_j^+,l_h^+),\quad(l_j^-,l_h^-),\quad(s_j(u),s_h(u)).
```
For each test all $`S_j^*,S_h^*`$ copies lie outside its closed set, by grid column contacts or the opposite-column spoke contacts. Thus no residual pair of the second kind occurs. Between any two tested pairs the ordinary model contains a perfect matching, by crossing columns for two grid rows and by equal columns for a grid row and the spoke pair. A price can exceed one on at most one test. Therefore all four selected prices are needed and each exceeds one on a test. Each tested pair also has a perfect matching to $`S_j^*,S_h^*`$ in the erased model, by columns for grid pairs and crossed columns for the spoke pair. Hence **each selected price** gives the latter labels sum less than one. If there are no second-kind edges, this feasibility condition is vacuous.

**Final three tests.** Delete $`i,l_i^+`$ for each $`i`$. Both $`U_0`$ and $`Z^+`$ lie outside $`D`$, so no class can pair them. We have $`m_+=0`$. Restrict the already selected prices to this axis of $`M`$, an integer interval. By Lemma 7 at most two of them suffice, still feasible on every pair of the second kind. Each test requires one of these prices to exceed one on its deleted pair. Tests from distinct columns have crossed grid contacts, so the same price cannot serve two tests. This contradiction finishes the three-label case. $`\square`$
