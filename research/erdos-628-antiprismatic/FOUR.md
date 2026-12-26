# The square constructions and three rigid families

OpenAI Codex and Cinna Davis · 26 December 2026

This part proves five exclusions used in §6 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/THICKENINGS.md>. We assume the normalised failure there, with $`\tau(B)\ge4`$. The rigid graph $`J`$ precedes replication and edge deletions off the core, the resulting prismatic resolution is $`B`$, and the actual graph on which we partition into cliques is $`H=\overline G`$. See §§1–2 and 6 of the main paper for Lemmas 1–4 and the fixed contacts. We use Lemmas 5–7 and equation (4) of that paper. The latter follows from the ordinary Schläfli rounding theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/ROUNDING.md>. A group named by a rigid label includes all its replicas and copies.

We first give a grid lemma also used in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/FIVE.md>. This allows arbitrary contacts among certain attachments. The two square constructions then admit a common exchange. The final two families have different ordinary comparisons.

## 1. A grid with two extra independent sets

**Grid lemma.** The following configuration of the entire $`H`$ is impossible. There is a full grid of nonempty independent groups in columns $`U,V,D`$, rows $`1,2,3`$, joined exactly on different rows and columns. The other groups below may be empty.

* $`T\cup Z`$ is independent, each member seeing just column $`D`$ in the grid. The union of the $`Y_i`$ is independent. A member of $`Y_i`$ sees exactly row $`i`$ and $`T`$.
* $`P,Q`$ are separately independent. Among the grid and $`Y`$ groups, $`P`$ sees exactly column $`U`$ and $`Q`$ exactly column $`V`$. Allow any edges between $`P,Q`$ and from them to $`T,Z`$.

**Proof.** Delete $`P,Q`$ for the ordinary comparison. In the tile notation of §5 of the main paper take the full $`s`$ tile in column order $`U,V,D`$, with $`T=t(3,3),Z=t(3,1),Y_i=r(3,i)`$. These contacts are precisely the stated ones, including $`T`$ complete to every $`Y_i`$. Retain all formal labels at demand zero if absent. Lower-case letters denote prices. On this induced model all clique constraints follow from nonnegativity and
```math
\begin{aligned}
 u_j+v_h+d_\ell&\le1 &&(\{j,h,\ell\}=\{1,2,3\}),
 \\ y_j+u_j,\quad y_j+v_j,\quad y_j+d_j+t,\quad z+d_j&\le1 &&(j=1,2,3).
\end{aligned}
```
Indeed each grid edge extends to a permutation triangle and the other maximal cliques are exactly those in the second line.

### 1.1. Extreme prices

At an extreme point of **this** price polytope with $`u_i+v_i>1`$, the price vector is the indicator of an independent set containing $`U_i,V_i`$ and contained in one of
```math
\begin{aligned}
 S_i&=\{U_i,V_i,D_i\}\cup\{Y_j:j\ne i\},
 \\ B_i&=\{U_i,V_i,Z,T\},
 \\ L_i&=\{U_i,V_i,Z\}\cup\{Y_j:j\ne i\}.
\end{aligned}
```
For this it suffices to choose such an independent subset of positive coordinates meeting every tight displayed clique. Its indicator satisfies all active equalities, including the zeros. If different, its difference from the extreme point gives a sufficiently small feasible perturbation in both directions.

Put $`M=\max(u_i,v_i)>1/2`$. Crossed grid edges imply $`u_j\lt u_i,v_j\lt v_i`$ for $`j\ne i`$.

If $`d_i>0`$ and both $`t+d_j,z+d_j\lt 1`$ for each $`j\ne i`$, take the whole row $`i`$ and all positive $`Y_j`$ outside it. Each permutation uses the row. At an outside row with $`y_j=0`$ all the constraints involving $`Y_j`$ are slack by the strict bounds, and the $`Z`$ pairs there are slack too.

Otherwise $`d_i\le\max_{j\ne i}d_j`$, either because $`d_i=0`$ or by the $`T,Z`$ constraints. With $`j,h`$ the other two indices,
```math
 d_j\le1-u_i-v_h\lt 1-u_j-v_h,\qquad
 d_h\le1-u_j-v_i\lt 1-u_j-v_h .
```
Since $`d_i\le\max(d_j,d_h)`$, the same strict bound holds for $`d_i`$. So every grid line avoiding $`U_i,V_i`$ is slack. Also both outside $`d`$ prices are at most $`1-M`$ by grid lines at $`U_i,V_i`$, hence all $`d`$ prices are below one. Select $`U_i,V_i`$ and $`Z`$ if positive. If $`y_i+d_i+t\lt 1`$ and $`d_j+t\lt 1`$ for both outside indices, add all positive outside $`Y_j`$. This meets every tight clique.

In the remaining case some outside $`j`$ has $`t+d_j\ge M`$, since $`y_i\le1-M`$ and a largest outside $`d`$ dominates $`d_i`$. Then $`t>0`$ by $`d_j\le1-M`$. Add $`T`$ and no $`Y`$. At $`j`$ we have $`y_j\le1-M`$ and $`u_j,v_j\lt M`$. For the other outside index $`h`$,
```math
 u_h\le1-v_i-d_j\lt M-d_j\le t,\qquad
 v_h\le1-u_i-d_j\lt M-d_j\le t .
```
Thus $`y_h\le1-t`$ shows no tight pair has been missed. This proves the assertion in all cases.

### 1.2. Three deletions

Use one test $`U_i,V_i`$ per row. Every $`P,Q`$ copy lies outside the closed set, and a residual class meeting them must either use one member of $`T`$ or $`Z`$, or be a pair with a surviving $`U_i`$ or $`V_i`$ respectively. Indeed other available grid partners lie outside the closed set and a $`P,Q`$ pair alone has no witness. A class of the first kind cannot contain a grid member. Count it once even if it meets both $`P`$ and $`Q`$. Let $`t_i',z_i'`$ count those first classes by partner group and $`a_i,b_i`$ the latter pairs. Save all $`c_i=t_i'+z_i'+a_i+b_i`$ classes.

Subtract the saved ordinary partners from the initial ordinary demands, keeping the two tested copies, to obtain $`w_i`$. Every cover there extends with the saved classes at cost $`c_i`$ more, by reserving the very same copies. Projecting the remaining residual classes after deletion costs $`k-2-c_i`$. By (4), $`F(w_i)>k-1-c_i`$, so an extreme optimal price has $`u_i+v_i>1`$. By §1.1 its objective is integral, hence at least $`k-c_i`$. Restore the saved partners when computing the sizes of the three independent supersets above. They account for $`a_i+b_i,c_i,a_i+b_i+z_i'`$ respectively, so one of
```math
 |S_i|+t_i'+z_i',\qquad |B_i|,\qquad |L_i|+t_i'
```
is at least $`k`$. Here size counts original copies. The middle option contradicts $`\alpha(H)\lt k`$. In test $`j\ne i`$, both other independent sets are intact. Classes counted by $`t_j'+z_j'`$ miss $`S_i`$, and those counted by $`t_j'`$ miss $`L_i`$. Hence
```math
 |S_i|+t_j'+z_j'\le k-2,\qquad |L_i|+t_j'\le k-2 .
```
Each row must uniquely maximise one of $`t_i'+z_i'`$ and $`t_i'`$. Three rows cannot do so. $`\square`$

## 2. The two square constructions

We use Preissmann, Robin and Trotignon (PRT), §§3.5–3.6, <https://arxiv.org/pdf/1910.11001#page=13> and <https://arxiv.org/pdf/1910.11001#page=14>, with multiplication as specified in §6 of the main paper.

**Exchange.** Suppose the only possible edges in $`H[D_e]`$ run between two exceptional sets, disjoint from the tested endpoints. Suppose also that these sets are completely joined if there is any such edge, and their members are on no realised triangle. Both sets must be nonempty and adjacent by (1). Restore the deleted endpoints as singletons. Removing either exceptional set from $`D_e`$ leaves an independent set of size below $`k`$. Hence some class meets $`D_e`$ just in a vertex of that exceptional set. This gives two distinct residual classes, each with at most one other member. If the two possible partners can be placed with different tested endpoints, pair the exceptions and make these placements. Four classes become three.

### 2.1. Parallel square

Use rook adjacency, the same row or column, in the original line graph. The multiplied square has blocks $`M_{ij}`$, $`i,j=1,2`$, with respective row and column hubs $`R_i,C_j`$, and optional opposite corner $`z`$. The $`R`$ hubs see each other and the $`C`$ hubs see each other, with no cross contacts. The corner sees the four hubs and no block. Each block is adjacent just to its two hubs among these labels. Blocks sharing a row or column match equal indices and opposite blocks use unequal indices. Three blocks cannot form a triangle because two equalities would contradict an inequality. All triangles away from $`z`$ therefore use one hub and a corresponding matched pair. Every hub must have such a private triangle, since the other three would already hit both possible corner triangles.

Test $`R_1,C_1`$. With $`z`$ present all hubs lie on multiple triangles, so $`D_e`$ consists of the two tested fibres and $`M_{22}`$, independent. Without $`z`$ the two hub-pair edges are fixed since they meet the core but lie on no triangle. No copy in $`M_{11}`$ can miss both representatives. Extra survivors are possible only in $`M_{12}`$ missing $`R_1`$ and $`M_{21}`$ missing $`C_1`$. Each misses the entire corresponding hub fibre by the representative rule. Its label had its only triangle at that changed incidence, so the copy lies on no realised triangle. Such an $`M_{12}`$ label cannot see $`M_{22}`$, since this would give it another base triangle at $`C_2`$. The symmetric assertion holds in $`M_{21}`$. Each exception group lies over just one label since mixed pairs are disjoint. The only possible closed-set edges run between the two groups and, if present, are complete since each label already has a mixed partner.

In the exchange, a partner of the $`M_{12}`$ exception lies in $`M_{11},M_{21}`$ or at $`C_2`$. In $`M_{11}`$ it sees $`C_1`$ since that hub's mixed incidence is used at $`M_{21}`$. In $`M_{21}`$ it sees $`C_1`$ by lying outside $`D_e`$, and $`C_2`$ has the fixed hub edge. The opposite partner sees $`R_1`$. The exchange is valid.

### 2.2. Skew square

Name the two hubs $`p,q`$, the three multiplied groups $`A,B',C`$, and the three other points $`d_1,d_2,d_3`$. The hubs and $`d`$ points are independent. The $`p`$ contacts are $`A,C`$ and the $`q`$ contacts $`B',C`$. Between $`A,B'`$ use unequal indices, and to $`C`$ equal indices. Point $`d_i`$ sees the $`A,B'`$ indices in $`\{1,2,3\}\setminus\{i\}`$ and the complementary set of $`C`$ indices. Call indices $`1,2,3`$ special.

Triangles missing the hubs are exactly $`A_j B'_\ell d_i`$ for permutations of $`1,2,3`$ when the labels occur. A matched contact to $`C`$ has complementary $`d`$ incidences, and three multiplied groups would require two equalities and an inequality. Hence the hubs with the special labels on either private side hit everything. Each side has at least two special indices. Every present special private point therefore has a triangle away from the hubs, fixing its hub contact.

If both hubs are core, test $`p,q`$. Besides the independent five transversal groups only exceptions in nonspecial $`A,B'`$ can survive, since each $`C`$ copy sees at least one hub. Exceptions miss their entire respective hub fibre, have no $`d`$ contact, and lie on no realised triangle, having lost an incidence of their only base triangle. Again each group lies over at most one label and the only possible closed-set edges run completely between the two groups if present. A partner of the $`A`$ exception lies in $`B'`$ or $`C`$. In $`B'`$ it sees $`q`$ since it is outside $`D_e`$, and in $`C`$ since the mixed incidence at $`q`$ is already used in $`B'`$. The opposite partner sees $`p`$. Apply the exchange.

Otherwise suppose $`p`$ is off the core. Then $`q`$ and the special private labels of either side hit everything. Thus all three special indices occur on both sides and $`q`$ is core, since otherwise three labels suffice. The nine groups $`A_i,B'_i,d_i`$ form a full grid with each point on two triangles. No $`C`$ index can occur in $`A`$, since that would give a triangle at $`p`$. Thus $`C`$ sees all three $`d`$ points and neither special private side. Use the grid lemma with these three columns, $`Z=C`$, $`T,Y_i`$ empty, $`P`$ comprising $`p`$ and nonspecial $`B'`$, and $`Q`$ comprising $`q`$ and nonspecial $`A`$. Each union is independent. All grid contacts are fixed, and all other possible losses are allowed.

## 3. The family $`\mathcal F_4`$

Use PRT §3.11, <https://arxiv.org/pdf/1910.11001#page=18>, and the exponentiation rule <https://arxiv.org/pdf/1910.11001#page=10>. The original support consists of the $`s`$ tile with at most one point missing, a nonempty selection of $`Y_i=r(3,i)`$, and the leaf $`t(1,1),t(2,2),T=t(3,3)`$ at $`T`$. Away from the grid and the leaf, the only triangles are $`T Y_i D_i`$ with $`D_i=s(i,3)`$ present. A missing grid point would give a row of size two, which together with $`T`$ hits all triangles and avoids the replaced ends. The projection argument in §6.1 of the main paper preserves that transversal. So the grid is full and fixed.

Among the old neighbours of $`T`$ outside the leaf, the third column belongs to the first neighbour part of exponentiation, each on a triangle avoiding $`T`$. The $`Y_i`$ belong to the second, each on just its triangle through $`T`$. The third part is empty. Thus the new third set is $`Z`$ of the grid lemma, seeing the third column and no $`Y_i`$ or $`T`$. The new wings are $`P,Q`$, inheriting just the first and second columns respectively among the grid and $`Y`$ groups. There must be a matched wing pair through $`T`$, since otherwise column three hits everything. Indeed $`Z`$ has only that column among old neighbours and cannot see both ends of a matched pair. Thus $`T`$ lies on multiple triangles because some $`Y_i`$ occurs. Each $`Y_i`$ has fixed contacts too, since the other two points on its triangle are fixed. All remaining possible variation is permitted in §1.

## 4. The family $`\mathcal F_5`$

Here the added edge in PRT §3.12, <https://arxiv.org/pdf/1910.11001#page=18> and <https://arxiv.org/pdf/1910.11001#page=19>, joins $`x=r(1,1)`$ to $`y=t(1,2)`$ on the prismatic side. The common neighbours $`r(2,2),r(2,3),s(1,1),t(2,1),t(3,1)`$ in $`\Sigma`$ are all absent. The possible old neighbours of $`x`$ in PRT Lemma 3.15 are $`r(3,2),r(3,3),s(1,2),s(1,3),t(1,1)`$. Throughout we intersect this list with the retained support, since some of these points are optional.

### 4.1. Coordinates at two nonadjacent points

In the full $`\Sigma`$ write these common neighbours as $`h_i`$, $`1\le i\le5`$, and the lines through the centres as $`xh_i u_i,yh_i v_i`$. The private $`u`$ points are independent, as are the $`v`$ points. By projection onto $`yh_jv_j`$, $`u_i`$ sees $`v_j`$ exactly for $`i\ne j`$. Each of the remaining ten points sees neither centre, so at each index it sees $`h_i`$ or both $`u_i,v_i`$. At most two indices give the latter, since at three such indices its neighbourhood would contain a vertex of degree two. Every ordered cross edge $`u_i v_j`$ needs its completion among these ten points, since no $`h`$ sees both. Each can complete at most two of the twenty edges. Thus each completes exactly both orders for one unordered pair, giving the labels $`d_{ij}`$. Two intersecting pairs cannot be adjacent, since at the shared private neighbour each already has its mate in the neighbourhood matching. Each $`d`$ has four private neighbours and three $`h`$ neighbours, so its remaining three neighbours are exactly the disjoint pairs.

For clarity, in the displayed order of the $`h_i`$ above, the corresponding private labels in the full graph are
```math
\begin{aligned}
 (u_1,u_2,u_3,u_4,u_5)&=(r(3,3),r(3,2),t(1,1),s(1,2),s(1,3)),
 \\ (v_1,v_2,v_3,v_4,v_5)&=(s(2,1),s(3,1),r(2,1),t(3,3),t(2,3)).
\end{aligned}
```
These lists follow from the row and column rules in §5 of the main paper. We may permute the five indices simultaneously on both sides.

After removal of all $`h`$ points the two centres are off the core, and adding their edge creates no triangle. Each private side hits every triangle by projection from its centre before the addition. Thus the triangles are precisely the available $`u_i v_j d_{ij}`$. Call a private index active on a side if its label is on a triangle. Both sides have at least four active indices. In particular this argument includes $`\tau=5`$.

### 4.2. Saving the centres

Use tests $`u_i,v_i`$ at common active indices specified below. In each case all joins from the tested labels are fixed, and crossed pairs at distinct tested indices are full. All centre copies are outside $`D_e`$, and every private point of different index is also outside. As a centre is on no triangle and sees only its own private side and possibly the opposite centre, every $`x`$ copy must pair with a surviving $`u_i`$ and every $`y`$ copy with a surviving $`v_i`$. Save these classes and omit the centres in the ordinary model.

We will sometimes save additional pairs with those same partners. The counts $`a,b`$ of saved partners over $`u_i,v_i`$ are independent of the test. Let $`w`$ denote the ordinary demands with the saved exterior copies removed or represented as specified below, **before** subtracting their tested partners or the two deleted copies. Put $`w_i=w-a\mathbf e_{u_i}-b\mathbf e_{v_i}`$. A projection of the remaining residual partition and a lift restoring the saved pairs give
```math
 K(w_i-\mathbf e_{u_i}-\mathbf e_{v_i})\le k-a-b-2,\qquad K(w_i)\ge k-a-b.
```
Thus Lemma 6 will finish once we verify both directions for at least two indices.

**First substitution (two indices).** Suppose two private indices $`l,h`$ have only $`d_{lh}`$ incident, with uniform exterior contacts separately on the two private sides after omitting centres. Aggregate their $`u`$ and $`v`$ copies to sizes $`U,V`$ and let the actual cross matching number be $`m`$. In the order $`u_l,u_h,v_l,v_h`$ use ordinary demands
```math
                  (U-m,\ m,\ V,\ 0).
```
Only $`u_h v_l`$ contributes matching capacity, exactly $`m`$. Both shores see $`d_{lh}`$. The other exterior contacts agree, so Lemma 5 works in both directions including classes containing that $`d`$.

**Second substitution (one incident pair label).** Suppose a private point $`v`$ outside the tests can vary only in its join to its sole incident $`d`$, of matching number $`m`$. If its size is $`V`$, keep $`m`$ copies in the ordinary model and save $`V-m`$ with $`u_i`$ in test $`i`$. At most $`m`$ copies can be used with $`d`$. All remaining copies are outside $`D_e`$ and must pair with $`u_i`$, since all other possible neighbours apart from $`d`$ are outside $`D_e`$ and every triple at $`v`$ needs $`d`$. After saving the required number, projection is valid upon completing the join. To lift, assign double occurrences to distinct matching edges first, use remaining copies for single occurrences, then restore the saved pairs by the fixed tested contacts. This works with sides reversed and simultaneously on disjoint changed pairs. For an inactive private point with no incident $`d`$ the same saving uses its entire size.

### 4.3. The active indices

**All five on both sides.** Take the index graph of present $`d_{ij}`$. Every $`d`$ has two triangles. A mixed private join $`u_i,v_j`$ requires both endpoints to have no other triangle, hence an isolated edge $`ij`$ in this index graph. There is at most one such component, since all five vertices have positive degree. Without one test any two indices. With one, say $`12`$, test on $`3,4,5`$ and use the first substitution on $`1,2`$. Their only exterior $`d`$ is $`d_{12}`$ and the exterior private contacts depend just on side. There are no off-core points left after the centres are removed.

**Only $`u_5`$ inactive, up to symmetry.** It must be absent, since a triangle at $`v_5`$ uses a $`d_{j5}`$ and the other private points are active. The index graph on the first four vertices has positive degree everywhere, by activity of $`v_i`$ and absence of $`u_5`$. It has no isolated edge since that would leave at most two internal $`d`$ points, which with $`v_5`$ hit all triangles. Thus internal joins are fixed. Each present $`d_{j5}`$ lies on $`u_j v_5 d_{j5}`$ and $`u_j`$ already has an internal triangle. The only possible change away from centres is $`v_5,d_{j5}`$ if this is the sole such $`d`$. Apply the second substitution in that case. Test on the first four indices.

**Both sides inactive at 5.** At least four internal $`d`$ points remain, since they hit everything. This precludes an isolated edge and fixes all internal contacts. A present $`d_{j5}`$ forces both fifth private labels absent. Such extra $`d`$ points are off-core, mutually independent by their shared index and have no centre contacts. Their copies can be merged at the respective ordinary labels without loss. If no $`d`$ at 5 occurs, save any fifth private copies with the corresponding opposite tested labels. No pair between the fifth private labels exists. Test the four common indices.

**Different inactive indices.** Let $`u_5,v_4`$ be inactive. Test on $`I=\{1,2,3\}`$. At least two internal $`d`$ points occur, since together with $`u_4,v_5`$ they hit everything. Thus all internal private points lie on internal triangles, with no isolated index edge. They have fixed joins, since any other triangle gives them a second incidence. Every other present $`d`$ is core, using $`u_4,v_i`$ for $`d_{i4}`$, $`u_i,v_5`$ for $`d_{i5}`$ and $`u_4,v_5`$ for $`d_{45}`$.

An inactive $`v_4`$ if present excludes all $`d_{i4}`$ for $`i\in I`$, so $`d_{45}`$ must occur by activity of $`u_4`$. Likewise a present $`u_5`$ excludes all $`d_{i5}`$ and requires $`d_{45}`$. Both cannot occur since they would complete the reverse triangle. Thus after the centres are removed no off-core pair remains to vary. A mixed incidence from $`u_4`$ or $`v_5`$ to its sole $`d`$ uses the second substitution, simultaneously if necessary by disjointness of mixed pairs. The only other possibility is a mixed $`u_4,v_5`$ join. This forces their sole triangle to be with $`d_{45}`$, and excludes all $`d_{i4},d_{i5}`$ for $`i\in I`$. All private points on 4 and 5 that occur now see $`d_{45}`$ and no other $`d`$. The first substitution applies to these two indices, allowing an originally vacant ordinary label to receive demand.

This proves the projection and lift in every case. The fixed contacts stated in each case also justify saving the centre pairs before any substitution, irrespective of losses between off-core groups. Lemma 6 excludes $`\mathcal F_5`$.

## 5. The family $`\mathcal F_7`$

Let $`L`$ be the six-vertex graph containing a spanning prism in PRT §3.14, <https://arxiv.org/pdf/1910.11001#page=20>. Its edge labels $`E_{ij}`$ see one another by disjointness. Optional vertex labels $`V_i`$ see incident edges and one another by nonadjacency in $`L`$. The prism rules out an independent triple in $`L`$. Incidence precludes triangles of either mixed type, since two disjoint edges cannot share a vertex and the ends of an edge are adjacent in $`L`$. Thus triangles of $`J`$ are perfect matchings of $`L`$.

Each star hits every triangle, so $`\delta(L)\ge4`$ and the missing edges form a matching. Every edge lies on at least two perfect matchings, since on its complementary four vertices a missing matching destroys at most one of the three perfect matchings. Thus all edge-label joins are fixed. After erasing contacts across missing pairs of vertex labels we have an ordinary model $`V_i=a_i,E_{ij}=c_{ij}`$. With no missing pair the ordinary case of §5 of the main paper applies.

If $`12`$ and possibly $`34`$ are the only missing edges, test $`E_{1\ell},E_{2\ell}`$ for $`\ell=3,4,5,6`$. There are crossed contacts between any two tests. No class can pair $`V_1,V_2`$ because both are outside the closed set and on no triangle. Save the $`j`$ pairs across $`V_3,V_4`$ in the residual partition. In the erased model subtract $`j`$ at both those labels, with cost $`c(j)=j`$. Every integer from zero to their actual matching number is available, including just zero if the pair is absent. Covers lift by reserving that matching and assigning the remaining copies arbitrarily within each group, and the residual projects after saving its pairs. Lemma 7 contradicts the four tests.

Finally suppose three edges are missing. For each missing $`ij`$ and $`\ell`$ outside it, test $`E_{i\ell},E_{j\ell}`$. The closed set is the star at $`\ell`$ and the vertex groups outside $`\{i,j,\ell\}`$. The only other possible edge meeting both tested edges would be the absent $`ij`$. Each edge copy occurs four times in the twelve sets, twice at each endpoint. Each vertex copy occurs six times, since two missing pairs avoid its index and each permits three choices of $`\ell`$ avoiding it. By (1) averaging gives total weight at least $`k`$ at prices $`1/3`$ on edge copies and $`1/2`$ on vertex copies. Every class weighs at most one since no vertex copy lies on a triangle. Any tested deletion bounds the same weight by $`k-2+2/3`$, a contradiction. $`\square`$
