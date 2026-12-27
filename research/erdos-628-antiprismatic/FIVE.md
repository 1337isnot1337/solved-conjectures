# Schläfli supports and multiplication of a leaf

OpenAI Codex and Cinna Davis · 26 December 2026

This part completes the last two families of §6 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/THICKENINGS.md>. We assume its normalised failure with $`\tau(B)\ge4`$, and use its notation, Lemmas 1–6 and equation (4) of the main paper. That identity follows from the ordinary Schläfli rounding theorem at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/ROUNDING.md>. The grid lemma is §1 of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/FOUR.md>.

## 1. Choosing the line

Use the degree-ten graph $`\Sigma`$ and the two constructions of Preissmann, Robin and Trotignon, §§3.3–3.4, <https://arxiv.org/pdf/1910.11001#page=11>, <https://arxiv.org/pdf/1910.11001#page=12> and <https://arxiv.org/pdf/1910.11001#page=13>. The second uses a **single** multiplication of the two ends of a leaf triangle, as in Chudnovsky and Seymour II, <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=5> and <https://web.math.princeton.edu/~mchudnov/claws2.pdf#page=6>.

* For the multiplied family choose the defining triangle $`abc`$ in the induced support **before** multiplication. The ends $`a,b`$ are on no other triangle there. The two replacement shores are independent, inherit the respective exterior contacts and have a matching across them at this stage. Write $`X,Y`$ for all actual copies on the two shores after the further operations. We allow an empty shore, no matched pair, and a centre $`c`$ that is no longer core.
* For a rigid induced support $`J`$ with an edge $`ab`$ between two off-core points, choose it **in $`J`$**, even if the edge is later lost. Let $`c`$ be its absent completion in the full $`\Sigma`$. Let $`X,Y`$ be all copies over $`a,b`$.
* If there is no such edge in the induced $`J`$, off-core replication merely gives weights and there are no off-core edges to delete or change. Unless the ordinary case of §5 of the main paper applies, some mixed edge joins the two ends $`a,b`$ of a common unique triangle $`abc`$. Use this unmultiplied leaf with its copies $`X,Y`$.

In each case we must still account for all mixed joins and losses between off-core copies. All statements about retained points refer to the support before replication. The rigid graph $`J`$ and the resolution $`B`$ have the same triangles and core, by §6 of the main paper. We distinguish a triangle of $`B`$ from a realised triangle of $`H`$. A group in $`H`$ includes every replica and copy of its indicated points.

### 1.1. Four-sign coordinates

Each other point of $`\Sigma`$ sees just one of $`a,b,c`$. Each of the three groups of eight consists of four mate pairs on the other lines through that centre. At $`a,b`$ at most one of each pair survives by the leaf or off-core condition. Denote the retained private points there by $`P,Q`$ respectively. Write $`r_i^+,r_i^-`$ for the mate pairs at $`c`$, $`1\le i\le4`$, and $`R`$ for the retained signed points. A private point at $`a`$ or $`b`$ sees one of each signed pair by projection, giving a word of four signs.

In the full graph two words from opposite sides see one another exactly when they agree at **one** position. That signed point is the completion. Indeed if adjacent, neither a centre nor a private mate can complete the edge, by projection onto the two private lines. If nonadjacent, both private mates are common neighbours, leaving three signed agreements among their five common neighbours. Mates have opposite words by projection onto their line. Two nonmates of one private side cannot have identical words, since the common centre and four signed neighbours would exhaust the five common neighbours while the agreement rule gives them identical contacts on the opposite side. There are four such contacts in the full graph, one per mate pair. Thus the two full word sets give exactly the two opposite parity classes, with parity measured by the number of minus signs.

In particular the contact between words on different sides does not require the completion to be retained. Contacts involving an off-core pair can be lost at later stages. Any triangle of $`B`$ avoiding $`c`$ is a **cross triangle** $`pqr`$, where $`p\in P`$ and $`q\in Q`$ agree just at the signed point $`r\in R`$. Indeed the two private sides are separately stable. Signed mates can complete only with $`c`$. A shore point has only its own private side, the opposite shore and possibly $`c`$ as neighbours, and cannot make an avoiding triangle. Conversely every retained cross triangle survives to $`B`$.

Call a word active if it occurs on a cross triangle. Other private points are off the core. Let $`\rho`$ count the fewest labels hitting all cross triangles. Each active side is such a set. If $`c`$ is core, $`\rho\ge\tau-1\ge3`$. Otherwise $`\rho=\tau\ge4`$. Thus $`\tau\le5`$, and at five both sides have four active points. In particular larger transversal numbers required no additional structural assumption.

### 1.2. Contacts with a core centre

If $`c`$ is core, its contacts to both entire shores in $`H`$ are full. Indeed a mixed incidence with a label in $`X`$ would put that label on a triangle with $`c`$ by Lemma 1. Hence its contacts with all $`P`$ are fixed, even if some $`P`$ points are inactive, since none is on that triangle. For an actual missing pair across this mixed join, its closed set is contained in the two missing rectangle sides together with $`Q`$. The centre sees all $`R`$ and all other shore labels, and the tested shore label sees all $`P`$. This union is independent, contrary to (1). The same holds for $`Y`$.

If a signed point is missed by the chosen representative at a core $`c`$ despite its base edge, then it misses the whole centre fibre by the rectangle rule. It lies on no cross triangle of $`B`$, since its only triangle must contain $`c`$. We will use these two facts whenever testing $`c`$.

## 2. One active side has no constant coordinate

Any three nonantipodal words of one parity have a constant coordinate. Flip signs to make the first all positive. The other two minus sets have size two, intersect and omit a common position. For four words the three two-sets are pairwise intersecting and hence a star or a triangle. The triangle leaves a constant coordinate. Flipping the star centre gives the four words $`p_i`$ with just one minus at $`i`$.

Thus in the case of this section we may take $`P`$ to consist of the four active $`p_i`$. On the other side the all-positive word has no $`P`$ contact, the all-negative $`q_0`$ sees every $`p_i`$ with completion $`r_i^-`$, and the remaining words have two-element positive sets. Such a set $`\{j,h\}`$ gives contacts just with $`p_j,p_h`$, completed at $`r_h^+,r_j^+`$ respectively. The retained two-sets are pairwise intersecting since opposite words cannot coexist. Without $`q_0`$ a star gives a cross cover by the central $`p`$ and its positive signed point, and a triangle leaves the fourth $`p`$ inactive. Thus $`q_0`$ occurs, its antipode does not, and at least two two-sets occur.

### 2.1. Core $`c`$

Test $`c,q_0`$ on representatives. Every shore copy sees $`c`$. The closed set lies in $`c,Q`$ with just two possible kinds of exceptions.

A missed $`p_i`$ requires a mixed join to $`q_0`$ and misses that entire fibre. Then $`r_i^-`$ is the sole retained negative completion, and $`p_i`$ has just this triangle. No two-set can contain $`i`$. Indeed if the family omits any index, it must be $`i`$ by activity of every $`p`$ and the sole negative completion. Otherwise we have a spanning star. If centred at $`i`$, uniqueness at $`p_i`$ excludes the other positive completions, giving the two-point cross cover $`q_0,r_i^+`$. If $`i`$ is a leaf, its uniqueness excludes the centre's positive completion, leaving other leaves inactive. Thus a missed $`p_i`$ sees no other $`Q`$ point.

A missed signed point at $`c`$ has no cross triangle. A negative one still sees $`q_0`$ since the changed label has used its only mixed incidence and is core. A positive one $`r_j^+`$ has no $`Q`$ contacts, since a two-set containing $`j`$ would give a cross triangle there with the other private index. If both exceptions occur, all indices except $`i`$ require two-set contacts by activity, so $`j=i`$. Then $`p_i`$ misses $`r_i^+`$. Thus the closed set, exceptions included, is independent.

### 2.2. Absent or off-core $`c`$

Here $`\rho=4`$. All four $`Q`$ labels are active. The three two-sets form a triangle on, say, $`1,2,3`$, since a star would be hit by $`q_0`$, the central $`p`$ and its positive completion. All $`r_i^+`$ for $`i\le3`$ occur or the remaining two and $`q_0`$ suffice. Also $`r_4^-`$ occurs by activity of $`p_4`$.

Write $`v_i`$ for the word positive on $`\{1,2,3\}\setminus\{i\}`$. Apply the grid lemma with columns
```math
 U_i=v_i,\qquad V_i=r_i^+,\qquad D_i=p_i\qquad(1\le i\le3).
```
Each pair of columns has exactly the distinct-index contacts, and each grid point has two triangles. Use $`T=q_0`$, $`Z=X\cup r_4^+`$, $`Y_i=r_i^-`$, omitting absent points. The two additional independent groups of the lemma are $`Y\cup r_4^-`$ and $`p_4\cup c`$ respectively.

Indeed the first group sees just the $`v`$ column in the grid and the second just the positive signed column. The $`Z`$ group and $`q_0`$ both see just the $`p`$ column and are independent together. A row attachment $`r_i^-`$ sees exactly row $`i`$ and $`q_0`$. If such a point occurs, $`q_0`$ also has its triangle at $`p_4,r_4^-`$, so the attachment contact is fixed, as are its grid contacts. When $`c`$ is present off the core, no row attachment or $`r_4^+`$ can occur, since its mate is present. With no row attachment any possible mixed join on $`q_0 p_4 r_4^-`$ is allowed by the lemma. All required contacts otherwise have fixed grid endpoints. This verifies the grid lemma even with losses at an off-core $`c`$.

## 3. The active sides are constant at the same position

An active side of size at least three cannot be constant at two positions, by parity. If at the same position both sides have the same sign, that signed point hits every cross triangle. Thus take $`P`$ positive and $`Q`$ negative at position 1. Write $`r^+,r^-`$ for the signed points there.

Formally complete the two sets of active words to $`p_i,q_i`$, $`1\le i\le4`$, with identical three-coordinate tails at index $`i`$. Call these the canonical words. Distinct tails differ at two positions. Hence $`p_i q_j`$ is an edge precisely for $`i\ne j`$, completed at $`d_{ij}=d_{ji}`$, their unique signed tail agreement. The six completions are distinct since each specified value at a tail coordinate occurs twice. The mates are $`d_{ij},d_{hl}`$ on complementary index pairs. Each $`d_{ij}`$ sees precisely the canonical private words of indices $`i,j`$. At a missing active index the only possible extra word on that side is the missing canonical word or its antipode, since the other three mate pairs are occupied.

### 3.1. Four active words on each side

The index graph of retained $`d_{ij}`$ has minimum degree at least one and at least three edges by $`\rho\ge3`$. There is no isolated edge component, which would leave at most two edges. A complementary pair must occur, since otherwise the edges are a star, hit by its central $`p_i,q_i`$, or a triangle leaving an inactive index.

Each $`d`$ has two cross triangles and is fixed. A mixed private edge would require an isolated index edge. If $`c`$ is present it lies on a triangle with the two complementary $`d`$ points, both fixed, so no incidence at $`c`$ can change. This also covers the possibility that $`c`$ was absent. All private and tail contacts are now fixed because their only possible changes would be within those cross triangles or at $`c`$.

Combine $`X`$ with $`r^+`$, and $`Y`$ with $`r^-`$. These are separately independent and uniform to the exterior. They see $`P,Q`$ respectively, no $`d`$, and both see $`c`$ when present. All off-core points are in these groups. Their mutual join may be arbitrary. For sizes $`x,y`$ and matching number $`m`$, give the four ordinary positions $`a,b,r^+,r^-`$ demands
```math
                         (m,y,x-m,0)
```
respectively. The only cross edges among the positions are $`ab,r^+r^-`$. This gives exactly the required sizes, contacts and matching number, including zero or saturated capacity. By Lemma 5 every ordinary cover lifts and each residual partition for tests $`p_i,q_i`$ projects, as these tests avoid the changed groups. Two indices contradict Lemma 6 with $`a=b=0`$ in its count notation and $`q=k`$.

### 3.2. The same three active indices

Let these be $`1,2,3`$. Each internal $`d`$ must occur by $`\rho\ge3`$. Since an active side of size three covers the crosses, $`c`$ is core. Use the grid lemma with
```math
 U_i=p_i,\qquad V_i=q_i,\qquad D_i=d_{jh}\qquad(\{i,j,h\}=\{1,2,3\}).
```
The optional $`d_{i4}`$ are row attachments $`Y_i`$, seeing their row including the mate $`D_i`$. Take $`T=c`$. Some triangle at $`c`$ avoids column $`D`$, or that column alone hits all triangles. Thus any row attachment gives $`c`$ a second triangle with the attachment and its mate. The contact to $`c`$ is then fixed. Without attachments all grid contacts are still fixed.

For the two additional groups take $`X,r^+`$ and a possible canonical $`q_4`$, and respectively $`Y,r^-`$ and a possible canonical $`p_4`$. Each group is independent, seeing precisely its required grid column. An inactive canonical fourth word excludes every row attachment, since it would complete with the opposite word of the attachment index. An antipode of a missing fourth word sees column $`D`$, misses each attachment and misses $`c`$. The two possible antipodes miss one another, so put all such points in $`Z`$. These incidences follow by reversing all four signs of the fourth word. All contacts that must be present have fixed grid endpoints or are the checked attachment contacts to $`c`$. Other changes are allowed by the grid lemma.

### 3.3. Different active index sets

Again $`c`$ is core. After exchanging the two sides and permuting indices we may arrange that $`P`$ has active indices $`1,2,3`$, $`q_4`$ is active and the canonical $`p_4`$ is absent. Indeed if $`Q`$ is fully active, a cross triangle at $`q_4`$ would reverse its order with $`p_4`$ present. If the active sets are $`123,124`$ and both $`p_4,q_3`$ are present but inactive, none of $`d_{i4},d_{i3}`$ for $`i=1,2`$ can occur. Then $`d_{12},d_{34}`$ suffice for the crosses.

The point $`q_4`$ sees every retained $`P`$ point, including the possible antipode of $`p_4`$. These contacts are fixed. An inactive antipode cannot change a core contact. With $`Q`$ fully active, for $`j\ne4`$ a cross at $`q_j`$ reverses to an internal cross at $`p_j`$, since $`p_4`$ is absent. Thus $`p_j`$ has another triangle if it completes with $`q_4`$.

For active sets $`123,124`$, a mixed $`q_4 p_1`$ would exclude $`d_{12}`$ by uniqueness at $`p_1`$ and $`d_{24},d_{34}`$ by uniqueness at $`q_4`$. Activity of $`q_1`$ then requires $`d_{13}`$. The only other possible pair besides $`14,13`$ is $`23`$, and $`q_3`$ is inactive. Thus $`q_4,p_3`$ cover all crosses. Interchange 1 and 2 for $`p_2`$. A mixed $`q_4 p_3`$ would exclude all pairs but $`12,34`$ by uniqueness at both ends. These covers contradict $`\rho\ge3`$.

Test $`c,q_4`$. By §1.2 the shores are excluded. Each retained $`d`$ has an active order, hence cannot be missed at $`c`$. A missed $`r^-`$ still sees $`q_4`$ since a change at $`c`$ uses its only mixed incidence. A missed $`r^+`$ misses the entire centre fibre and every canonical $`Q`$ word. An antipode on the $`Q`$ side at the missing index would make a cross triangle with this $`r^+`$ and the active $`P`$ word of that index, contradicting inactivity. This leaves an independent closed set, impossible.

## 4. The active sides are constant at different positions

Normalise $`P`$ positive at 1 and $`Q`$ positive at 2. Let $`S=r_1^+,T=r_2^+`$. Every cross triangle involving a $`P`$ word positive at 2 uses $`T`$, since its only agreement with an active $`Q`$ word must be there. At most two active $`P`$ words are negative at 2 by parity. Thus $`\rho\le3`$, forcing $`\rho=3`$ and a core $`c`$. Both dissenting $`P`$ words must be active and $`T`$ must occur. Symmetrically both dissenting $`Q`$ words are active and $`S`$ occurs.

Let $`\epsilon_0=+`$, $`\epsilon_1=-`$, $`\bar i=1-i`$. Flipping one tail coordinate if necessary, the two dissenters and two possible extensions of each side are
```math
\begin{array}{lll}
 P:& U_i=(+,-,\epsilon_i,\epsilon_i),&
 A_j=(+,+,-\epsilon_j,\epsilon_j),
 \\ Q:& V_j=(-,+,\epsilon_j,-\epsilon_j),&
 B_i=(+,+,-\epsilon_i,-\epsilon_i).
\end{array}
```
Each side has at least one active extension. By counting agreements, the cross triangles on these words are exactly
```math
 U_i V_j d_{ij},\qquad A_j V_j T,\qquad B_i U_i S
```
when the labels occur. Here $`d_{ij}`$ is the signed tail agreement of $`U_i,V_j`$, with mate $`d_{\bar i\bar j}`$. The four $`d`$ points exhaust the two signed tail pairs. In particular every present canonical extension is active, so any extra inactive word can only be the antipode of a missing extension.

### 4.1. Forcing both extensions on both sides

Suppose only $`A_j`$ occurs. Test $`c,V_j`$. By the words $`V_j`$ sees all present $`P`$, including a possible antipode of $`A_{\bar j}`$. Only the $`A_j`$ join can change since $`V_j`$ already has the triangle $`A_jV_jT`$. A missed $`A_j`$ copy misses the entire $`V_j`$ fibre by the representative choice. It has no contact with any other canonical $`Q`$ point.

A signed exception at $`c`$ has no cross triangle, so by the list it must be $`r_1^-`$ or $`r_2^-`$. The former still sees $`V_j`$ if changed at $`c`$. A missed $`r_2^-`$ misses all canonical $`Q`$ points, $`A_j`$ and the entire centre fibre. It cannot coexist with an inactive antipode of $`B_l`$, since that word agrees with $`U_{\bar l}`$ just at position 2 and would be active. Thus $`D_{cV_j}`$ is independent unless **both** a mixed $`V_j,A_j`$ join and an antipodal $`B`$ word occur. Indeed apart from the exceptions it is contained in the stable union $`c\cup Q`$.

Only one $`B_i`$ can then occur. The reversed test $`c,U_i`$ gives the mixed $`U_i,B_i`$ join and the antipode of $`A_{\bar j}`$ as well. The two mixed joins make the extension triangles unique at $`U_i,V_j`$, excluding every tail completion except $`d_{\bar i\bar j}`$. This last one would complete the cross between $`A_j`$ and the antipode of $`B_{\bar i}`$, since their tails are those of $`V_{\bar j},U_{\bar i}`$ respectively and their first two signs disagree. That contradicts inactivity. Now $`S,T`$ hit all crosses, also impossible. Exchanging sides proves both extensions occur on each side.

### 4.2. Fixing every join outside the shores

All private labels are now active. Each retained tail is on a cross triangle. Each retained negative point at 1 or 2 lies on a triangle with $`c`$ and its mate. No off-core points remain outside $`X,Y`$. The shores are separately independent, both complete to $`c`$ by §1.2, and both miss $`R`$. They see exactly $`P,Q`$ respectively among the private points, by fixed exterior contacts to cross triangles. The actual edges between $`X,Y`$ are still arbitrary. Put $`m=\nu(H[X,Y])`$, the bipartite matching number across this join.

Test $`S,T`$, each fixed by two extension triangles. The closed set consists of $`X,Y,S,T`$ and the retained tails, with all multiplicities. Indeed every private point sees $`S`$ or $`T`$, the negative mates see their respective positives, and $`c`$ sees both. Within the closed set the only possible edges are shore edges and complementary tail pairs.

In a residual partition the classes using both shores must give a maximum matching. Otherwise take an augmenting path for that matching. Its unmatched ends lie in distinct classes with at most one further member apiece. A partner at the $`X`$ end is in $`P`$ or at $`c`$ and sees $`S`$. One at the $`Y`$ end is in $`Q`$ or at $`c`$ and sees $`T`$. Each old two-shore class on the path has as possible third member only a centre copy. If there are $`d`$ old path edges, use the $`d+1`$ new matched pairs, assigning any old centre copies to distinct new pairs. Restore the two tested vertices with the released partners if present. This replaces $`d+2`$ residual classes by $`d+3`$ classes including the two deleted vertices, a saving of one colour overall. It also works for $`d=0`$.

Each restored class meets the closed set, and $`m`$ of them use at least two of its members. Consequently $`|D_{ST}|\ge k+m`$. Without complementary tail points, removing a vertex cover of the shore graph of size $`m`$ by König's theorem would leave at least $`k`$ independent vertices. Hence some complementary pair occurs.

This pair supplies another triangle at **each** $`U_i,V_j`$ besides its extension triangle. All their incidences are fixed. Each extension and each retained tail now lies on a triangle with two fixed points, precluding any change there. The centre lies on a triangle with the two complementary tails, each already on a cross triangle, so it also has fixed contacts even if this is its sole triangle. A retained negative at 1 or 2 now has two fixed partners $`c`$ and its positive mate. Thus only the join between $`X,Y`$ can differ from the ordinary full support on the retained exterior labels and $`a,b`$.

### 4.3. Equalising the two partner counts

Set
```math
 h=|X|-m,\qquad I=X_c\cup\bigcup_{v\in Q}X_v,\qquad r=k-1-|I|\ge0 ,
```
where $`X_v`$ denotes the full fibre of an exterior label. The bound uses independence of $`I`$. Test $`e_i=A_i V_{\bar i}`$ for $`i=0,1`$. These are nonedges of $`H`$, and $`V_{\bar i}`$ sees every member of $`P`$ except $`A_i`$. At least $`h`$ copies of $`X`$ have no $`Y`$ partner in the residual partition. Each lies outside $`D_{e_i}`$ since it sees $`A_i`$. It can have only one partner in a class avoiding $`Y`$, and the only available partners in the closed set are $`A_i,c`$. Select $`h`$ such pairs.

Maximise the number $`n_i`$ of selected pairs using $`A_i`$ over residual partitions and selections for this test. Exactly $`|I|-1`$ residual classes meet $`I`$, since only the tested $`V_{\bar i}`$ was deleted there. Exactly $`r`$ miss $`I`$, so $`n_i\le\min(h,r)`$. In fact equality holds. If the inequality were strict, there would be a selected $`Xc`$ pair and an unselected class $`D`$ missing $`I`$. It contains at most one $`P`$ copy and all its other members see $`c`$, being in $`X,Y,R`$.

* If $`D`$ contains $`A_i`$, exchange that copy with the centre in the selected pair. The selected count increases and all classes remain valid.
* Otherwise put the deleted $`A_i`$ in the selected pair instead of the centre, put the centre with the members of $`D`$ outside $`P`$, and restore the deleted $`V_{\bar i}`$ with the possible $`P`$ member of $`D`$. This replaces two classes by three including both deleted points, giving $`k-1`$ colours. Either of the latter classes can be a singleton.

Both alternatives are impossible. Hence the two maxima coincide at $`n=\min(h,r)`$. We have made no assertion about intermediate attainable counts.

### 4.4. Two ordinary residual covers

Choose partitions attaining these maxima. In the ordinary support put demand $`m`$ at $`a`$ and $`|Y|`$ at $`b`$. Keep the full exterior demands except subtract $`h-n`$ at $`c`$. Let this common vector be $`w`$ and set
```math
 w_i=w-n\mathbf e_{A_i},\qquad q=k-h .
```
All demands are nonnegative. The selected pairs used surviving partners, so $`w_i`$ still counts the two tested copies. Setting aside the $`h`$ pairs leaves exactly $`m`$ copies on the $`X`$ side. The other classes project to a cover of $`w_i-\mathbf e_{A_i}-\mathbf e_{V_{\bar i}}`$ of cost $`q-2`$, since the ordinary $`ab`$ edge permits every double occurrence.

Conversely trim any integral ordinary cover at $`w_i`$ to exact demands. Assign joint $`a,b`$ occurrences to distinct edges of a matching of size $`m`$ across the actual shores. Distribute the remaining occurrences among unused copies on each shore. This is possible even when $`m=0`$, since the joint occurrences number at most $`m`$ and the demands are exact. This leaves $`h`$ free $`X`$ copies, which may be chosen anew since their exterior joins are uniform. Use these for $`n`$ pairs at $`A_i`$ and $`h-n`$ at $`c`$. This lift gives $`K(w_i)\ge q`$.

The crossed edges $`A_0V_0,A_1V_1`$ are present in the ordinary model. Apply Lemma 6 with counts $`n,0`$ to get the contradiction. This includes $`m=0`$ and $`h=0`$.

The three coordinate cases exhaust the two active sides. The argument permits a core, absent or off-core centre exactly as separated above and proves both Schläfli exclusions. $`\square`$
