# How many edges can one line cross?

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. A bound for every edge count

Let $`G`$ be a simple graph on $`n\ge 1`$ distinct points in the real plane, no three collinear. Its $`e`$ edges are open straight segments. They may cross. Write $`C=C(G)`$ for the largest number of edges crossed by a single affine line missing all the vertices. We count edges, even when several meet the line at the same point. The line crosses an edge precisely when its endpoints lie on opposite sides.

For integers $`N\ge 0`$ and $`m\ge 1`$ write $`N=mq+r`$, $`0\le r\lt m`$, and set

```math
 B(a)=\binom a2,\qquad S(N,m)=(m-r)B(q)+rB(q+1).
```

This is the minimum of $`\sum_i B(a_i)`$ over $`m`$ nonnegative integers of sum $`N`$. Moving one unit from a part of size $`a`$ to one of size $`b\le a-2`$ saves $`a-b-1`$. Call a list **equitable** if its entries differ by at most one.

**Theorem 1.** For every such drawing, every integer $`p\ge 1`$ and each $`d\in\{1,2\}`$,

```math
 (3p+d)C+S(3n,6p+2d)\ \ge\ 3e. \tag{1}
```

Equivalently, there are a nonzero normal $`u\in\mathbb R^2`$ and a real $`s`$ such that no vertex has $`u\cdot x=s`$ and (1) holds with $`C`$ replaced by the number of edges whose endpoints give opposite signs of $`u\cdot x-s`$. A maximum exists because there are only finitely many sign patterns.

Alon and Perles proved $`pC\ge e-S(n,2p)`$ in Theorem 4.4 with one line, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8>. This gives (1) at $`d=0`$ by repeating each equitable part three times. Thus we have a linear lower bound in $`e`$ for every integer $`j\ge 3`$,

```math
 jC\ \ge\ 3e-S(3n,2j). \tag{2}
```

The two additional values of $`d`$ correspond to using $`p+1/3`$ and $`p+2/3`$ in place of $`p`$ in the coefficient of $`C`$ after dividing by three. We will combine three inequalities with integral coefficients. The geometric point is to make the degree sums in them cancel. The arithmetic point is to make all $`2j`$ parts equitable together.

**The question at a threshold.** Erdős, Lovász, Simmons and Straus, *Dissection graphs of planar point sets*, pp. 139 and 149, <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=11>, ask for the least edge count $`f(n,r)`$ forcing at least $`r`$ intersections (Problem 5.3). Conjecture 5.4 asks whether $`e\gt nk`$ forces at least $`k^2`$ intersections. Here $`k`$ is a positive integer.

We use the interpretation of Alon and Perles, pp. 75 and 84, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=1> and <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=10>. For open edges one can require the line to avoid the vertices. Transverse interior intersections persist under small perturbations. If the line contains an edge, it contains just one, and a small rotation through an interior point retains that intersection as well. Write $`I(n,e,1)`$ for the minimum of $`C(G)`$ over these drawings with the given counts. Deleting edges reduces the conjecture to $`I(n,nk+1,1)\ge k^2`$.

Alon and Perles conjecture equality with the convex optimum at every edge count, including the one-line case. See Conjecture 4.5 and Theorem 5.1, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8> and <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=11>. The edge count $`nk+1`$ is feasible exactly when $`n\ge 2k+2`$. In this range Section 7 proves the sharper equality $`I(n,nk+1,1)=k(k+1)+1`$ whenever

```math
 \left\lfloor\frac{2jk}{3}\right\rfloor\le n\le
 \left\lceil\frac{2j(k+1)}{3}\right\rceil
 \quad\text{for some integer }j\ge 3.
```

Section 7 also gives an infinite family on which (2) alone falls short of the original $`k^2`$ target.

## 2. Splitting two sets and counting edges

An oriented line missing the vertices defines a **cut** $`X`$ with sides $`X^+,X^-`$. Identify $`X`$ with $`X^+`$, write $`-X`$ for the reverse cut, and call $`|X^+|`$ its rank. We can perturb its normal slightly without changing any sign. A generic normal gives distinct projections of the vertices. As a normal turns through a half-turn, the projection order of two vertices reverses exactly once if the endpoints are generic.

**Simultaneous splitting.** Suppose two disjoint sets of vertices $`A,B`$ are strictly separated by a line. For any $`0\le a\le |A|`$ and $`0\le b\le |B|`$ integral, one cut takes exactly $`a`$ vertices of $`A`$ and $`b`$ of $`B`$ on its positive side. This is Lemma 4.2 of Alon and Perles, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=6>.

Start with a generic separating normal that puts $`A`$ first in decreasing order of projection. Turn it through a half-turn and take the first $`a+b`$ vertices of $`A\cup B`$ in each generic order. The number from $`A`$ goes from $`\min(a+b,|A|)`$ to $`\max(0,a+b-|B|)`$. Only one pair can exchange across the chosen rank at any one angle. Indeed, simultaneous projection ties are disjoint pairs at different heights, since no three vertices are collinear. Thus the count changes by at most one at a time and takes the value $`a`$. Place the threshold in a gap avoiding all remaining vertices. Empty and full selections are allowed.

Suppose we prescribe $`p`$ row sizes on each set, summing to its size. Successively take the prescribed next row of each remaining set by one cut, removing the selected vertices from consideration. The original separation persists. After $`p-1`$ cuts give the remainder row $`p`$. Assign **every** vertex of $`G`$ the index of the first cut taking it, or $`p`$ if none does. Vertices in different rows are separated by the earlier of their two indices. This includes $`p=1`$, when all vertices have the same row.

For example, take an initial cut splitting the vertices into the totals of two lists of $`p`$ equitable parts each, the $`2p`$ parts equitable together. Such a cut exists by projection. This cut and the $`p-1`$ row cuts separate every pair from different parts, so

```math
 pC\ge e-S(n,2p). \tag{3}
```

**Two counts.** For a vertex set $`T`$ let $`\delta(T)=\sum_{v\in T}\deg_G(v)`$. For cuts $`R,S`$, call $`T=R\triangle S`$ the change and $`R^\sigma\cap S^\sigma`$ the agreements of sign $`\sigma\in\{+,-\}`$. In the average of the two crossing counts an edge between opposite agreements contributes one, an edge from a change vertex to an agreement contributes a half, and an edge inside $`T`$ contributes one if its endpoints have opposite $`S`$ signs. All other edges contribute zero.

Add $`p-1`$ row cuts as above. Let $`P`$ be the sum of $`B`$ over the actual agreement counts in each row of each sign. Let $`E`$ count the edges from $`T`$ to agreements in different rows, together with edges inside $`T`$ of opposite $`S`$ signs. Then

```math
 pC\ \ge\ e-\delta(T)/2-P+E. \tag{4}
```

Indeed, $`e-\delta(T)/2`$ counts agreement edges in full, edges with one endpoint in $`T`$ by half, and edges within $`T`$ by zero. At most $`P`$ agreement edges can be missed. Each edge counted by $`E`$ earns an additional unit. The proof works even if extra vertices were included with the agreements when prescribing rows.

For the average alone let $`a_\sigma=|T\cap S^\sigma|`$ and let $`F`$ count edges between opposite agreements. Then

```math
 C\ \ge\ \delta(T)/2-B(a_+)-B(a_-)+F. \tag{5}
```

Here $`\delta(T)/2`$ counts internal edges of $`T`$ once, so only same-sign pairs in $`T`$ need to be deducted.

## 3. Changing the sign of the degree term

Fix cuts $`X,Y`$. Put $`U=X\triangle Y`$, $`b=|U|`$ and $`v_\sigma=|U\cap Y^\sigma|`$. To complement the negative degree term in (4), we need an estimate with $`+\delta(U)/2`$. We obtain it by choosing one more cut and tracking vertices that change sign twice.

**Lemma 2.** Take an integer $`q`$ in the range below and define $`D_\sigma`$ for both signs by

```math
 \max(v_+,v_-)\le q\le\min(|Y^+|,|Y^-|),
 \qquad D_\sigma=|Y^{-\sigma}|+v_\sigma-q.
```

For any nonnegative integers $`q_1,\ldots,q_p`$ summing to $`q`$, there exist a sign $`z`$ and nonnegative integers $`c_i\le q_i`$ such that, with $`h=\sum_i c_i`$,

```math
\begin{aligned}
 (p+1)C\ \ge{}&e+\delta(U)/2-2\sum_i B(q_i)-B(D_+)-B(D_-)
 \\ &+ B(h+1)+\sum_i B(c_i)+h(v_z-v_{-z}).
\end{aligned}\tag{6}
```

If the ranks of $`X,Y`$ differ by at most one, then $`|v_+-v_-|\le 1`$, so the second line is at least $`B(h)+\sum_i B(c_i)\ge 0`$.

**Proof. Choosing the cut.** Form the lists $`L_\sigma=X^\sigma\cup Y^\sigma`$. In their combined projection order a vertex of $`U`$ occurs twice and every other vertex once. Select the first $`|L_-|`$ entries in decreasing projection order. If the boundary splits a double entry, count that vertex as half selected in each list. Then

```math
 \text{selected mass in }L_+ = \text{unselected mass in }L_-.
```

Choose generic, nonparallel normals realizing $`X,Y`$, possible by strictness even if the sign patterns agree or are opposite. Take the half-turn from $`X`$ to $`-X`$ that passes through $`Y`$. We use the portion from $`Y`$ to $`-X`$.

At the original threshold of $`Y`$ the two quantities before imposing the selection rank are $`|Y^+|,|Y^-|`$. Adjusting the selected prefix to equalize them moves them in opposite weak directions, so the common value is at least $`q`$. At the threshold of $`-X`$ the corresponding quantities are $`v_+,v_-`$, so there the common value is at most $`q`$.

Again at most one tied pair of distinct vertices can affect the boundary at an angle. Interchanging two doubles leaves the common value unchanged. For a double and a single the prefix takes one or two of their three entries if the boundary is internal. The selected contribution of the double to $`L_+`$ changes by a half and the single contributes either zero or one in the opposite direction, so the common value changes by a half. Two singles can change it by one, but in that case the values before and after are integers. Consequently a generic order attains $`q`$. A split double would give a half-integer, so a strict cut $`Z`$ realizes

```math
 |Z^\sigma\cap L_\sigma|=q \qquad(\sigma=+,-).
```

**Vertices changing twice.** Put

```math
 H=Y\triangle Z,\qquad W=X\triangle Z=U\triangle H,\qquad
 O=U\cap H,\qquad h=|O|.
```

All vertices in $`O`$ have one common $`X`$ sign $`z`$, also their $`Z`$ sign. Otherwise two of them would reverse their strict projection order from $`X`$ to $`Y`$ and again from $`Y`$ to $`Z`$ within a half-turn. If $`O`$ is empty take either sign.

The set $`Z^\sigma\cap L_\sigma`$ consists of the $`Y,Z`$ agreements of sign $`\sigma`$ together with the vertices in $`O`$ of that final sign. Indeed, a final $`\sigma`$ in $`H`$ belongs to $`L_\sigma`$ exactly when its original sign was $`\sigma`$. The two sets of size $`q`$ are separated by $`Z`$. Prescribe rows of sizes $`q_i`$ in each. Let $`c_i`$ count the vertices of $`O`$ in row $`i`$. The actual $`Y,Z`$ agreement counts there are $`q_i-c_i`$ on side $`z`$ and $`q_i`$ on side $`-z`$.

Write $`t_\sigma=|H\cap Z^\sigma|`$. Subtracting the agreements from the two $`Y`$ sides gives

```math
 t_z=|Y^{-z}|-q,\qquad t_{-z}=|Y^z|-q+h.
```

Each vertex of $`O`$ contributes one to $`v_{-z}`$ and one to $`t_z`$. Every vertex in $`W`$ occurs just once in these change counts, with its final sign. Thus $`|W\cap Z^\sigma|=v_\sigma+t_\sigma-h`$ and

```math
 |W\cap Z^z|=D_z-h,\qquad |W\cap Z^{-z}|=D_{-z}.
```

**Counting the degrees in $`O`$.** Add (4) for $`Y,Z`$ with these rows to (5) for $`X,Z`$. The resulting degree term is

```math
 \frac{\delta(W)-\delta(H)}2=\frac{\delta(U)}2-\delta(O).
```

We bound $`\delta(O)-E-F`$ by counting incidences at each vertex $`x\in O`$ in row $`i`$. Group its possible neighbors by their $`Z`$ sign.

* Of sign $`z`$, the $`Y,Z`$ agreements in other rows give edges counted by $`E`$. There remain at most $`q_i-c_i`$ agreements in its row and $`t_z-1`$ other vertices of $`H`$ on this side.
* Of sign $`-z`$, all $`X,Z`$ agreements give edges counted by $`F`$ since $`x`$ is itself an $`X,Z`$ agreement. Of the remaining $`D_{-z}`$ vertices in $`W`$ on this side, the $`t_{-z}`$ vertices in $`H`$ give edges counted by $`E`$. All of $`H\cap Z^{-z}`$ lies in $`W`$ because no vertex there belongs to $`O`$.

Each edge used in this subtraction has only one endpoint in $`O`$. The two subtractions for neighbors of sign $`-z`$ use disjoint sets. An edge within $`O`$ may remain in the bound at both endpoints, as required by the degree sum. Thus the remaining incidences at $`x`$ number at most

```math
 q_i-c_i+t_z-1+D_{-z}-t_{-z}
 =q_i-c_i+D_z-h-1+v_{-z}-v_z.
```

Combining with the pair counts, the total deduction from $`e+\delta(U)/2`$ is at most

```math
\begin{aligned}
 &\sum_i\big[B(q_i-c_i)+B(q_i)\big]+B(D_z-h)+B(D_{-z})
 \\ &\qquad+\sum_i c_i(q_i-c_i+D_z-h-1+v_{-z}-v_z)
 \\ &=2\sum_i B(q_i)+B(D_z)+B(D_{-z})
   -B(h+1)-\sum_i B(c_i)+h(v_{-z}-v_z).
\end{aligned}
```

Here $`B(a-c)-B(a)=-ac+B(c+1)`$ cancels the products $`q_i c_i`$ and $`D_z h`$. This proves Lemma 2.

### Two median ranks

We need two applications of (6). First suppose the ranks of $`X,Y`$ are $`\lfloor n/2\rfloor,\lceil n/2\rceil`$ in either order. Then $`b\equiv n\pmod 2`$, each agreement class has size $`(n-b)/2`$, and $`|Y^{-\sigma}|+v_\sigma=N=(n+b)/2`$ for each sign. With $`\rho=n\bmod 2`$, equitable $`q_i`$, and $`\lceil b/2\rceil\le q\le\lfloor n/2\rfloor`$, (6) gives for the resulting $`h`$

```math
 (p+1)C\ge e+\delta(U)/2-2S(q,p)-2B(N-q)
     +B(h+1)+S(h,p)-\rho h. \tag{7}
```

In particular, (4) and (7) yield

```math
\begin{aligned}
 pC&\ge e-\delta(U)/2-S(n-b,2p),
 \\ (p+1)C&\ge e+\delta(U)/2-S(n+b,2p+2) \qquad (pb\le n).
\end{aligned}\tag{8}
```

The first line uses equitable rows on both agreement classes. For the second, if $`b\lt n`$, take $`q=\lfloor pN/(p+1)\rfloor`$. The condition $`pb\le n`$ gives the upper limit on $`q`$. Since $`N\ge b+1`$, we have $`q\ge\lfloor N/2\rfloor\ge\lceil b/2\rceil`$. Removing the part $`N-q=\lceil N/(p+1)\rceil`$ from an equitable list for $`N`$ leaves the $`p`$ equitable parts of $`q`$. Repeating the list twice gives the stated cost. If $`b=n`$ the condition forces $`p=1`$ and $`\delta(U)=2e`$, so the second line follows from (3) with one cut.

Second, suppose $`X,Y`$ both have rank $`\lceil n/2\rceil`$. Now $`v_+=v_-=b/2`$ and the agreement counts differ by at most one. Splitting each equitably into $`p`$ parts makes all $`2p`$ parts equitable together, so the first line of (8) still holds. In (6) we may take

```math
 b/2\le q\le\lfloor n/2\rfloor,\qquad
 D_\sigma=b/2+|Y^{-\sigma}|-q. \tag{9}
```

The two sizes $`D_+,D_-`$ sum to $`n+b-2q`$ and differ by at most one. The two lists $`L_+,L_-`$ in the proof need not have equal sizes. Selecting exactly $`|L_-|`$ entries is what gives the required equality.

## 4. Three cuts with prescribed changes

**Lemma 3.** Let $`t_1,t_2`$ be nonnegative integers with $`t_i\equiv n\pmod 2`$ and $`t_1+t_2\le n`$. There are strict cuts $`X,Y,Z`$ of ranks

```math
 \lceil n/2\rceil,\quad\lfloor n/2\rfloor,\quad\lceil n/2\rceil
```

such that $`X\triangle Y`$ and $`Y\triangle Z`$ are disjoint and have sizes $`t_1,t_2`$, respectively.

The continuous partition behind this lemma is due to Jack G. Ceder, *Generalized sixpartite problems*, Theorem 3, p. 30, <https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3>. Ceder prescribes three masses repeated in opposite sectors. We give the continuous argument needed here, then round the masses and realize the resulting signs by strict cuts.

**Moving medians.** Replace each point by a circular Gaussian of total mass one and standard deviation $`\varepsilon\gt 0`$ in each coordinate. The sum $`\mu`$ gives mass zero to lines and positive mass to every open disk. For each normal of angle $`\theta`$ there is a unique positive half-plane $`M(\theta)`$ of mass $`n/2`$ by strict monotonicity and continuity in the threshold. Its threshold lies between the smallest and largest projections of the centers, by symmetry of each Gaussian. It varies continuously with $`\theta`$, since every subsequential limit still bisects by continuity of half-plane masses. Throughout, Boolean combinations of finitely many moving half-planes have continuous mass for continuously moving boundaries, by dominated convergence off the limiting lines. Reversing the normal complements the median up to a null set.

For fixed $`\theta`$ the function

```math
 \alpha\longmapsto\mu\big(M(\theta)\triangle M(\theta+\alpha)\big)
 \qquad(0\le\alpha\le\pi)
```

increases strictly from $`0`$ to $`n`$. To see this, compare two angles $`0\lt\alpha\lt\beta\lt\pi`$. Points that differ from the initial sign at $`\alpha`$ and recover it at $`\beta`$ have at most one initial sign, ignoring the three boundary lines. A pair of opposite initial signs with this property would reverse projection order twice. Thus on at least one initial open side the set of differing points grows by inclusion, up to boundaries. The growth there is strict in mass. Both later lines meet that open side, and their traces there are distinct, so the two later half-planes differ there on an open set. The masses changing in the two directions from the initial cut are equal by bisection. This proves strict increase in the interior. Interior angles give neither zero nor full difference, since the lines are nonparallel to the initial one.

Starting at $`Y=M(\theta)`$ choose forward medians $`Z`$ and $`-X`$ at difference masses $`t_2`$ and $`n-t_1`$, respectively. They occur in this order, allowing equality and the endpoints. Their angles relative to $`\theta`$ vary continuously by uniqueness and compactness of $`[0,\pi]`$. The set

```math
 A=(Y\triangle Z)\setminus(Y\triangle(-X))
   =(Y\triangle Z)\cap(Y\triangle X)
```

has at most one $`Y`$ sign up to null sets, by the same projection-order argument. The set is null directly if the angles coincide, if the first is zero, or if the second is $`\pi`$. The function $`\mu(A\cap Y^+)-\mu(A\cap Y^-)`$ is continuous and changes sign under $`\theta\mapsto\theta+\pi`$, since all three signs reverse. It has a zero, where $`\mu(A)=0`$.

At this choice the two changes are disjoint up to null sets. Each has half its mass on either side of $`Y`$, since the two cuts defining it bisect. This gives the following six possible sign patterns in $`X,Y,Z`$ order, listed cyclically with twice their masses.

```math
\begin{array}{c|rrrrrr}
 & +++ & -++ & --+ & --- & +-- & ++-\\ \hline
 2\,\text{mass} & n-t_1-t_2 & t_1 & t_2 & n-t_1-t_2 & t_1 & t_2
\end{array}\tag{10}
```

**Passing to points.** Let $`\varepsilon`$ tend to zero along a sequence. Pass to a subsequence on which the three unit normals, the bounded thresholds and the contributions of each Gaussian to all six cells converge. Each vertex now distributes one unit fractionally among the cells. It gives mass only to patterns respecting all its strict signs on the limiting lines, since the Gaussian mass outside any fixed neighborhood of its center tends to zero.

Allow a vertex every cell consistent with those strict signs. This nonempty set is a cyclic interval in (10), possibly the whole cycle. One prescribed sign selects three consecutive cells, any two select one or two consecutive cells, and three consistent signs select one cell.

For even $`n`$ the masses in (10) are integers. For odd $`n`$ all six are half-integers. In the latter case add

```math
 \tfrac12(1,-1,1,-1,1,-1)
```

to the six masses, making nonnegative integer capacities. Each cyclic interval loses at most half a unit. The number of vertices whose entire allowed set lies in that interval was at most its old mass, by the fractional distribution. This integer is still at most its new capacity. The same conclusion holds for any proper union of cells by adding over its maximal consecutive components, since an allowed set confined to the union lies in one component. The full cycle has capacity $`n`$.

Give each cell as many slots as its capacity. Every subset of vertices has at least its own size in neighboring slots, by applying the last bound to the union of its allowed cells. This is Hall's condition. For completeness, in a maximum matching start at any unmatched vertex and follow edges to allowed slots and matched edges back to vertices. An unmatched reachable slot would yield an augmenting path. Otherwise the reachable slots are all matched to reachable vertices distinct from the starting vertex, contradicting the condition for the reachable vertices. Thus an assignment fills all slots.

A limiting line contains at most two vertices. Perturb its defining affine function by a sufficiently small positive multiple of an affine function taking the assigned values $`+1`$ or $`-1`$ at the tied vertices. This preserves all strict signs and realizes either choice at each tie. Do so independently for the three lines. In (10) the first change occupies cells two and five and the second cells three and six, numbering from one. Both opposite pairs retain their totals. For odd $`n`$ the three positive counts change by $`+1/2,-1/2,+1/2`$ respectively. This proves Lemma 3, including zero changes and $`t_1+t_2=n`$.

## 5. Cancelling the degree sums

Take the cuts from Lemma 3 and write $`U=X\triangle Y`$, $`V=Y\triangle Z`$ and $`b=t_1+t_2`$. Then $`X\triangle Z=U\cup V`$ and

```math
 \delta(X\triangle Z)=\delta(U)+\delta(V).
```

This is an identity of vertex sums, including both incidences of edges between $`U`$ and $`V`$. Apply the pair estimates separately to the three pairs. No row cuts or additional lines need to agree between applications.

**For $`d=1`$**, use the first line of (8) on the adjacent pairs. On $`X,Z`$ use Lemma 2 in the equal-rank form (9). Suppose we can choose $`q`$ there so that two copies of its $`p`$ equitable parts and $`D_+,D_-`$ are equitable together. Their sum is $`n+b`$. The positive degree term at $`X,Z`$ cancels the other two, giving

```math
 (3p+1)C\ge 3e-S(n-t_1,2p)-S(n-t_2,2p)-S(n+b,2p+2). \tag{11}
```

**For $`d=2`$**, suppose $`pt_i\le n`$ for both changes. Use the second line of (8) on the adjacent pairs and the equal-rank version of the first line on $`X,Z`$. Now the two positive terms cancel the negative one, giving

```math
 (3p+2)C\ge 3e-S(n+t_1,2p+2)-S(n+t_2,2p+2)-S(n-b,2p). \tag{12}
```

In each case the three totals add to $`3n`$. To prove (1) we must realize the stated hypotheses with all parts in the three lists equitable **across** lists. Minimization within lists alone would give a cost in the wrong direction.

## 6. Equitable parts for all residues

If $`n\le 2p`$, (3) gives $`pC\ge e`$, which suffices. If $`d=2`$ and $`n=2p+1`$, take $`t_1=t_2=1`$. In (12) each adjacent total is $`2p+2`$ and the last total is $`2p-1`$, so every cost vanishes. In all remaining cases write

```math
 3n=(6p+2d)Q+r,\qquad Q\ge 1,\qquad 0\le r\lt 6p+2d.
```

We want $`r`$ parts of size $`Q+1`$ and all others of size $`Q`$. The adjacent lists consist of equal pairs of parts. Let $`z_i`$ count their large pairs in list $`i`$, so there are $`2z_i`$ large parts there. Let $`w=r-2z_1-2z_2`$ count the large parts for the endpoint pair. The required adjacent totals give

```math
 t_i=\begin{cases}
 n-2pQ-2z_i=(2Q+u_i)/3 & (d=1),
 \\ (2p+2)Q+2z_i-n=(2Q-u_i)/3 & (d=2),
 \end{cases}
 \qquad u_i=r-6z_i. \tag{13}
```

These are integers of the parity of $`n`$. Once the adjacent totals hold, the endpoint total is forced by the sum $`3n`$.

**Choice of large parts.** Write $`r=6a+s`$, $`0\le s\le 5`$. Use the row for $`s`$, except that the last two rows take precedence for the indicated values of $`d,r`$.

```math
\begin{array}{c|cc|c|c}
 &z_1&z_2&w&(u_1,u_2)\\ \hline
 s=0&a&a&2a&(0,0)
 \\ s=1&a&a&2a+1&(1,1)
 \\ s=2&a&a+1&2a&(2,-4)
 \\ s=3&a&a+1&2a+1&(3,-3)
 \\ s=4&a&a+1&2a+2&(4,-2)
 \\ s=5&a+1&a+1&2a+1&(-1,-1)\\ \hline
 d=2,\ r=6p+1&p&p+1&2p-1&(1,-5)
 \\ d=2,\ r=6p+3&p+1&p+1&2p-1&(-3,-3)
\end{array}
```

For $`d=1`$ we have $`a\le p`$, with only $`s=0,1`$ possible at $`a=p`$. Hence $`0\le z_i\le p`$ and $`0\le w\le 2p+2`$. For $`d=2`$ we have $`a\le p`$, with $`s\le 3`$ at $`a=p`$. At $`a=p`$ the ordinary rows for $`s=1,3`$ would exceed the endpoint capacity $`2p`$ by one. In each case the replacement moves a pair of large parts to an adjacent list. Thus $`0\le z_i\le p+1`$ and $`0\le w\le 2p`$.

**Feasibility of the cuts.** If $`Q\ge 3`$, then $`0\le 2Q\pm u_i\le 2Q+5\lt 3(Q+1)`$. By integrality $`0\le t_i\le Q`$. Since $`n\ge 2pQ`$, this gives $`b\le 2Q\le n`$ and $`pt_i\le n`$.

When $`Q=1,2`$ the congruence $`s\equiv -2dQ\pmod 3`$ leaves two residues in each case. Substitution in (13) gives the following pairs.

```math
\begin{array}{cc|cc}
 d&Q&s\ \text{and}\ (t_1,t_2)&s\ \text{and}\ (t_1,t_2)\\ \hline
 1&1&1\quad(1,1)&4\quad(2,0)
 \\ 1&2&2\quad(2,0)&5\quad(1,1)
 \\ 2&1&2\quad(0,2)&5\quad(1,1)
 \\ 2&2&1\quad(1,1)&4\quad(0,2)
\end{array}
```

The only applicable replacement here is $`d=2,Q=2,r=6p+1`$. Then $`(t_1,t_2)=(1,3)`$ and $`n=6p+3`$. In the ordinary rows $`b=2`$ and $`pt_i\le 2p\lt n`$. In the replacement $`b=4\le n`$ and $`3p\le n`$. This proves all conditions for Lemma 3 and (12), and gives $`b\le 2Q`$ whenever $`d=1`$.

**The endpoint in (11).** Reserve $`w\bmod 2`$ large parts for the two terminal sizes, except when $`w=2p+2`$, when we reserve two. Make the other terminal places small. The remaining $`2p`$ parts pair off equally. Let $`q`$ be the sum of one member from each pair. Then $`q\ge pQ\ge b/2`$. Since the terminal sum $`n+b-2q`$ is at least $`2Q\ge b`$, we also have $`2q\le n`$. Thus (9) applies. Its two terminal sizes have the prescribed sum and differ by at most one, so they are exactly the two reserved sizes in some order.

In (11) or (12) the total cost is now $`S(3n,6p+2d)`$. This proves Theorem 1.

## 7. Sharp consequences and the remaining gap

Let $`k\ge 1`$ be an integer and put $`K=k(k+1)`$. For $`j\ge 3`$ integral let $`a_1,\ldots,a_{2j}`$ be equitable parts of $`3n`$. The identity

```math
 B(a)=ka-K/2+\frac{(a-k)(a-k-1)}2
```

turns (2) into

```math
 j(C-K)\ge 3(e-nk)-\Delta_j,\qquad
 \Delta_j=\sum_i\frac{(a_i-k)(a_i-k-1)}2. \tag{14}
```

In particular $`\Delta_j=0`$ for $`2jk\le 3n\le 2j(k+1)`$. Let $`D`$ be the distance of $`3n`$ from that closed interval. Then $`\Delta_j\ge D`$, since each summand bounds both $`k-a_i`$ and $`a_i-k-1`$ from above. When $`D\le 2j`$ we have equality. Below the interval exactly $`D`$ parts are $`k-1`$ and the rest are $`k`$. Above it exactly $`D`$ are $`k+2`$ and the rest are $`k+1`$.

**Corollary 4.** The following conclusions hold whenever the indicated condition holds for some integer $`j\ge 3`$.

* If $`n\ge 2k+1`$ and $`j(2k-1)\lt 3n\lt j(2k+3)`$, then $`I(n,nk,1)=K`$.
* If $`n\ge 2k+2`$ and
  $`\lfloor 2jk/3\rfloor\le n\le\lceil 2j(k+1)/3\rceil`$, then

```math
 I(n,nk+1,1)=K+1,\qquad I(n,nk,1)=K,\qquad f(n,K+1)=nk+1.
```

Indeed, the first condition on $`3n`$ gives $`D\lt j`$, so at $`e=nk`$ integrality in (14) gives $`C\ge K`$. The second condition says $`2jk-2\le 3n\le 2j(k+1)+2`$, or $`D\le 2`$. Then $`\Delta_j\le 2\lt j`$, and the additional edge makes $`3(e-nk)-\Delta_j`$ strictly positive. Thus $`C\ge K+1`$ for every $`e\ge nk+1`$. These are exactly the bands where some inequality (2) forces $`C\ge K+1`$ at $`e=nk+1`$, since $`D\ge 3`$ allows $`C=K`$ in that inequality.

For sharpness use the convex construction of Alon and Perles, Section 3, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=3>. On a convex $`n`$-gon take all edges of cyclic lengths $`1,\ldots,k`$, where length is the shorter boundary distance in steps. There are $`n`$ edges of each length since $`2k\lt n`$. A line missing the vertices either leaves all vertices on one side or cuts the boundary in two gaps. An edge of length $`i`$ with separated endpoints must have a gap on its shorter arc. At most $`i`$ such arcs contain each gap, so the total is at most $`\sum_{i=1}^k 2i=K`$. When $`n\ge 2k+2`$ one may add one missing edge, increasing this bound by at most one. This proves both equalities and the inverse threshold.

For $`j=3p`$ these are the bands of Alon and Perles, Theorem 4.7(2)–(3), <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8>. Taking all $`j`$ gives, in particular, the second conclusion for

```math
 n\ \ge\ \max\left(2k+2,\left\lfloor\frac{2k(k-2)}3\right\rfloor\right).
```

Indeed, consecutive intervals $`[2jk-2,2j(k+1)+2]`$ for $`3n`$ overlap or touch once $`j\ge k-2`$, since the next left endpoint minus the current right endpoint is $`2(k-j)-4`$. Start at $`j=\max(3,k-2)`$.

**Why this is partial.** Take $`n=7a`$, $`k=3a`$, $`e=nk+1`$ for any integer $`a\ge 32`$. Put $`y=3n/(2j)`$. Bounding the sum of squares of the parts from below by $`2jy^2`$ gives

```math
 \frac{3e-S(3n,2j)}{j}
 \le k^2-(y-k)^2+y+\frac3j.
```

For $`j=3`$ we have $`y=7a/2`$, and for $`j\ge4`$ we have $`y\le 21a/8`$. Thus $`|y-k|\ge 3a/8`$ throughout. The right side is at most $`k^2-9a^2/64+7a/2+1\le k^2-1`$. Even after integer rounding, all the bounds (2) together permit $`C=k^2-1`$ here. This is a limitation of the inequalities. It gives no drawing violating Conjecture 5.4. The general conjecture, the full inverse problem and the proposed formula of Alon and Perles for arbitrary edge counts do not follow from this argument.
