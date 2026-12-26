# Six cuts and the Erdős–Lovász–Simmons–Straus line crossing conjecture through $`k=404`$

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The threshold

Draw a simple graph $`G`$ with $`e`$ straight edges on $`n\ge1`$ distinct points of the plane, no three collinear. Edges may cross. Let $`C`$ denote the largest number of edges separated by one line avoiding the vertices. We count an edge when its endpoints lie in opposite open half-planes, even if other edges cross the line at the same point.

**Theorem.** For every integer $`1\le k\le404`$, if $`e\gt nk`$ then $`C\ge k^2`$. In fact for $`n\le4k`$ and every positive integer $`k`$, the same hypothesis gives $`C\ge k(k+1)+1`$.

This proves a finite range of Conjecture 5.4 of P. Erdős, L. Lovász, A. Simmons and E. G. Straus, *Dissection graphs of planar point sets*, pp. 139 and 149, <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=11>. Their Problem 5.3 asks for the inverse extremum at arbitrary thresholds.

We follow N. Alon and M. A. Perles, *On the intersection of edges of a geometric graph by straight lines*, Discrete Mathematics 60 (1986), 75–90, pp. 75 and 84, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=1> and <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=10>. They use open edges and state the conjecture at $`nk+1`$. Transverse interior crossings persist under small perturbations. If the line contains an edge, a small rotation through an interior point keeps that crossing as well. Alon and Perles proved the stronger value $`k(k+1)+1`$ in bands including $`n\ge2k^2`$ and announced further exact cases, including $`n=3k`$ and $`n=2k+3`$ at $`e=nk+1`$. See their Theorem 4.7 and Remarks (1)–(2) following Theorem 4.8, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8> and p. 84 above.

We use two results from our companion paper **[I]**, OpenAI Codex and Cinna Davis, *How many edges can one line cross?*, 26 December 2026, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lovasz-simmons-straus-line-crossings/PROOF.md>. They are inequality (2) and Lemma 3, restated in Section 3 below. Our counting argument extends the two-cut and doubled-list arguments of [I], Sections 2–3.

We may delete edges down to $`e=nk+1`$, so $`n\ge 2k+2`$, and it suffices to prove $`C\gt k^2-1`$. Section 2 treats dense graphs by counting missing pairs. For larger $`n`$ the bounds of [I] give a sequence of quadratics in $`n`$. The most costly gap is just above $`4(k+1/2)`$. To fill it we choose six lines so that no vertex changes sign twice. This lets us subtract a half-degree sum for each successive change and restore their sum with the endpoint cuts. The auxiliary line used to restore it can cause some vertices to return to their initial sign. Sections 6–12 bound the cost of these returns. The last estimate is

```math
 13C\ \ge\ 6e+3n-\frac{95}{137}n^2-\frac72
 \qquad (14n/137\ge156).
```

For smaller drawings we use the same construction with symmetric endpoint ranks or with a correction from just one of the two large changes. Two further gaps require estimates of their own. Section 13 combines the bounds and treats the first integer $`n`$ above $`4(k+1/2)`$ where the order-four estimate fails at $`k=404`$.

## 2. Balanced cuts for the dense range

An oriented cut $`X`$ gives signs $`\sigma_X(v)\in\{+1,-1\}`$ according to whether the projection on its normal is above or below a threshold. All cuts of the finite set are strict. We write $`X^\pm`$ for the two sides, identify $`X`$ with $`X^+`$ in set operations and call $`|X^+|`$ its rank. A balanced cut has side sizes differing by at most one.

Suppose $`n\le4k`$, $`e=nk+1`$ and $`C\le k^2+k`$. Write

```math
 N_0=\lfloor n/2\rfloor,\qquad s=N_0-k,\qquad
 \alpha=(n-1)/2-k,\qquad D=2s\alpha-s^2 .
```

Then $`s\ge1`$, $`n\ge4s`$, and the drawing has $`\alpha n-1`$ nonedges. A balanced cut has at most $`D-1`$ nonedges internal to its sides combined. Indeed, the number of internal pairs is $`N_0(N_0-1)`$ for even $`n`$ and $`N_0^2`$ for odd $`n`$. Subtract at least $`nk+1-k^2-k`$ internal edges. This gives the assertion with $`D=s(s-1)`$ and $`D=s^2`$, respectively. For even $`n`$, taking side sizes $`N_0-1,N_0+1`$ raises the bound to $`D`$.

### A rotating sequence

Choose balanced cuts $`X_i`$ in increasing order of generic normal angles, with $`X_{i+H}=-X_i`$ at the antipodal angle for some $`H`$. For even $`n`$ take the top $`N_0`$ projections and record each exchange at that rank in a half-turn. Only one pair can exchange there at a time, since simultaneous ties are at distinct heights. For odd $`n`$ start with the top $`N_0`$, insert the union of the two top sets at each exchange, and finally add the next projection to end at the complement of the starting set. Each union is a top set of size $`N_0+1`$ near the tie. Choose strictly increasing generic angles by taking small offsets at the events and use the exact antipode for the last cut. Repeat the sequence antipodally. In the odd case ranks alternate and each step flips one sign. In the even case a step flips two.

Put $`d(i,j)=|X_i\triangle X_j|`$. For a fixed $`i`$ and $`i\le j\le i+H`$, this distance is nondecreasing on the indices of each fixed rank. Indeed, among the top projections of a fixed number of points the count of initial positives cannot increase. A positive starts above each negative and their projection order reverses just once in a half-turn. The same argument works backwards with the last cut fixed.

Write $`n=2sq+R`$, $`0\le R\lt2s`$, so $`q\ge2`$, and put $`t=2s+R`$. We will use pairs at distance $`t`$ inside a common half-turn. Every starting cut has a partner at this distance. For even $`n`$ the target is even and the distances in units of two change by at most one. For odd $`n`$ the distances change by one.

### The signed graph

Fix one such half-turn. For each pair $`L,M`$ in this order at distance $`t`$, let $`T(L,M)`$ consist of the mismatching vertices, each labelled by its sign at $`L`$. On the $`2n`$ signed copies make a graph $`J`$ by taking, for every such $`T`$, all nonedges of the drawing joining opposite labels in $`T`$. A given nonedge occurs in at most one signed version. If its endpoints go from signs $`+,-`$ to $`-,+`$, their relative projection reverses in that direction during this half-turn, so the other orientation is impossible.

For a signed subset $`A`$ put

```math
 P(A)=e_J(A)-\alpha|A|+D,
```

where $`e_J(A)`$ counts induced edges. We first show $`P(T)\ge1`$. Charge nonedges internal to $`L`$ and then those crossing $`L`$ between the mismatch set and its complement. The latter are internal to $`M`$, so each charge is at most $`D-1`$. The complement has size $`2s(q-1)`$. Split it successively into groups of size $`2s`$ by taking, among the remaining points, those that disagree with $`L`$ at a suitable cut. The sequence from $`L`$ to its reverse attains the desired number. For even $`n`$ if an exchange skips it, insert the top $`N_0-1`$ set at the exchange, deleting the outgoing point before adding the incoming one. This is a strict cut after a small perturbation. It costs at most $`D`$ internal nonedges. Each split charges all remaining nonedges crossing $`L`$ between its two pieces to internal nonedges of the splitting cut. There are $`q-2`$ splits. Inside each group there are at most $`s^2`$ pairs crossing $`L`$, and inside the mismatch set its crossing nonedges are in $`J[T]`$. Hence

```math
 \alpha n-1\le qD-2+(q-1)s^2+e_J(T).
```

Using $`n-t=2s(q-1)`$ and $`D+s^2=2s\alpha`$ proves the claim.

At sizes $`2s,2s+1`$ bipartiteness gives $`P(A)\le0,s-\alpha`$, respectively, both at most $`1/2`$. At sizes $`4s,4s+1`$ split $`A`$ by whether its labels agree with a rotating balanced cut. The agreement count changes by at most two per step and ends at its complement. Two copies of the same vertex always give one agreement. Thus at size $`4s`$ we can reach $`2s`$ or $`2s\pm1`$ agreements, and at size $`4s+1`$ we can reach $`2s`$ or $`2s+1`$. Applying $`\lfloor a^2/4\rfloor`$ to the two group sizes $`a`$ bounds the sum of their internal edge counts by $`2s^2`$ or $`2s^2+s`$, respectively. Across this split every edge of $`J`$ represents a distinct nonedge internal to the cut. Adding $`D-1`$ yields $`P(A)\le-1,s-\alpha-1`$ respectively.

This already rules out $`R=0,1`$. Among sets with $`P\gt1/2`$ and sizes from $`2s+2`$ through $`4s-1`$, join two if at most two elements are lost and at most two gained. In any component choose $`W`$ maximizing $`P`$. Then $`W\cap A`$ and $`W\cup A`$ belong to the component for every member $`A`$. Induct along a path from $`W`$. The intersection and union change by at most the same numbers of losses and gains, so their new sizes lie between $`2s`$ and $`4s+1`$. By the four size bounds either new set with value above $`1/2`$ is still in the component. Thus both values are at most $`P(W)`$. Counting induced edges gives

```math
 P(W\cap A)+P(W\cup A)\ge P(W)+P(A)\gt P(W)+1/2,
```

so both exceed $`1/2`$. For members $`T,T'`$ of size $`t`$, writing $`w=|W|`$, we get

```math
 |T\cap T'|\ge\max\{4s+4-w,\ 2t+w-8s+2\}\ge R+3. \tag{1}
```

The first bound counts intersections inside $`W`$. The second uses $`|T\setminus W|,|T'\setminus W|\le4s-1-w`$ to bound the union. Their average is $`R+3`$.

### Paths of pairs

We now construct two members violating (1). Divide distances and targets by two for even $`n`$ only. In the array of pairs $`i\le j\le i+H`$ adjacent entries along a row or column differ by at most one in these units. For either target $`t,n-t`$ in original units, the solutions in a row form an interval with spacing one for even $`n`$ and two for odd $`n`$. Indeed, in the odd case $`d(i,j)\equiv j-i\pmod2`$, and the fixed-rank monotonicity applies on the required parity. Columns have the same property in reverse order.

Two consecutive rows have solutions at most one column apart. This remains true if truncated at a common right end where both distances are at least the target. If the solution intervals intersect, use their spacings. If separated by at least two columns, take a column strictly between them. It is common to both rows, since the left and right ends move by at most one. Before the first solution distances are strictly below target, and after the last strictly above, by the unit step bound and the end values. Thus the entries in the intermediate column would differ by at least two. Here an interval means the span of the solutions, with any parity gaps inside the span ignored.

Fix $`b=i+H`$ and choose $`j,h`$ with $`d(i,j)=t`$, $`d(i,h)=n-t`$. Then $`d(h,b)=t`$. In the triangle $`i\le a\le j'\le b`$ we can join $`(i,j)`$ to $`(h,b)`$ by solutions at distance $`t`$. Stop advancing rows at the first $`a`$ with $`d(a,b)=t`$. All earlier rows end above target. Join the solutions of adjacent rows as just shown, moving along each row's solutions as needed. Finally traverse the solutions in column $`b`$. Within one row or column a move flips at most two signs in the moving cut. In a transition between adjacent rows at most four signs flip in the two cuts combined. A flip at just one end toggles membership, and replacing a signed copy by its opposite takes two flips. Since sizes stay equal, the signed sets lose and gain at most two elements each. They therefore lie in one component for this half-turn.

It remains to choose the half-turn. Let $`U=X_i\triangle X_j`$, $`V=X_i\triangle X_h`$, and let $`E`$ be the smaller set minus the larger, taking $`U`$ first in a tie. The signed intersection of the two endpoint sets above has size

```math
 |U\setminus V|=\max(0,2t-n)+|E|\le R+|E|.
```

Indeed $`X_b=-X_i`$. All points of $`E`$ have one initial sign. The earlier of the two mismatch sets can lose points of only one initial sign on passing to the later set, since opposite losses would reverse a pair's projection order twice. Also the larger set has at least as many of each initial sign. At size $`d`$ the signs divide equally, with any extra on the initial majority side, by the two balanced ranks. Thus the one-sign assertion holds even if the smaller set comes later.

Set $`z=\sum_{v\in E}\sigma_{X_i}(v)`$. Move $`i`$ through a half-turn, choosing $`j,h`$ for the two targets independently by the adjacent-row rule. Within each row we may move along either solution interval. End at the original choices translated by $`H`$, so $`z`$ negates. Its step size is at most four, as follows from

```math
 2z=\sum_{v\in X_j\triangle X_h}\sigma_{X_i}(v)
 \ \pm\left(\sum_{v\in U}\sigma_{X_i}(v)-\sum_{v\in V}\sigma_{X_i}(v)\right)
```

with sign fixed by the smaller target. The parenthesis is zero for even $`n`$, and of absolute value at most one for odd $`n`$. On a simultaneous move the first sum changes by at most $`2\cdot2+2+2`$ for even $`n`$ and $`2+1+1`$ for odd $`n`$. A move within a row changes at most two signs of one later cut. Hence some choice has $`|E|=|z|\le2`$. Taking the signed graph for that half-turn, the path just constructed contradicts (1). This proves the dense assertion.

## 3. Pair counts and the available orders

Let $`B_2(a)=a(a-1)/2`$ and write $`S(u,p)`$ for the sum of $`B_2`$ on $`p`$ nonnegative integer parts of $`u`$ differing by at most one. Call these parts equitable. For later use, if a random integer $`A`$ is a floor or ceiling of $`u\ge0`$ with mean $`u`$, then

```math
 \mathbb E S(A,p)=\frac{u^2}{2p}-\frac u2+
 \frac p2\{u/p\}(1-\{u/p\})\le\frac{u^2}{2p}-\frac u2+\frac p8 . \tag{2}
```

Indeed the linear interpolation of $`S`$ has slope $`j`$ from $`pj`$ to $`p(j+1)`$, since each increment there replaces $`j`$ by $`j+1`$ in one part. Braces denote fractional part.

For a vertex set $`H`$ let $`d(H)`$ sum its degrees. In a pair of cuts $`R,S`$ call $`H=R\triangle S`$ the change and $`R^\sigma\cap S^\sigma`$ the agreements of sign $`\sigma`$. The average of the two crossing counts gives weight one between opposite agreements, one half from a changer to an agreement, and one between changers of opposite final signs. All other weights are zero.

We use the simultaneous splitting lemma of Alon and Perles, Lemma 4.2, pp. 80–81, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=6>. From each of two strictly separated sets take a prescribed number of vertices on the same side of one cut. To see this, rotate a separating normal through a half-turn and keep the prescribed total of highest projections of the two sets. The number from the first set runs between the feasible extremes in steps of at most one, by the single pair at the rank boundary. Pick a generic angle and a threshold in the gap missing all vertices. This includes empty or full selections.

In particular, partition each agreement class into $`p`$ rows of prescribed sizes by taking its next row simultaneously with the other class, removing both rows and repeating. This takes $`p-1`$ cuts, which we call peels. Give **every** vertex the first index at which it is selected, or $`p`$ if there is none. Distinct rows ensure a crossing on the earlier peel. The construction works with extra points included in the two classes if the augmented sets are separated. Actual agreements in a row are then counted separately from extra points.

For $`a_{\sigma i}`$ actual agreements of sign $`\sigma`$ in row $`i`$ and $`b_\sigma=|H\cap S^\sigma|`$, the two estimates we need are

```math
 \begin{aligned}
 pC&\ge e-d(H)/2-\sum_{\sigma,i}B_2(a_{\sigma i}),
 \\ C&\ge d(H)/2-\sum_\sigma B_2(b_\sigma).
 \end{aligned} \tag{3}
```

We record exactly which additional units can be used. In the first estimate $`e-d(H)/2`$ counts an edge with zero, one or two changing ends with weights $`1,1/2,0`$ respectively. The average and the peels cover this except possibly within an agreement part. Each missing pair in such a part saves one unit. Each peel crossing involving a changer and each edge between opposite changers in the average provide separate extra units. In the second estimate $`d(H)/2`$ has weights $`0,1/2,1`$. The average covers this after the indicated deductions. Each missing same-sign pair of changers and each edge between opposite agreements provides one unit. These statements hold separately in each application of (3).

### Orders from three cuts

For a positive real $`M`$ we will use bounds of the form

```math
 C\ge\frac{2e+n}{M}-\frac{n^2}{M^2}-\frac14. \tag{4}
```

We call $`M`$ the order of this estimate. For every integer $`j\ge3`$, inequality (2) of [I] states $`jC\ge3e-S(3n,2j)`$. By (2) here this gives (4) at $`M=2j/3`$. It includes the even orders of Alon and Perles, Theorem 4.4, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8>.

We need also $`M=5`$. Lemma 3 of [I] gives three cuts of ranks $`\lceil n/2\rceil,\lfloor n/2\rfloor,\lceil n/2\rceil`$ with disjoint successive changes of sizes $`t_1,t_2`$ whenever these are nonnegative integers of parity $`n`$ with $`t_1+t_2\le n`$. The continuous partition into opposite sectors underlying that lemma is due to J. G. Ceder, *Generalized sixpartite problems*, Theorem 3, p. 30, <https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3>.

Write $`n=5a+r`$, $`0\le r\lt5`$. Take $`t_1=t_2=t=a+(r\bmod 2)`$. Then $`2t\le n`$ for $`n\ge2`$, and $`t\equiv n\pmod2`$. Each adjacent agreement class has size $`(n-t)/2`$. Use the first estimate of (3) with two equitable rows on each adjacent pair, then the second estimate on the endpoint pair. The endpoint change is the disjoint union and has $`t`$ of each sign by the equal endpoint ranks. The degree sums cancel, giving

```math
 5C\ge2e-4S((n-t)/2,2)-2B_2(t)=2e-2S(n,5).
```

Indeed $`(n-t)/2=2a+\lfloor r/2\rfloor`$, so two copies of its two parts together with $`t`$ are equitable. This proves (4) for 5 by (2). The case $`n=1`$ is immediate.

## 4. Moving and rounding lines

We give the geometric details common to the remaining constructions. Replace each point by a circular Gaussian of mass one and common standard deviation $`\varepsilon\gt0`$. The resulting measure is positive on every open disk and gives lines mass zero. An oriented normal and a rank strictly between zero and total mass determine a unique positive half-plane of that mass. Its threshold varies continuously by strict monotonicity in the threshold and continuity of mass. All finite Boolean combinations of continuously moving half-planes have continuous mass by dominated convergence away from the limiting lines.

### Choosing an angle

With total mass $`N`$ in any fixed units, fix a first cut of rank $`A`$. As the normal of a second cut of rank $`A'`$ turns forward from the first normal to its antipode, the mass of their symmetric difference increases continuously and strictly from $`|A-A'|`$ to $`N-|A+A'-N|`$. The endpoint values follow by nesting or complementary nesting. At interior angles all four strict sign combinations have positive mass, so both endpoint inequalities are strict. Compare two interior angles. If mismatches were lost on both initial sides, points of the two initial signs witnessing these losses would reverse strict projection order twice. On at least one side the mismatches therefore grow by inclusion off the boundaries. Growth is strict in mass there, since the two distinct later lines both meet the open side and give different traces. The mismatch masses on the two initial sides have fixed difference $`A-A'`$, proving strict growth of the total. The angle realizing any prescribed intermediate distance varies continuously by compactness and uniqueness, including when the distance reaches an endpoint.

When the two lines are nonparallel at angular distance less than $`\pi`$, rotate about their intersection between these angles. Every point off the boundaries changes sign at most once. The swept mass increases strictly, since each added open sector has positive mass. We may therefore place intermediate cuts at any strictly increasing sequence of intermediate cumulative distances. They depend continuously on the endpoints and the distances.

### Integral signs

For $`l`$ cuts with at most one sign change per point off the boundaries, list the $`2l`$ possible words cyclically. Start with all plus, take successively longer initial strings of minus signs up to length $`l-1`$, then take the negatives of those $`l`$ words in the same order. Each sign condition selects $`l`$ consecutive entries. Assume all ranks stay bounded away from zero and full mass as $`\varepsilon\to0`$. The thresholds stay bounded by the bounded centers and vanishing tails. Pass to a common subsequence on which the normals, thresholds, bounded parameters and the contributions of each Gaussian to each word all converge. The limiting word masses in vertex units sum to $`n`$. Each vertex contributes one unit distributed among words respecting every strict sign at the limiting lines. Its allowed set of words is a cyclic interval. Indeed choose any allowed entry, which exists by this fractional assignment, and break the cycle at the opposite entry, excluded by each imposed sign. With no imposed signs the whole cycle is allowed.

Suppose integer capacities totaling $`n`$ are chosen so that every cyclic interval loses less than one unit from its limiting mass. The vertices confined to any one interval still fit, since their number is an integer. For any subset of vertices take the union of its allowed sets. If proper, sum the preceding bound on its interval components, each vertex being confined to one component. If full, use total capacity. This is Hall's condition for assigning vertices to slots of the chosen capacities. Indeed, if a maximum matching leaves a vertex unmatched, follow alternating paths from it to allowed slots and back along matched edges. Every reachable slot must be matched, or one could augment. Its mate is a reachable vertex other than the starting one, contradicting the condition. Finally at most two vertices lie on any limiting line. Add to its defining affine function a small multiple of an affine function taking the assigned signs there. This realizes any assignment and preserves all strict signs. Do this independently at each line. The assigned words still have disjoint successive changes.

One choice of capacities uses cumulative masses $`u_j`$, starting at $`u_0=0`$. With a single uniform $`\xi\in[0,1)`$, take successive differences of $`\lfloor u_j+\xi\rfloor`$. Each cyclic interval rounds to a floor or ceiling of its mass with the correct mean, by telescoping and integrality of $`n`$. Thus each has variance at most $`1/4`$. Ranks, adjacent agreements of a specified sign, individual gains or losses, endpoint changes **of one specified sign** and like-sign endpoint unions are all intervals in the word list. An unsigned change need not be an interval.

### Two continuous equations

We will use the following elementary winding argument. Suppose a continuous pair of real functions depends on an initial angle modulo $`2\pi`$ and a parameter in $`[0,c_0]`$. At zero parameter let the pair negate under angle shift by $`\pi`$, and at $`c_0`$ let its first coordinate be strictly positive. Then the pair has a common zero. Otherwise divide by its length. At zero parameter a continuous argument on the angle interval changes by an odd multiple of $`\pi`$ on a half-turn, the same multiple at each starting angle by continuity. The full winding is odd. At $`c_0`$ the image lies in an open semicircle and has winding zero. The winding cannot change continuously between integers. Equivalently one can lift the argument on the parameter rectangle and compare its two angle ends.

## 5. An estimate of order 11/2

We prove that (4) at $`M=11/2`$ holds with a further deduction of $`9/2`$ whenever $`n\ge 100`$. First take any positive integer $`u\equiv n\pmod2`$ with $`4u\lt n`$.

### Three disjoint changes

For the smoothed measure in vertex units, start at angle $`\theta`$ and use four successive ranks with deviations $`c,-c,c,-c`$ from $`n/2`$, where $`0\le c\le u/2`$. Choose each next normal forward at distance $`u`$ in symmetric difference, using Section 4. At coincident normals the distance is $`2c`$ and at antipodes it is $`n`$. All angles lie in an arc shorter than a half-turn. Indeed, if the step after cut $`i`$, numbering from zero, first reached or passed the antipode of the initial normal, the prospective cut of the next rank at that antipode would be within $`u`$ of the initial complement. Its distance from cut $`i`$ would be at least $`n-iu-u\gt u`$ since $`i\le2`$. This contradicts monotonicity.

For each consecutive triple take the mass of $`+-+`$ minus the mass of $`-+-`$. At most one pattern occurs off the boundaries, by projection reversal. The pair of differences negates at $`c=0`$ on a half-turn of $`\theta`$. At $`c=u/2`$ nesting gives $`(u,-u)`$. Section 4 gives a zero with $`c\lt u/2`$, so the angles increase strictly. Each triple is concurrent. Otherwise near the intersection of its two outer lines the middle cut has constant sign, giving an open sector with a returning pattern, of positive mass. The triples share two nonparallel lines, so all four are concurrent. This rules out two changes even at the two nonadjacent steps.

In cyclic order the word masses are

```math
 (M_0,a,b,a,M_0,b,a,b),\qquad M_0=(n-3u)/2,\quad
 a=u/2-c,\quad b=u/2+c .
```

Indeed each change has mass $`u`$ and signed difference given by the rank increment. The two constant cells have equal mass by the sum of the endpoint ranks. In the limit round $`a`$ down and $`b`$ up to $`u-\lfloor a\rfloor`$, leaving the two integral constants alone. The errors alternate with equal magnitudes below one when the constants are skipped. Every cyclic interval loses less than one, so Section 4 gives strict cuts $`X_0,\ldots,X_3`$. Their changes $`H_1,H_2,H_3`$ are disjoint of size $`u`$, with the same initial sign counts for the two outer changes and the reverse counts for the middle one. The adjacent agreement classes each have size $`(n-u)/2`$ and the endpoint classes each have size $`M_0`$.

### Rows, columns and the edge count

Write $`W=H_1\cup H_2\cup H_3`$, $`U=V(G)\setminus W`$. Use initial signs throughout. Average the endpoint cuts and peel the two agreement classes of $`U`$ into two equitable rows each, using identical quotas on the two sides. This costs at most $`2C`$. Separately, for each $`H=H_i`$ average its bounding cuts and add all of $`H`$ to both of their agreement lists. Split these augmented lists into three equitable columns each, with identical quotas, by two peels. Each such system costs at most $`3C`$ and has its own columns.

Here is why the peels on overlapping lists exist. The exclusive sets have equal size and are strictly separated. Take the top $`2Q`$ projections with shared points doubled for common next quota $`Q`$, and rotate from one exclusive set ahead of the other to the reverse. The selected exclusive-count difference starts nonnegative and ends nonpositive. A single exchanging with a double changes it by at most one, and two doubles have no effect. An exchange of singles can jump by two only between even values, since it leaves no split double. A split double would leave an odd difference, so zero occurs with no split. Take a strict cut and remove the selected points from both lists. Equal sizes and separation of the exclusive sets persist. Assign all vertices indices as in Section 3.

Let $`e(A,B)`$ count edges between disjoint sets. Write $`L_H`$ for the number of same-sign pairs of $`H`$ in a common row. The endpoint system contributes at least

```math
 e-\tfrac12 e(W,U)-S(n-3u,4)-\sum_H L_H
       -\sum_{i\lt j}e(H_i,H_j). \tag{5}
```

In addition there is one unit on each edge from $`W`$ to $`U`$ in different rows and one on each edge between different changes with opposite initial signs. In fact the endpoint average gives half on $`W,U`$ edges and one on opposite signs within $`W`$. The peel covers different rows. Pairs between different changes have been subtracted entirely in (5).

In the system for $`H`$ write $`a_i,b_i`$ for its counts of the two signs in column $`i`$, $`h_i=a_i+b_i`$, and $`K_H=\sum_i(B_2(a_i)+B_2(b_i))`$. Let $`F_H`$ count missing pairs from $`H`$ to its complement in a common column. This system contributes at least

```math
 e+\tfrac12 e(H,V(G)\setminus H)-S(n+u,6)
       +K_H+2\sum_i a_i b_i+F_H . \tag{6}
```

Indeed, to reach the displayed edge weights a mixed edge needs a peel in addition to its half from the average. In a column of quota $`Q`$ per side, writing $`a,b,h`$ for its counts, the two exclusive classes have size $`Q-h`$. The possible loss in that column before restoring missing mixed pairs is at most

```math
 2B_2(Q-h)+2h(Q-h)+B_2(a)+B_2(b)
   =2B_2(Q)-B_2(a)-B_2(b)-2ab .
```

Pairs in different columns get the required peel. This proves (6).

Adding (5) and the three copies of (6) cancels the half terms at $`U`$ and restores exactly the subtracted edges between changes. To cancel $`L_H-K_H`$ it suffices to find a unit for each same-sign pair of $`H`$ in one row and distinct columns. We call such a pair a demand.

### Allocating shared edges

Put $`q=\lfloor(n+u)/6\rfloor`$, $`l=\lceil(n-3u)/4\rceil`$ and assume $`4q-2l\ge4u`$. For one sign in $`H`$, take $`a_i`$ to count that sign and $`b_i`$ the other. Let $`z=\sum_i a_i`$ and let $`d`$ count this sign in $`W\setminus H`$. At a vertex of the chosen sign in column $`i`$ and row $`j`$ make available

* $`b_i`$ units,
* one for each point of $`U`$ in this column outside row $`j`$,
* one for each point of $`W\setminus H`$ in this column of the opposite sign.

The first items sum over both signs to $`2\sum_i a_i b_i`$. The others come from the extra units of (5) for edges and from $`F_H`$ for missing pairs. A missing pair between changes is restored separately in both applications of (6). An existing edge between changes has only one shared unit.

For a demand in columns $`i,r`$, the two columns contain at least $`4q-2(h_i+h_r)`$ exclusive vertices. At most $`2l`$ lie in $`U`$ in the specified row and at most $`d`$ lie in other changes of the same sign. Adding $`b_i+b_r`$ shows the two endpoints have together at least

```math
 4q-2l-d-(h_i+h_r)-(a_i+a_r)\ge3u-d-z \tag{7}
```

units before sharing. In either outer change $`d=u`$, and in the middle one $`d=2(u-z)`$.

For each outer demand take $`1/u`$ of each unit at its two endpoints. This provides at least one by (7). At any vertex the fraction used per unit is at most $`(z-a_i)/u`$. On an edge shared by the two outer changes the relevant opposite sign totals sum to $`u`$, so their fractions sum to at most one.

In the middle change (7) gives at least $`u+z\ge2z`$. At either endpoint, in a given outer system there are $`z`$ outer vertices of the opposite sign. If $`a`$ of them share its column in that system, the outer allocation could have taken at most $`a(z-a)/u\le z^2/(4u)`$ from this endpoint's units. Thus across two endpoints and two outer systems at least $`2z-z^2/u\ge z`$ remains. For $`z\gt0`$ take $`1/z`$ of each remaining unit at both endpoints per demand. There are at most $`z-1`$ uses at any vertex. For $`z=0`$ there is no demand. This proves

```math
 11C\ge4e-3S(n+u,6)-S(n-3u,4). \tag{8}
```

For $`n\ge100`$ take the largest integer $`u\equiv n\pmod2`$ at most $`n/11-4`$. It is positive, $`4u\lt n`$, and

```math
 4q-2l-4u\ge (n-11u)/6-6\gt0.
```

The 18 and 4 parts have means differing from $`2n/11`$ by $`(u-n/11)/6`$ and $`-3(u-n/11)/4`$. Hence their excess half-sum of squared means, weighted by part counts, is $`11(u-n/11)^2/8`$. The within-list rounding costs at most $`22/8`$ by (2). Divide (8) by 11 and use $`|u-n/11|\lt6`$ to obtain (4) at order $`11/2`$ with the stated further deduction of $`9/2`$.

## 6. The endpoint cut and the cost of a return

We now give the version of the doubled-list argument that allows unequal quotas. For strict cuts $`X,Y`$ put

```math
 U=X\triangle Y,\quad v_\sigma=|U\cap Y^\sigma|,\quad
 L_\sigma=X^\sigma\cup Y^\sigma,\quad m_\sigma=|L_\sigma|,\quad
 \delta=|Y^+|-|X^+|=v_+-v_- .
```

Choose integers $`v_\sigma\le q_\sigma\le |Y^\sigma|`$. We will construct a cut $`Z`$ satisfying $`|Z^\sigma\cap L_\sigma|=q_\sigma`$ and use $`p`$ equitable parts of each quota, with $`p\ge1`$.

### A sweep with two lists

Select the highest $`m_-+q_+-q_-`$ entries of the combined projection order of $`L_+,L_-`$. A vertex of $`U`$ appears twice. If it straddles the boundary, count it as half selected in each list. Let $`a_+`$ count selected entries of $`L_+`$ and $`a_-`$ unselected entries of $`L_-`$. Since $`a_++m_--a_-=m_-+q_+-q_-`$, we have a common residual

```math
 a_+-q_+=a_--q_- .
```

Choose generic nonparallel normals giving the strict signs of $`X,Y`$, and choose the turning sense so that $`X,Y,-X`$ occur in this order in a half-turn. At the threshold for $`Y`$, before adjustment to the required number of entries, the two counts are $`|Y^+|,|Y^-|`$. At the threshold for $`-X`$ they are $`v_+,v_-`$. Moving the threshold to equalize the residuals changes them in opposite weak directions. Thus the common residual starts nonnegative at $`Y`$ and ends nonpositive at $`-X`$.

During this turn an exchange of singles changes the common value by at most one between integers. An exchange of a double with a single changes it by at most a half, whether one or two of the three slots are selected. Exchanging two doubles leaves it unchanged. Simultaneous ties at other heights do not matter. Consequently a generic order attains zero. A split double has half-integral residual, so the desired threshold is strict.

Write

```math
 H_6=Y\triangle Z,\quad W=X\triangle Z,\quad
 O=U\cap H_6,\quad h=|O|,\quad D_\sigma=m_{-\sigma}-q_{-\sigma}.
```

A vertex of $`O`$ returns to its initial sign. All returns have the same initial sign, since opposite ones would reverse projection order twice in the half-turn. The quota sets $`Z^\sigma\cap L_\sigma`$ are the $`Y,Z`$ agreements with the returns added on their final side. They are separated by $`Z`$. Peel them into $`p`$ equitable parts per sign and call the indices columns.

### Counting incidences

Add the first estimate of (3) on $`Y,Z`$ and the second on $`X,Z`$. The degree term is $`d(U)/2-d(O)`$ since $`W=U\triangle H_6`$. First suppose returns are negative. The following list gives all possible words and how an edge from a negative return can contribute an extra unit towards $`d(O)`$. An allowance means we leave that incidence in the deduction, even if the pair is missing. In this list the sixth cut pair is $`Y,Z`$ and the terminal pair is $`X,Z`$.

| Signs on $`X,Y,Z`$ | Class | Unit or allowance |
|---|---|---|
| $`+++`$ | constant positive | opposite terminal agreements |
| $`---`$ | constant negative | sixth peel across columns, allowance within |
| $`-++`$ | surviving gain | allowance |
| $`+--`$ | loss | sixth peel across columns, allowance within |
| $`++-`$ | negative sixth changer outside $`O`$ | allowance |
| $`--+`$ | positive sixth changer | opposite sixth changers |
| $`-+-`$ | return | allowance at each end |

For clarity, $`m_{-\sigma}=|Y^{-\sigma}|+v_\sigma`$. The sixth change has $`D_--v_-`$ negative and $`D_+-v_++h`$ positive final signs by the two quotas. The terminal change has $`D_--h`$ negative and $`D_+`$ positive signs, since the returns cancel. For a return in column $`i`$ with negative quota $`q_i`$ and $`c_i`$ returns, the possible unpaid incidences number

```math
 (v_+-h)+(D_--v_--1)+(q_i-c_i)
   =D_--h-1+\delta+q_i-c_i .
```

These are the surviving gains, the other negative sixth changers, and negative sixth agreements in the same column. The edges used to cover the remaining incidences each have just one returning end.

Define the nominal deduction

```math
 A=\sum_{\sigma=\pm}\bigl(S(q_\sigma,p)+B_2(m_\sigma-q_\sigma)\bigr).
```

The difference between the deduction so far and $`A`$ is

```math
 \begin{aligned}
 &B_2(D_--h)-B_2(D_-)
 \\ &\quad+\sum_i\left[B_2(q_i-c_i)-B_2(q_i)
          +c_i(D_--h-1+\delta+q_i-c_i)\right]
 \\ &=h\delta-(h^2+\sum_i c_i^2)/2 .
 \end{aligned}
```

Here $`B_2(a-b)-B_2(a)=-ab+B_2(b+1)`$. A pair of returns in different columns saves one more unit. If present it earns a sixth peel crossing between two changers, unused in the table. If absent it saves two allowed incidences and we use only one. There are $`B_2(h)-\sum_i B_2(c_i)`$ such pairs. We have proved

```math
 (p+1)C\ge e+d(U)/2-A-\mathcal L,\qquad
 \mathcal L=
 \begin{cases}
 h\delta-h^2&\text{negative returns},
 \\ -h\delta-h^2&\text{positive returns}.
 \end{cases} \tag{9}
```

The second case follows by interchanging the signs in the count. Either choice works when $`h=0`$. Always $`\mathcal L\le\delta^2/4`$. If the smooth difference of the two ranks is $`2cL`$ vertices and both ranks are rounded by Section 4, then

```math
 \mathbb E\mathcal L\le c^2L^2+1/4 . \tag{10}
```

Indeed each rank has standard deviation at most $`1/2`$, so their difference has standard deviation at most one. This uses no independence. In Section 9 we reduce the loss in (9) by counting more pairs.

## 7. Six cuts with prescribed changes

Use units of $`L`$ vertices, so the total smooth mass is $`N=n/L`$. Prescribe the five successive change masses $`(s_1,\ldots,s_5)=(a,b_0,b,b_0,a)`$ and write $`T=\sum_i s_i`$. The six cuts will be $`X_0,\ldots,X_5`$ with endpoint cuts $`X=X_0,Y=X_5`$. Let their rank deviations from $`N/2`$ be $`r_i`$, with

```math
 r_0=B-c,\quad r_5=B+c,\qquad
 d_i=r_i-r_{i-1},\quad P=(d_1+d_5)/2,\quad Q=(d_1-d_5)/2,\quad D=d_3.
```

Each $`d_i`$ is the gain mass minus the loss mass at step $`i`$, so $`|d_i|\le s_i`$. In particular $`|P|+|Q|=\max(|d_1|,|d_5|)\le a`$ and $`|D|\le b`$. With a prescribed initial angle we can choose the final cut at distance $`T`$ whenever

```math
 2|c|\lt T\lt N-2|B| . \tag{11}
```

Interpolate the four remaining cuts by rotating through the intersection of the two endpoint lines as in Section 4. All the parameters below satisfy (11), and both sides of the initial cut have mass greater than $`T`$ throughout the parameter ranges used. Thus all the intermediate ranks stay strictly inside $`(0,N)`$, uniformly in the smoothing width. After imposing the conditions on the ranks specified below, pass to the limit and use the common-shift rounding of Section 4. We retain the symbols for the limiting smooth parameters. All subsequent counts of actual vertices are in vertex units.

The changes $`H_i=X_{i-1}\triangle X_i`$ for $`1\le i\le5`$ are disjoint with union $`U`$. Apply the first estimate of (3) to each adjacent pair, with $`p`$ equitable rows on each agreement sign. Use (9) for the endpoints, with quotas such that $`A=\sum_\sigma S(m_\sigma,p+1)`$. The degree terms cancel before taking expectations. The total weight of cuts is $`6p+1`$, and we deduct the costs of $`12p+2`$ parts of total size $`6n`$, plus the return loss. The nominal counts of the agreement classes of step $`i`$ and of the like-sign unions at the endpoints are respectively

```math
 \frac L2\bigl(N-s_i\pm(r_{i-1}+r_i)\bigr),\qquad
 L\left(\frac{N+T}{2}\pm B\right).
```

Indeed the two agreement counts sum to the total minus the change and their difference is the sum of the rank deviations. The endpoint unions are complements of the opposite agreements. Each count is an interval mass for (2). Only finitely many rounded word lists occur, so we can fix one realization and one choice of auxiliary cuts for each before averaging. Let $`\mathcal L'`$ denote the loss in (9) after any further savings we prove, taking $`\mathcal L'=\mathcal L`$ if none are used. Put

```math
 R_0=\sum_{i=1}^5(r_{i-1}+r_i)^2+\frac p{p+1}(r_0+r_5)^2 .
```

If we have a bound

```math
 R_0+\frac{4p}{L^2}(\mathbb E\mathcal L'-1/4)\le R, \tag{12}
```

then summing (2) gives

```math
 \begin{aligned}
 (6p+1)C&\ge6e+3n-L^2\left[
 \frac{\sum_i(N-s_i)^2+R}{4p}+\frac{(N+T)^2}{4(p+1)}\right]
 -\frac{3p+1}{2}.
 \end{aligned} \tag{13}
```

The final constant is $`(12p+2)/8+1/4`$. The term in $`r_0+r_5`$ accounts for the two different union sizes. Without further savings (10) permits $`R=R_0+4pc^2`$.

## 8. Two bounds with symmetric endpoint ranks

Take $`B=0`$ and impose

```math
 c=\frac{3P-D/2}{2p+5},\qquad r_2=-D/2-Q/3. \tag{14}
```

Use the following parameters. The last column is the upper limit for the varying parameter $`c`$.

```math
\begin{array}{c|c|c|c|c|c|c}
 p&N&a&b_0&b&T&c_0\\ \hline
 2&116&5&12&6&40&3
 \\ 3&55&3/2&4&2&13&1
\end{array}
```

At $`c=0`$ the two discrepancies in (14) negate for opposite initial angles, since complementing all cuts preserves distances and reverses rank deviations. At $`c=c_0`$ the first discrepancy, left minus right, is positive, since the right side has absolute value at most 2 or $`1/2`$ respectively. The winding argument of Section 4 imposes (14) in each case. The deviations are now

```math
 (-c,\ P+Q-c,\ -D/2-Q/3,\ D/2-Q/3,\ c-P+Q,\ c).
```

For both unions let $`M=L(N+T)/2`$ be the smooth count in vertices. Write $`\lfloor M\rfloor=(p+1)j+r`$, $`0\le r\le p`$, and use the common quota $`q=pj+r`$. Its $`p`$ equitable parts of sizes $`j,j+1`$, together with the remaining part $`m_\sigma-q\in\{j,j+1\}`$, are equitable. Moreover $`|q-pM/(p+1)|\le p/(p+1)`$. In units of $`L`$, the target $`pM/((p+1)L)`$, the least possible terminal side and the largest possible change sign are bounded as follows.

```math
 \begin{array}{c|c|c|c|c}
 p&\text{target}&\text{side at least}&\text{change at most}&\text{size used}\\ \hline
 2&52&56&22&n\ge40
 \\ 3&25.5&27&7&n\ge28
 \end{array}
```

Indeed the last two mass bounds follow from $`N/2-c`$ and $`T/2+c`$. The margins times $`L=n/N`$ cover the quota error at the stated sizes. An integer between the smooth counts still lies between their adjacent-integer roundings, proving feasibility in (9).

By (10) we may take

```math
 \begin{aligned}
 R&=2(P-2c)^2+2(P-D/2-c)^2+10Q^2/3+4pc^2
  \\ &=2\left[P^2+(P-D/2)^2-\frac{(3P-D/2)^2}{2p+5}+5Q^2/3\right].
 \end{aligned}
```

This is convex in $`P,Q,D`$ by the first expression and (14). Enlarging the parameter set by ignoring $`c\ge0`$, it suffices to check the vertices of $`|P|+|Q|\le a`$ times $`|D|\le b`$.

For $`p=2`$ this is $`2P^2-4PD/3+4D^2/9+10Q^2/3`$. At the $`P`$ vertices the larger value is $`106`$, at the $`Q`$ vertices it is $`250/3+16`$. Thus $`\sum_i s_i^2+R\le374+106=480`$. Substituting into (13) gives

```math
 13C\ge6e+3n-\frac{161}{232}n^2-\frac72\qquad(n\ge40). \tag{15}
```

For $`p=3`$ the expression for $`R/2`$ is $`2P^2-PD+D^2/4-(3P-D/2)^2/11+5Q^2/3`$. At $`|P|=3/2`$ the larger value is $`23/4`$ with $`P,D`$ of opposite signs. At $`|Q|=3/2`$ it is $`1-1/11+15/4`$. Thus the bracket in (13) is at most $`13747/12+68^2/16=17215/12`$, proving

```math
 19C\ge6e+3n-\frac{313}{660}n^2-5\qquad(n\ge28). \tag{16}
```

## 9. Matching gains to losses at two steps

For the rest of the proof $`p=2`$. Suppose the returns in (9) are negative. A gain changes from minus to plus in the first five steps, and a loss from plus to minus. Each such vertex changes exactly once there. For $`i=2,4`$ let $`J_i`$ be the gains at step $`i`$ outside $`O`$, and $`K_i`$ the losses at that step. In the notation of Section 6 they have words $`-++`$ and $`+--`$, respectively. Write

```math
 \begin{gathered}
 F_-=(Y^+\cap Z^-)\setminus O,\qquad f=|F_-|=|Y^+|-q_+-h,
 \\ m_i=\min(|J_i|,|K_i|),\qquad m=m_2+m_4,
 \\ \Delta_2=\left\lfloor |X_1^+\cap X_2^+|/2\right\rfloor-\lceil q_+/2\rceil,\qquad
 \Delta_4=\left\lfloor |X_3^-\cap X_4^-|/2\right\rfloor-\lceil q_-/2\rceil .
 \end{gathered}
```

Every member of $`F_-`$ is positive throughout the six cuts and changes to negative at $`Z`$. Rows are specific to each step. Columns, from the sixth pair $`Y,Z`$, are common to both.

**Matching lemma.** For an integer $`g\ge1`$ with $`g\le\min(\Delta_2,\Delta_4,f)`$ and $`f\gt2g-2`$, the sum of the five adjacent estimates and (9) permits a reduction of the loss by at least

```math
 \min\{m\min(h,g),\,hf\}. \tag{17}
```

Using only step 2, without any condition on $`\Delta_4`$ or $`f\gt2g-2`$, a permissible reduction is

```math
 \min(m_2,f)\min(h,f,\max(0,\Delta_2)). \tag{18}
```

**Proof.** Match $`m_i`$ different gains $`j\in J_i`$ to as many different losses $`l\in K_i`$ at each of the two steps. The four sets of partners are disjoint. We exhibit additional units from (3) or from unused allowances in Section 6.

### Partners in one row

For such a match at step 2 take positive agreements of that step outside the partners' row. At step 4 take negative agreements of that step outside their row. At step 2 discard the vertices positive on all seven cuts that are outside the column of $`j`$. At step 4 discard the vertices negative on all seven cuts that are outside the column of $`l`$. At most $`\lceil q_+/2\rceil`$ or $`\lceil q_-/2\rceil`$ vertices are discarded, respectively, since these constants belong to the indicated sixth quota class in the other column. Equitability of the step rows leaves at least $`\Delta_i`$ choices. Choose $`g`$ distinct vertices for each match. For each one form a pair as follows.

* For a vertex of $`W=X\triangle Z`$ take the partner with its $`Z`$ sign. Both partners are in $`W`$. A missing pair saves one of the terminal same-sign deductions.
* For a vertex constant on all seven cuts take the partner with its sign. Both are sixth agreements of that sign in one column. A missing pair saves a sixth agreement deduction.
* Otherwise the vertex lies in $`O`$. Indeed $`X=Z`$ at that vertex, so it either remained constant or returned. The return was a step-1 gain in the step-2 choice, or will be a step-5 gain in the step-4 choice. Use $`j`$. A missing pair saves one allowed incidence at the return for a surviving gain.

Every present pair here earns the peel of the step, as it joins a changer to an agreement in different rows.

No pair repeats within a step, since its unique step changer determines the match. A repetition across the steps requires two matched partners, one from each step. A step-4 gain is negative at step 2, and a step-2 gain is positive at step 4. Neither can be the other step's choice. Thus only two losses can be repeated. A present edge then earns the two distinct step peels. If missing, the terminal pair saves one unit and, when the columns coincide, a sixth agreement pair saves a second.

For a repeated missing pair in **different** columns choose a fresh $`v\in F_-`$ at both losses. Use the pair of $`v`$ with a loss in a different column from $`v`$. If missing this is a negative pair in $`W`$. If present it earns a sixth peel between a changer and an agreement, neither a return. To justify freshness, process these repetitions in any order and reserve the chosen $`v`$ at both ends. At either loss each earlier reservation used a distinct one of the $`g`$ choices for that match, namely the other loss of the earlier repetition. Direct uses of $`F_-`$ also occupy distinct choices there. The current repetition occupies one more. Thus at most $`g-1`$ vertices are excluded at either end and $`2g-2\lt f`$ suffices. No other match can directly pair this loss with a vertex of $`F_-`$, which is never a partner. This accounts for all $`g`$ units per one-row match.

### Partners in different rows

Let there be $`b'`$ such matches. Put $`s'=\min(h,g)`$. Select $`\min(b's',hf)`$ distinct match-return pairs, with at most $`s'`$ per match and at most $`f`$ per return. If the total is positive, give each match in turn up to $`s'`$ consecutive entries of a cyclic list of the $`h`$ returns, continuing from the preceding position and stopping at the desired total. No match repeats a return and the return degrees differ by at most one.

Assign to each selected pair a vertex $`v\in F_-`$ without repetition at either index. Indeed the bipartite graph of selections has maximum degree at most $`f`$. Equalize its part sizes by isolated vertices, then join vertices of positive degree deficit on opposite sides until it is $`f`$-regular, allowing parallel edges. The total deficits were equal. A positive regular bipartite multigraph has a perfect matching by Hall's condition, by counting edges out of each subset. Repeated removal gives $`f`$ matchings, indexed by $`F_-`$. Restrict to the original edges. The zero-total case needs no assignment.

For each selection of match $`j,l`$, return $`o`$ and assigned $`v`$ use the following rule.

1. If $`o,j`$ are in different rows, use $`oj`$. Otherwise $`o,l`$ are in different rows, and if they share a column use $`ol`$. A missing pair in either case saves an allowed incidence at $`o`$, for a surviving gain or a same-column negative sixth agreement. A present edge earns the step peel. Even if $`o`$ itself changes at this step, the peel is extra since two changers have zero weight in $`e-d(H_i)/2`$.
2. In the remaining case $`o,l`$ have different columns. Use $`ov`$ if $`o`$ and $`v`$ have different columns. Otherwise use $`lv`$, since $`l`$ and $`v`$ then have different columns. Missing $`ov`$ saves an allowed incidence to a negative sixth changer. Missing $`lv`$ saves a negative pair in $`W`$. A present pair earns a sixth peel, either between two negative sixth changers with just one return or between a negative sixth agreement and a changer with no return. Neither peel was used in Section 6.

The selections do not repeat $`oj`$ or $`ol`$, and the assignment prevents repeating $`ov`$ or $`lv`$. Pairs involving a partner here cannot coincide with the earlier one-row choices. In those choices the other end was paired with a one-row partner, whereas here the nonpartner end lies in $`O`$ or $`F_-`$. A pair $`ov`$ has no partner at all. The same distinctions exclude conflicts with the extra reservations. Thus the total saving is at least

```math
 (m-b')g+\min(b's',hf)\ \ge\ \min(ms',hf),
```

which proves (17). For (18) take only $`\min(m_2,f)`$ matches of step 2, and set $`g=\min(h,f,\max(0,\Delta_2))`$. If $`g=0`$ there is nothing to prove. Otherwise no repetition across steps is possible and $`b'g\le hf`$, proving (18).

## 10. Varying both endpoint ranks

Use the following two parameter choices in Section 7, with $`b_0=1`$, $`b=1/2`$. Decimals in this paper denote exact rationals.

```math
 \begin{array}{c|c|c|c|c|c|c}
 \text{Section}&a&T&N&\lambda&u&\text{size condition}\\ \hline
 11&2/5&33/10&207/22&3/58&1/5& n\ge1412
 \\ 12&1/2&7/2&137/14&1/14&3/10& L\ge156
 \end{array}
```

In the first row $`L=22n/207\ge150`$. In both rows arrange

```math
 B=-4Q/9,\qquad c=\lambda(6P-D),\qquad r_2=-D/2-5Q/27 . \tag{19}
```

Here allowing $`B`$ to vary reduces the coefficient of $`Q^2`$ in the rank cost.

### Existence of the six cuts

For each positive smoothing width, use an initial angle $`\theta\in[0,\pi]`$ and $`(B,c)\in[-u,u]^2`$. Condition (11) holds throughout, and $`N/2-2u\gt T`$. The construction in Section 7 gives a continuous vector $`G`$ of the three discrepancies in (19), left minus right. On the two angle faces $`G(\pi,-B,-c)=-G(0,B,c)`$, by reversing all signs. The first two components have the signs of their respective variables on the corresponding extreme faces, since $`4a/9\lt u`$ and $`\lambda(6a+b)\lt u`$.

For completeness, suppose $`G`$ has no zero and write $`w=(B,c)`$, $`\rho=\max(|B|,|c|)/u`$. On $`\rho\le1/2`$ use $`G(\theta,2w)`$. On $`1/2\le\rho\le1`$ interpolate linearly from $`G(\theta,w/\rho)`$ to $`(B,c,0)/\rho`$ with parameter $`2\rho-1`$. At least one extreme coordinate keeps its strict sign throughout that interpolation. The resulting nonzero map on the box is odd on its boundary under central reflection. Identify the box radially from its center with a closed three-ball. On the upper hemisphere of $`S^3`$ use this map in ball coordinates, and on the lower use its negative at the reflected ball point. The maps agree on the equator. This gives a continuous odd map $`S^3\to\mathbb R^3`$ with no zero, contrary to the Borsuk–Ulam theorem. See K. Borsuk, *Drei Sätze über die n-dimensionale euklidische Sphäre*, Fundamenta Mathematicae 20 (1933), 177–190, <https://doi.org/10.4064/fm-20-1-177-190>.

Reverse all cuts if needed to have $`c\ge0`$. After passing to the limit the deviations are

```math
 (B-c,\ B-c+P+Q,\ -D/2-5Q/27,\ D/2-5Q/27,\ B+c-P+Q,\ B+c).
```

### Quotas and common estimates

In each rounding use $`q_\sigma=\lfloor2m_\sigma/3\rfloor`$. Two equitable parts of this quota together with $`m_\sigma-q_\sigma`$ form three equitable parts. The smooth two-thirds targets, in units of $`L`$, are $`(N+T)/3\pm2B/3`$. For the first row $`|B|\le8/45`$, $`c\le3/20`$. Each terminal side exceeds $`4.376`$, both targets are between $`4.11`$ and $`4.356`$, and each change sign is at most $`1.8`$. For the second row $`|B|\le2/9`$, $`c\le1/4`$. Compare each target to its **own** terminal side. The margins are at least

```math
 (N-2T)/6-1/4-2/27\gt0.14.
```

Both targets exceed 4 and each change sign is at most 2. In vertices the quota can exceed its smooth target by at most $`2/3`$ or fall below it by at most $`4/3`$ by rounding and flooring. The margins times $`L`$ suffice, since an integral quota on the correct side of a smooth count stays on that side after interval rounding.

Substitution in Section 7 gives

```math
 R_0=2(P-2c)^2+2(P-D/2-c)^2+\frac{26}{27}Q^2 . \tag{20}
```

Indeed the coefficients of $`Q`$ in the five adjacent rank sums are $`1/9,10/27,-10/27,10/27,1/9`$. The other terms in those sums are antisymmetric in reverse order. For the endpoint sum include $`(2/3)(8/9)^2`$ in the squared coefficient.

We record the rounding bounds for use with negative returns. Write $`x=h/L`$. In every rounding

```math
 \begin{aligned}
 |\delta/L-2c|&\le2/L,
 \\ f/L&\ge(N-2T)/6+c+B/3-x-5/(3L),
 \\ \Delta_2/L&\ge(N-2T-3)/12+(r_1+r_2)/4-B/3-5/(3L),
 \\ \Delta_4/L&\ge(N-2T-3)/12-(r_3+r_4)/4+B/3-5/(3L).
 \end{aligned} \tag{21}
```

The first two follow from the rank and quota errors and $`f=|Y^+|-q_+-h`$. For the gaps, half the rounded agreement count rounded down loses less than one vertex from the smooth half. For $`m=3j,3j+1,3j+2`$ the values of $`\lceil\lfloor2m/3\rfloor/2\rceil`$ are $`j,j,j+1`$. This exceeds one third of the smooth union by at most $`2/3`$ including its rounding. Combining these with the nominal counts of Section 7 proves (21).

Finally, if the chosen bound $`R`$ in (12) satisfies

```math
 N=2T+3\left(\sum_i s_i^2+R\right)/T ,
```

expanding the bracket in (13) for $`p=2`$ gives $`(17N^2-NT)/24`$. We use this identity for both rows.

## 11. The first variable-rank bound

Take the first row of Section 10. We prove (12) with $`R=0.52`$. Put

```math
 s=0.4-P,\qquad t=0.5+D,\qquad w=s+t,\qquad
 c=0.15-(18s+3t)/58 .
```

We have $`s,t\ge0`$, $`t\le1`$, $`|Q|\le s`$ and $`s\le0.49`$ by $`c\ge0`$. By (20),

```math
 R_0\le F(s,t)=
 2(0.1-22s/58+6t/58)^2+2(0.5-40s/58-26t/58)^2+26s^2/27 .
```

On the rectangle $`[0,0.49]\times[0,1]`$ cut by $`w\ge0.22`$, the convex quadratic $`F+8c^2`$ is below $`0.52`$. Direct substitution at the vertices gives the following strict upper bounds in order.

```math
\begin{array}{c|ccccc}
 (s,t)&(0.22,0)&(0.49,0)&(0.49,1)&(0,1)&(0,0.22)\\\hline
 F+8c^2\ \text{below}&0.35&0.31&0.43&0.17&0.51
\end{array}
```

Thus (10) suffices there. On the remaining triangle $`w\le0.22`$, convexity gives $`F\le0.52-0.75w`$. The value at the origin is $`0.52`$ and the other two values are below $`0.291`$ and $`0.353`$ respectively. It is enough to leave at most $`0.09375wL^2`$ of the loss in each rounding.

By (21) and $`L\ge150`$,

```math
 0\lt\delta/L\le E=0.314-0.103w .
```

In particular $`2c\ge0.30-36(0.22)/58\gt2/L`$. We need consider only negative returns with $`0\lt x=h/L\lt E`$. The loss before (18) is at most $`x(E-x)L^2`$. Substitution in (19) gives

```math
 \begin{aligned}
 d_2&=40s/58-32t/58-20Q/27,
 \\ (r_1+r_2)/4-B/3&=1/8-10s/58-6.5t/58+13Q/54 .
 \end{aligned}
```

Consequently

```math
 \begin{aligned}
 |J_2|/L&\ge0.493-0.28w-x,& |K_2|/L&\ge0.493-0.716w,
 \\ f/L&\ge0.604-0.46w-x,& \Delta_2/L&\ge d=0.096-0.414w .
 \end{aligned} \tag{22}
```

For the first line use $`(1\pm d_2)/2`$ for the step-2 gain and loss masses with error at most $`1/L`$, deleting at most $`h`$ gains. For the second use (21). In the bound for $`f/L`$ the constant is at least $`(N-2T)/6+0.15-5/450\gt0.607`$, and $`18/58+4/27\lt0.46`$. For the gap it is at least $`(N-2T-3)/12+1/8-5/450\gt0.097`$, and $`10/58+13/54\lt0.414`$. These yield (22) since $`|Q|\le s`$.

Throughout the triangle $`d\ge0.00492`$. The lower bound on $`f/L`$ exceeds both $`d`$ and the lower bound on $`|J_2|/L`$. If $`x\lt d`$, all three match bounds are at least $`E-x`$, and (18) covers the full loss. Otherwise its saving divided by $`L^2`$ is at least

```math
 d\min(0.493-0.28w-x,\ 0.493-0.716w).
```

Subtract each alternative from $`x(E-x)`$ and complete the square in $`x`$. It suffices that both expressions below are nonnegative.

```math
 \begin{aligned}
 A_1(w)&=(0.493-0.28w)d+0.09375w-(E+d)^2/4,
 \\ A_2(w)&=(0.493-0.716w)d+0.09375w-E^2/4 .
 \end{aligned}
```

The quadratic coefficients are $`0.28\cdot0.414-0.517^2/4`$ and $`0.716\cdot0.414-0.103^2/4`$, both positive. At $`w=0.22`$ we have $`d=0.00492`$, $`E=0.29134`$. Substitution gives $`A'_1\lt-0.009`$, $`A'_2\lt-0.033`$ there and

```math
 \begin{aligned}
 A_1(0.22)&=0.4314\cdot0.00492+0.020625-0.29626^2/4\gt0.0008,
 \\ A_2(0.22)&=0.33548\cdot0.00492+0.020625-0.29134^2/4\gt0.0010 .
 \end{aligned}
```

Thus the minima occur at that right endpoint and (12) follows. Since $`\sum_i s_i^2+0.52=3.09`$ and $`N=2T+3(3.09)/T`$, (13) becomes

```math
 13C\ge6e+3n-\frac{718}{1035}n^2-\frac72\qquad(n\ge1412). \tag{23}
```

## 12. The bound using both long changes

Use the second row of Section 10, so $`L=14n/137\ge156`$. We prove (12) with $`R=1/2`$. Now let

```math
 s=1/2-P,\qquad t=1/2+D,\qquad c=1/4-(6s+t)/14.
```

Then $`s,t\ge0`$, $`t\le1`$, $`6s+t\le7/2`$, $`|Q|\le s`$, and (20) gives

```math
 R_0\le F(s,t)=2((t-s)/7)^2+2(1/2-(4s+3t)/7)^2+26s^2/27.
```

In the part with $`s/0.24+t/0.57\ge1`$, use (10). Indeed $`F+8c^2`$ is convex and has the following strict upper bounds by substitution at the five vertices.

```math
 \begin{array}{c|ccccc}
 (s,t)&(0.24,0)&(7/12,0)&(5/12,1)&(0,1)&(0,0.57)\\\hline
 F+8c^2\ \text{below}&0.495&0.398&0.238&0.307&0.495
 \end{array}
```

On the remaining triangle $`F\le1/2`$ by convexity, with equality at the origin and strict inequality at the two other vertices. Here $`2c\ge1/2-6(0.24)/7\gt2/L`$ so the actual difference $`\delta`$ is positive. It suffices in each rounding to leave at most $`(1/2-F)L^2/8`$ of the loss. Only negative returns need consideration.

Define

```math
 \begin{aligned}
 E&=0.513-0.857s-0.142t,
 \\ B_*&=0.987-0.741s-0.572t,
 \\ d&=0.095-0.384s-0.108t.
 \end{aligned}
```

We claim

```math
 \begin{aligned}
 \delta/L&\le E,& m/L&\ge B_*-x,
 \\ f/L&\ge0.703-0.577s-0.072t-x,&
 \min(\Delta_2,\Delta_4)/L&\ge d\gt0 .
 \end{aligned} \tag{24}
```

For the first bound use $`2c+2/L`$. For the second, (19) gives

```math
 d_2=4(s-t)/7-20Q/27,\qquad d_4=4(s-t)/7+20Q/27 .
```

Each step has nominal gain and loss masses $`(1\pm d_i)/2`$. The sum of their two minima is $`1-\max(4|s-t|/7,20|Q|/27)`$, by $`(|a+b|+|a-b|)/2=\max(|a|,|b|)`$. Each minimum loses at most one vertex in rounding and the surviving gains lose at most $`h`$ in total. Thus

```math
 m/L\ge1-\max(4|s-t|/7,20|Q|/27)-x-2/L\ge B_*-x.
```

For the remaining bounds, (21) gives

```math
 \begin{aligned}
 f/L&\ge5/7-(3/7+4/27)s-t/14-x-5/(3L),
 \\ \min(\Delta_2,\Delta_4)/L
 &\ge3/28-(1/7+13/54)s-3t/28-5/(3L).
 \end{aligned}
```

In fact the two nominal gap expressions before the error are $`(N-2T-3)/12+1/8-(4s+3t)/28\pm13Q/54`$. Use $`|Q|\le s`$ and $`L\ge156`$. This proves (24), with $`d\ge0.00284`$ on this triangle.

Suppose $`0\lt x\lt E`$, since otherwise (9) already leaves no positive loss. Now

```math
 f/L\ge E-x+0.190\ge E-x+2d,\qquad B_*\gt E.
```

Hence $`g=\lceil dL\rceil`$ satisfies (17). In particular $`2g-2\lt2dL\le f`$, and the integral gaps are at least $`g`$. The alternative $`hf`$ pays the full $`x(E-x)L^2`$. If $`x\lt d`$, the alternative $`m\min(h,g)`$ also pays it. If $`x\ge d`$, this last alternative pays at least $`(B_*-x)dL^2`$. Completing the square in $`x`$ reduces the required inequality to

```math
 A(s,t)=B_*d+(1/2-F)/8-(E+d)^2/4\ge0 . \tag{25}
```

This quadratic is concave separately in $`s`$ and $`t`$. Its pure quadratic coefficients are

```math
 \begin{aligned}
 &0.741\cdot0.384-(34/49+26/27)/8-1.241^2/4\lt0,
 \\ &0.572\cdot0.108-20/392-0.250^2/4\lt0 .
 \end{aligned}
```

For an explicit corner check use $`E+d=0.608-1.241s-0.250t`$. Substitution gives

```math
 \begin{array}{c|cccc}
 (s,t)&(0,0)&(0.24,0)&(0,0.57)&(0.24,0.57)\\\hline
 A\ \text{above}&0.0013&0.0005&0.012&0.015
 \end{array}
```

Interpolating first along one coordinate and then the other proves (25) on the rectangle. Only the polynomial is used on the full rectangle. Positivity of $`d`$ was required in the triangle alone. This proves (12) with $`R=1/2`$. Now $`\sum_i s_i^2+1/2=13/4`$ and $`N=2T+3(13/4)/T`$. By (13) we obtain

```math
 \boxed{13C\ge6e+3n-\frac{95}{137}n^2-\frac72}
 \qquad(14n/137\ge156). \tag{26}
```

## 13. The integer thresholds

Put $`e=nk+1`$, $`X=k+1/2`$, $`r=n/X`$ and $`K=k(k+1)`$. Here $`X`$ is a number. Since $`X^2=K+1/4`$, (4) becomes

```math
 C\ge K+2/M-X^2(r/M-1)^2. \tag{27}
```

At $`11/2`$ we must subtract a further $`9/2`$. For any of (15), (23), (26), write $`b`$ for the coefficient of $`n^2`$ in the deduction. These inequalities give

```math
 C\ge K+\frac14+\frac{6-7/2}{13}-X^2\ell_b(r),
 \qquad \ell_b(r)=1-6r/13+br^2/13 . \tag{28}
```

For (16) the corresponding constant above $`K`$ is $`1/4+(6-5)/19`$ and the loss function is $`1-6r/19+313r^2/12540`$. Since $`C`$ is integral it is enough that the deduction from $`K`$, including any extra cost at $`11/2`$, be less than $`k+1`$. We use

```math
 \frac{X^2}{k+1}=k+\frac1{4k+4}. \tag{29}
```

The dense argument handles $`n\le4k`$. At $`n=4k+d`$ order 4 gives

```math
 C\ge K+\tfrac12-(d-2)^2/16 , \tag{30}
```

so $`d=1`$ is covered. Now $`r\ge4`$. Between consecutive orders $`a,b`$ the smaller absolute error $`|r/M-1|`$ is at most $`(b-a)/(a+b)`$, by equating the two errors at $`r=2ab/(a+b)`$. For $`n\lt40`$ still to consider, $`k\le9`$, and the even orders starting at 4 have error at most $`1/5`$. This suffices by (29).

### From 14/3 onwards

Use the orders

```math
 14/3,\ 5,\ 16/3,\ 6,\ 20/3,\ 22/3,\ 8,\ \ldots
```

continuing with spacing $`2/3`$. Their worst absolute error is $`1/17`$ between $`16/3`$ and 6, enough through $`k=288`$ by (29). For $`289\le k\le404`$ we treat two gaps separately.

* Between $`16/3`$ and 6 insert $`11/2`$ from Section 5. Here $`n\ge(16/3)X\gt100`$. The largest error is $`1/23`$, and $`X^2/529+9/2\lt k+1`$. For the last inequality $`(k+1-9/2)529-(k+1/2)^2`$ is concave and positive at 289 and 404.
* Between 6 and $`20/3`$ use order 6 through $`25/4`$ with error at most $`1/24`$, and $`20/3`$ from $`32/5`$ with error at most $`1/25`$. In between, (16) is applicable. Its convex loss function has values $`265/200640`$ and $`412/313500`$ at $`25/4`$ and $`32/5`$, both below $`1/441`$.

All other gaps here have absolute error at most $`1/21`$. We have $`X^2/441\lt k+1`$ throughout the range.

### Between 4 and 14/3

Take $`n\ge40`$. Use (15) for $`k\le336`$, (23) for $`337\le k\le366`$, and (26) for $`367\le k\le404`$. Their size conditions cause no gap. For $`k\ge337`$ equation (30) covers $`1\le d\le75`$, and $`4\cdot337+76=1424\ge1412`$. For $`k\ge367`$ it covers $`1\le d\le78`$, and $`4\cdot367+79=1547\gt156\cdot137/14`$.

Let $`r_L,r_R`$ denote the positive intersections of $`\ell_b`$ with the squared errors of orders 4 and $`14/3`$, respectively. Cancelling the common constant and dividing by $`r`$ gives $`r_L=8/(13-16b)`$, $`r_R=84/(196b-117)`$. Put $`a_L=r_L/4-1`$, $`a_R=1-3r_R/14`$. Directly,

```math
 \begin{array}{c|cc|cc|c}
 b&r_L&a_L&r_R&a_R&\text{range from }a_L\\\hline
 161/232&232/55&3/55&4872/1103&59/1103&1\text{ to }336
 \\ 718/1035&8280/1967&103/1967&86940/19633&1003/19633&337\text{ to }364
 \\ 95/137&1096/261&13/261&11508/2591&125/2591&367\text{ to }403
 \end{array}
```

Use the left order up to $`r_L`$, the middle bound to $`r_R`$, and the right order thereafter. The two outside errors are monotone on their respective intervals. The middle loss is convex, so its maximum there is at an endpoint. In each row $`0\lt a_R\lt a_L`$. For $`a_L=u/v`$ and $`k_0`$ the last integer in the indicated range, the three margins $`v^2-u^2k_0`$ are $`1,7413,14`$ respectively, each larger than $`u^2/(4k_0+4)`$. By (29) this proves $`X^2a_L^2\lt k+1`$ on the stated ranges.

### The exceptional integers

For $`k=365,366`$ use (30) through $`d=78`$, since $`76^2/16=361`$. For $`k=404`$ use it through $`d=82`$, since $`80^2/16=400`$. For the next integer first compare the actual middle estimate with $`k^2-1`$. Its margin before division by 13 is

```math
 \begin{aligned}
 M_b(k,d)
 &=6(nk+1)+3n-bn^2-7/2-13(k^2-1)
 \\ &=(11-16b)k^2+((6-8b)d+12)k+3d+31/2-bd^2.
 \end{aligned}
```

At $`d=79`$ and $`b=718/1035`$ we get

```math
 2070M_b(k,79)=-206k^2+98468k-8439401
 =\begin{cases}
 57069& k=365,
 \\ 4951& k=366 .
 \end{cases}
```

At $`k=404`$ the next integer is $`n=1699`$, so $`d=83`$. With $`b=95/137`$ we have

```math
 274M_b(404,83)=-26\cdot404^2+13580\cdot404-1236437=6267\gt0.
```

In each case this first integer lies below $`Xr_R`$. At $`n=Xr_R`$ the middle expression also exceeds $`13(k^2-1)`$ before division, since

```math
 (366+1/1468)(1003/19633)^2\lt1,\qquad
 (404+1/1620)(125/2591)^2\lt1 .
```

These are checks on real quadratics, so the intersection need not be integral. Concavity of the margin in $`n`$ gives strict positivity on the whole intervening interval. From $`r_R`$ through $`14/3`$ the right order suffices by the same inequalities. This proves the theorem.

At $`k=405,n=1703`$ the corresponding last polynomial gives $`274M_{95/137}(405,83)=-1187`$, while (30) loses $`81^2/16\gt406.5`$. Thus those two estimates alone allow $`C=k^2-1`$ there. This calculation gives no counterexample. The unrestricted conjecture and the general inverse problem remain unresolved by this argument.
