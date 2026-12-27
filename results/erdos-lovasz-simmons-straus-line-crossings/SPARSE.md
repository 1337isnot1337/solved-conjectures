# A line crossing bound for $n\ge 23k$

OpenAI Codex and Cinna Davis · 26 December 2026

Let $V$ consist of $n$ distinct planar points, no three collinear. Draw a simple graph on $V$ with $e$ straight edges, allowing edges to cross each other. Write $C$ for the largest number of edges with endpoints strictly separated by one line missing $V$. Each edge counts once, including when several edges meet the line at the same point.

**Theorem.** For every positive integer $k$ and every such graph with $n\ge 23k$,
```math
 C\ \ge\ \frac{2k}{n}(e+n/2)-k^2. \tag{1}
```
In particular, if $e\ge nk+1$, some such line crosses at least $k(k+1)+1$ edges. At exactly $nk+1$ edges this is sharp.

The last lower bound follows by integrality since the right side is at least $k(k+1)+2k/n$. For context see Erdős, Lovász, Simmons and Straus, *Dissection Graphs of Planar Point Sets*, pp. 139 and 149, <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=11>. Conjecture 5.4 asks for $k^2$ edges above $nk$. The theorem here is restricted to $n\ge23k$ and leaves the general inverse question in Problem 5.3 open.

We use the open edges of Alon and Perles, *On the intersection of edges of a geometric graph by straight lines* (AP), p. 75, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=1>. A line through vertices can be perturbed off them preserving every transverse crossing of an open edge. If it contains an edge, tilt about an interior point of that edge, which is the only edge on the line. AP already give sharp cases at $nk+1$, including $2pk\le n\le 2p(k+1)$ for a positive integer $p$, in Theorem 4.7(3), equation (4.6), and Remark (2), pp. 82–84, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8> and <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=10>.

For sharpness use AP's convex construction, Theorem 3.1, pp. 77–79, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=3>. On a strictly convex $n$-gon take every edge of cyclic length $1$ through $k$, and one of length $k+1$. Each of the first $k$ lengths supplies $n$ distinct edges since $k+1<n/2$. A cutting line divides the circular order into two intervals. A crossed edge of length $j$ spans one of their two boundary gaps along its short arc. Each gap is spanned by just $j$ such arcs. Hence the count is at most $2\sum_{j=1}^k j+1$.

The proof of (1) has two parts. First, a counterexample would prevent two disjoint angular intervals from carrying certain moving intersections of half-planes. Then we construct two such intervals by counting changes of sign about a point of large half-plane depth. The two intervals need not be antipodal.

## 1. Separated blocks and the residual set

Put
```math
 B(a)=\binom a2,\qquad B=B(k),\qquad
 \lambda=\frac{B+C/2}{k},\qquad P(S)=e(S)-\lambda |S|+C/2,
```
where $e(S)$ is the number of edges induced by $S$. Thus (1) is $e\le\lambda n$. Write $n=mk+r$, $0\le r<k$.

We give the prescribed splitting argument of AP, Lemmas 4.1–4.2, pp. 80–81, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=6>. Two finite subsets strictly separated by a line can be split simultaneously with any prescribed numbers of each on the positive side. Start with a generic separating normal, with the first set above the second. Rotate through a half-turn and take the largest projections in their union up to the required total. The first set's contribution moves from its feasible maximum to its feasible minimum by changes of at most one. Indeed any projection tie is between just two points, and at most one tied pair can straddle the chosen rank even when other pairs tie simultaneously. Choose a generic direction attaining the quota and a threshold missing all of $V$. In particular, $2p$ blocks of prescribed positive sizes summing to $n$ can be pairwise separated by $p$ lines, meaning that each pair of blocks is separated by some line. First cut off the total size of the first $p$ blocks. Then peel off one block from each of the two remaining lists simultaneously, $p-1$ times.

For $r=0$ and even $m$, take $m$ blocks of size $k$. The lines account for all interblock edges and the remaining edges number at most $mB$, so $e\le(m/2)C+mB$. For odd $m$ take three blocks of size $2k$ and $m-6$ of size $k$ by $(m-3)/2$ lines. For each pair of large blocks bisect both with a common line, counting that line with weight $1/2$. A bisection of a large block $S$ cuts at least $e(S)-2B$ of its edges. The two bisections involving $S$ need not agree, since each gives this bound. The same estimate follows and equals $\lambda n$.

Henceforth $0<r<k$, so $k\ge2$. Set
```math
 t=k+r,\qquad w=k-r,\qquad M=t+k-1,\qquad L=t+2k-2.
```
Assume $e>\lambda n$. Call a set positive if $P(S)>0$.

**Residual set lemma.** Suppose two strict half-planes cut out an intersection $S$ of $t$ vertices, and the other three cells have sizes $xk,yk,zk$ with $x,y,z\ge2$ integers. Then $S$ is positive.

Indeed the first two lines cover all edges between distinct cells. Each of the other three cells is to be split into $k$-blocks. Call the number of its blocks minus one its demand. The initial total demand is $x+y+z-3=m-4$. We can pay one line for every two units, allowing half weights. Throughout, the cells being processed are pairwise strictly separated, as children are separated from each other and inherit all previous separations from other cells.

If one demand $D'$ exceeds the other two $a+b$, split its $D'+1$ blocks as evenly as possible and simultaneously peel one block from the cell of demand $a$. Now the largest child demand is $\lfloor D'/2\rfloor$. This and $a-1,b$ are each at most $(D'+a+b-2)/2$ since $D'\ge a+b+1$ and $a,b\ge1$.

With total demand $s$ and each demand at most $s/2$, an even total can be paired off by repeatedly decreasing the two largest demands by one. All demands equal to $s/2$ are among these two, so the condition persists. For odd $s$ first reserve one unit from each of the three largest demands. There are three positive demands or more, and every demand of size $(s-1)/2$ is among the three. Pair the remaining even total by the preceding rule. Perform the ordinary pairs by simultaneous peeling, leaving three $2k$-blocks in the reserved case. Finish those by the three half-weight bisections above. Summing the line costs and the within-block allowances gives
```math
 e\le (m/2)C+(m-1)B+e(S)=\lambda n+P(S),
```
as claimed.

## 2. Moving positive sets

Consider a sequence of positive $t$-sets with successive terms equal or differing by a single exchange. If the first and last meet in at most $r+1$ vertices, the union of the sequence contains a positive $2k$-set.

Suppose otherwise. Inside the union use the graph of positive sets of sizes strictly between $k$ and $2k$, with adjacency by an insertion, deletion or exchange. In the component of the sequence maximize $P$ at $W$. For every $T$ in this component both $W\cap T$ and $W\cup T$ belong to the component. To prove it follow a path from $W$ to $T$. At each step each of the two derived sets changes by at most one move, so by induction its new size lies in $[k,2k]$. At $k$ its value is nonpositive by the clique bound, and at $2k$ by assumption. Any positive derived set would therefore still be in the component. Consequently both values are at most $P(W)$. But at the new path vertex $T'$,
```math
 P(W\cap T')+P(W\cup T')\ge P(W)+P(T')>P(W),
```
since the excess in the weak inequality counts edges between the two differences. Both values must be positive. This proves the induction.

Writing $u=|W|$, each end contains at least $k+1$ points of $W$ and at least $u+t-2k+1$ by the union bound on its size with $W$. Thus the ends have at least
```math
 \max\{2k+2-u,\ u+2r+2-2k\}\ \ge\ r+2
```
common vertices in $W$, a contradiction.

Two such sequences with disjoint unions are impossible. They give disjoint positive $2k$-sets, which admit a common strict bisector even without separation. For each set take the midpoint between its middle two ordered projections on a unit normal. These midpoints are continuous and change sign at the antipode. Their difference vanishes somewhere. At the common value a tie at the middle can occur in just one set and comprises just two vertices, by general position. Tilt the line about their midpoint to separate them, preserving all strict signs. In the absence of a tie simply avoid any unused vertices by a small perturbation. Each set $S$ contributes at least $e(S)-2B=C/2+P(S)>C/2$ crossed edges, impossible.

## 3. Angular intervals

Take $o$ off the lines through all vertex pairs. At normal angle $\theta$ let $f(\theta)$ be the number of positive projections relative to $o$. In one turn each vertex enters the positive side once and exits once, at antipodal angles. These $2n$ events are distinct. Use generic angles between events, avoiding all projection ties as well. Heights are the values of $f$ between events. Write $D=\min f$, so $\max f=n-D$. A half-turn starting at height $F$ contains $n-F$ entries and $F$ exits. Assume for now
```math
 D-(k-1)\ \ge\ t+2k. \tag{2}
```

Use ranks satisfying
```math
 q\equiv r,\quad Q\equiv0\pmod k,\qquad q\le Q,\qquad
 q,n-Q\ge t+2k,\qquad b=t+Q-q. \tag{3}
```
Here $b$ is a positive multiple of $k$ and $b\ge2k$. Consider four ordered angles $\alpha\le\sigma\le\tau\le\gamma$ in one turn. Call $[\alpha,\gamma]$ a zone if the following conditions hold.

* The rows $[\alpha,\sigma]$ have $f\ge q$, and the columns $[\tau,\gamma]$ have $f\le Q$.
* The gap $[\sigma,\tau]$ has at most $r+1$ exits, with no height restriction inside it.
* Each of $[\alpha,\tau]$ and $[\sigma,\gamma]$ has length less than $\pi$ and contains at least $b$ entries. As explained below, the entry condition on either span may be replaced by the corresponding endpoint intersection having size at least $t$.

**Zone lemma.** Two zones with disjoint interiors contradict $e>\lambda n$.

For row $\theta$ use the set $A(\theta)$ of the $q$ highest projections. For column $\phi$ use the set $R(\phi)$ of the $n-Q$ lowest projections. The former have positive and the latter negative signs at their respective angles. Whenever their intersection has size $t$, the other three cell sizes are $q-t,n-Q-t,b$. They meet the residual set lemma, so the intersection is positive.

Write $c(\theta,\phi)=|A(\theta)\cap R(\phi)|$. For $0\le\phi-\theta<\pi$, every entry between the angles is outside both caps, and every intersection vertex exits between them. Hence
```math
 c(\theta,\phi)\ \ge\ q-Q+\#\{\text{entries between the angles}\}.
```
In particular $c(\alpha,\tau),c(\sigma,\gamma)\ge t$, whereas $c(\sigma,\tau)\le r+1<t$. Only these two lower bounds are needed from the entry conditions.

Restrict the array of counts to $\phi-\theta<\pi$, even if the *whole* zone exceeds a half-turn. With row fixed the count is nondecreasing as the column advances. Indeed a vertex in $A(\theta)$ starts above any vertex outside it, and such a pair can reverse order only once in a half-turn. Thus at a bottom-rank swap a member of $A(\theta)$ can enter in place of a nonmember but cannot leave in its favor. With column fixed the count is nonincreasing as the row advances, by the same comparison going backwards from the column. At each rank swap a count changes by at most one.

On column $\tau$ advance to a row with count $t$ and continue to the final row $\sigma$. In each of these rows the first count is at most $t$ and the last available count at least $t$. For an untruncated row the latter follows by comparison to $(\sigma,\gamma)$. For a truncated row the two caps become nested at the antipode, giving count $\min(q,n-Q)>t$ just before it. Thus the target columns form a nonempty interval of consecutive column states in each row, traversable by single exchanges.

Here are details of the connection across a row swap at $`\theta_*`$. Use the common column range ending at $\gamma$ or just short of $`\theta_*+\pi`$, whichever comes first. In the latter case both one-sided row caps still have count greater than $t$ near that endpoint. The earlier cap gives nesting just before the antipode and the other differs by one exchange. This also covers endpoint equality. Hence both rows have target intervals on the common range. One may take row representatives arbitrarily close to the swap, since finitely many generic column choices strictly before the cutoff persist. Within a fixed row state the available column range only expands as the row advances.

If the target intervals overlap, the same column links the two rows. Otherwise the earlier row's target interval comes first and they are adjacent, since the two counts differ by at most one. The column swap between them takes the pair of counts from $(t,t-1)$ to $(t+1,t)$. Before it the smaller intersection is contained in the larger, by the row exchange. The entering column vertex is in both row caps and the leaving vertex in neither, since both counts go up. So the two diagonal target sets differ by a single exchange. We obtain a sequence starting on column $\tau$ and ending on row $\sigma$.

Every vertex in the sequence exits in $(\alpha,\gamma)$. A common vertex of the two ends exits in the gap, so the ends overlap in at most $r+1$ vertices. Disjoint zone interiors give disjoint unions since each vertex has a unique exit. Section 2 now proves the lemma.

## 4. Counting entries and extending the two sides

A gap with at most $r+1$ exits has length less than $\pi$ by (2). If its endpoints satisfy the row and column bounds, its entry count $g$ is less than $b$ by the two estimates on $c(\sigma,\tau)$. To build a zone, allot the nearest $b$ entries backwards from $\tau$ and the nearest $b$ forwards from $\sigma$. These include the gap on both sides, so the cost in entries is
```math
 2b-g. \tag{4}
```
We must check the height bounds for the allotted rows and columns. If an allotted span would reach $\pi$, shorten it from its outer end to just under $\pi$. The endpoint count then exceeds $t$ by nesting at the antipode of the fixed inner angle, which is generic. This only restricts the height tests. In particular the construction never needs an assumption $b\le D$.

Use cumulative entry counts as coordinates, modulo $n$ on a full turn. If the gap runs from coordinate $u$ to $u+g$, the allocation runs from $u+g-b$ to $u+b$. These are counts between events. Outer angles can be chosen just outside the first and last entries used by each zone. When allocations abut, even if there are intervening exits, choose endpoints next to their own entries so their interiors do not overlap. All angles may avoid the finite set of projection ties. The gap is internal because $g<b$. For a prescribed common split $\sigma=\tau$ we count a gap of size zero.

Here is a useful height test on a subarc of the sweep. Denote its starting and ending heights by $P_0,T$, and its entry count by $h$. At a position $z$ between events let $a(z)$ count its entries so far. Suppose $\sigma,\tau$ are in this arc, its prefix through $\sigma$ has height at least $q$, and its suffix from $\tau$ has height at most $Q$. It suffices for the outer extensions that
```math
 a(\tau)\ge Q+t-P_0,\qquad h-a(\sigma)\ge T+t-q. \tag{5}
```
Indeed extending back beyond the start takes at most $b-a(\tau)$ further entries if positive, so the height there is at least $P_0-(b-a(\tau))\ge q$. The forward extension uses at most $b-(h-a(\sigma))$ further entries if positive, giving height at most $Q$. Either side can instead be checked directly by exhibiting enough entries with the required heights. Enlarging a gap within the arc only improves (5) and shortens the tested prefix and suffix.

In particular, for fixed ranks with $P_0\ge Q+t$ and $T\le q-t$, take the last position with prefix minimum at least $q$ and the first with suffix maximum at most $Q$. If their admissible ranges overlap use a common split. Otherwise use the two positions in order as $\sigma,\tau$. Their heights are exactly $q,Q$ since steps have size one. The gap has at most $h-(Q-q)$ exits. Thus this construction works whenever
```math
 h\le Q-q+r+1. \tag{6}
```

We will occasionally reverse the word of entries and exits **keeping each letter** and use the complemented heights in reverse order. This gives valid constructions for the original word. Reflect each interval back and interchange the ranks by $(q,Q)\mapsto(n-Q,n-q)$. The congruences, width, entry counts, exit counts and required height bounds are preserved, exchanging the two sides. Antipodal positions are still antipodal. This operation differs from taking the antipode alone, which interchanges entries and exits and sends every height $F$ to $n-F$.

## 5. A center and the possible widths

Replace each vertex by a unit mass isotropic Gaussian of the same small standard deviation. For center $o'$ and unit normal $u$ let $G(o',u)$ be the mass in the positive open half-plane through $o'$. It is jointly continuous and strictly decreases when the center moves with positive projection on $u$. The minimum over $u$ is continuous, positive at any finite center, and tends to zero at infinity by using the outward radial normal. Let $`o_*`$ maximize this minimum and denote its value by $`d_*`$.

The minimizing normals at $`o_*`$ contain zero in their convex hull. Otherwise the negative of the nearest point of this compact convex hull to zero has strictly negative inner product with every minimizing normal. Moving the center a small distance along it increases the mass throughout a neighborhood of the minimizing directions and keeps the other values above $`d_*`$ by compactness. This is impossible. For completeness, any convex representation in the plane can be reduced to at most three terms by adding a multiple of an affine dependence until a coefficient vanishes. Hence the convex hull of the compact set of minimizers is itself compact.

If two minimizing normals are antipodal then $`d_*=n/2`$. Otherwise three suffice with zero strictly inside their triangle. Their successive angular gaps are less than $\pi$ and their positive sides cover the plane except $`o_*`$. Thus $`d_*\ge n/3`$. The three antipodes interlace them, since each open arc between consecutive normals contains the antipode of the remaining normal. The corresponding masses alternate between $`n-d_*`$ and $`d_*`$.

We specify the approximation error. Choose equal closed disks about the vertices so small that no line meets three. For each noncollinear triple the minimum width of a strip containing it is positive by compactness of the normal circle, and there are finitely many triples. Before maximizing, choose the Gaussian width so the total mass outside the respective disks is less than $1/8$. For any line missing the vertices, the difference between the vertex count and the mass on one side is at most $1+1/8$. The two disks the line may meet contribute at most $1/2$ each by symmetry about their centers, and the other errors are bounded by the tails. Perturb $`o_*`$ off all vertex-pair lines and any selected normals to generic positions preserving cyclic order and antipodes. By uniform continuity near $`o_*`$ over the normal circle the mass errors from perturbation can all be kept below $1/8$. For this $o$,
```math
 D\ge d_*-5/4\ge n/3-5/4.
```
This implies (2), since $n\ge23k$ and $r\le k-1$. The chosen integer low heights are at most $`d_*+5/4\le D+5/2`$, hence at most $D+2$. The high heights are at least $n-D-2$.

Let $q_0=ak+r$ be the greatest integer of that residue at most $D$. The **global ranks** $q_0,n-q_0$ satisfy (3) and their height tests hold everywhere. Their width is
```math
 b_0=t+n-2q_0=Jk,\qquad J=m+1-2a.
```
Any one zone costing at most $n-2b_0$ entries leaves space for a global zone in its complement. In particular, if $4b_0\le n$ take two global zones with common splits, using four successive groups of $b_0$ entries. This covers $`d_*=n/2`$ since $b_0\le n-2D+L\le L+5/2$ in that case.

We may therefore assume $4b_0>n$ and use the six alternating chosen directions. On the three arcs going from a chosen high to the next chosen low let $P_i,T_i$ be the endpoint heights, $d_i=P_i-T_i$, and $h_i$ the entry counts. The intervening arcs are the antipodes of these arcs, with $h_i+d_i$ entries. In particular
```math
 \begin{split}
 d_i&\ge n-2D-4\ge (J-3)k-r-2,
 \\ n&=\sum_{i=1}^3(2h_i+d_i),
 \\ \min_i h_i&\le\frac{(m-3J+9)k+4r+6}{6}.
 \end{split} \tag{7}
```
Here $D\le q_0+k-1$. In each construction below, fixed ranks will lie between $q_0$ and $n-q_0$, so (2) gives the required rank sizes. Ranks obtained by rounding actual extreme heights outwards by at most $k-1$ have the same size bounds.

Since $J>m/4$ and $J$ has parity opposite to $m$, the full list for $m\ge23$ is

* $J\ge10$,
* $J=9$ with $m=24,26,28,30,32,34$,
* $J=8$ with $m=23,25,27,29,31$,
* $J=7$ with $m=24,26$,
* $J=6$ with $m=23$.

## 6. Widths $J\ge10$

Write $c=J-6\ge4$ and put
```math
 \ell=q_0+3k,\qquad U=n-\ell,\qquad U-\ell=(c-1)k-r.
```
Then $P_i-U,\ell-T_i\ge2k-1\ge t$. On each of the three arcs in (7) we will specify a gap with a marked point inside it, allowing an empty gap at the mark. Its ranks and entry count $g$ will satisfy
```math
 2b-g\le 2h_i+d_i,\qquad b\le L+h_i. \tag{8}
```
We check the height tests for the requested entries whenever they are allotted, and then show how to fit two of the three requests.

Fix an arc and abbreviate $h=h_i$, $d=d_i$. We have $d\ge7k-r-2\ge2M$ and $d\ge4k$.

If $h\le(c-1)k+1$, take the smallest positive $p$ with $pk\ge h-1$. Then $p\le c-1$. Use $Q=U$, $q=U-(pk-r)\ge\ell$. Condition (6) holds and $b=(p+1)k\le h+2k$, proving (8).

For $h>(c-1)k+1$ use the following split. At a position of height $F$ write $x,y$ for exits to its left and right on the arc, $A$ for $F$ minus the preceding minimum and $Z$ for the following maximum minus $F$, including the position itself on both sides. We have $A+Z\le h$. Moving the split across the arc, $x-Z$ begins nonpositive, ends at $h+d$, and advances by zero or one. Removing an initial entry from the right side decreases $Z$ by one. Removing an exit increases $Z$ by zero or one while increasing $x$ by one. Choose $x-Z=M$. Then $y-A\ge d-M\ge M$.

Round $F-A$ down to $q\equiv r$ and $F+Z$ up to $Q\equiv0$ modulo $k$. With $R=A+Z$,
```math
 b\le L+R\le L+h,\qquad
 x\ge t+Q-F,\qquad y\ge t+F-q.
```
The last two inequalities are (5) rewritten at the split using height changes. If $2b\le d+2h$ use that split. Otherwise we need a gap saving $g=2b-d-2h>0$ entries. From $b>h+d/2$,
```math
 h-R\lt L-d/2\le(3r-k-2)/2\le r+1,\qquad
 g\le 2L-d\le3r-k-2<2k.
```
The interval from the preceding minimum through the split to the following maximum rises by $R>h-r-1>2k-1$. It has at least $R$ entries and at most $h-R$ exits. Choose a subinterval containing the split and exactly $g$ entries by taking the nearest entries on each side up to availability. It has at most $r+1$ exits. This enlarges the empty gap, which preserves the height tests, giving (8).

To pack the requests, let $g_L,g_R$ count the gap entries before and after each mark. The allocation needs $b-g_R$ entries on its left and $b-g_L$ on its right. Summed over the three marks the demands are at most $n$ by (7)–(8). Thus some interval between successive marks accommodates both demands facing into it. For the two selected arcs $i,j$, the complementary interval contains both their antipodal arcs, since the ascent between the selected arcs is opposite the third arc. It supplies at least
```math
 (h_i+d_i)+(h_j+d_j)\ge b_i+b_j
```
entries, enough for the two other demands. Here $d_i,d_j\ge L$. We obtain disjoint zones by Section 4.

## 7. Width $J=9$

Take the arc of (7) with least $h=h_i$ and write $P_0=P_i$, $T=T_i$, $d=d_i$. With $\ell=q_0+3k$ and $U=n-\ell$ we have $U-\ell=2k-r$, $P_0-U,\ell-T\ge2k-1\ge t$. For $m=24,26$, (7) gives $h\le(8k+4r+6)/6\le2k+1$. Use (6) with $\ell,U$, giving width $3k$ which fits with the global $9k$.

For the other four cases use ranks depending on the position. With $a(z)$ as in Section 4 let $q(z)$ be the least integer congruent to $r$ modulo $k$ at least $T+t-h+a(z)$, and $Q(z)$ the greatest multiple of $k$ at most $P_0-t+a(z)$. Both are nondecreasing and
```math
 q(z)\le\ell\le U\le Q(z).
```
The prefix minimum through $z$ is at least $q(z)$ on an initial interval of positions. The suffix maximum from $z$ is at most $Q(z)$ on a terminal interval. Both intervals are nonempty. Take a common split $\sigma=\tau$ if possible. Otherwise take the last position of the first interval and the first of the second as $\sigma,\tau$. Write $A$ for the minimum through $\sigma$ and $Z$ for the maximum from $\tau$ onwards.

Choose $Q$ as small as possible and then $q$ as large as possible, subject to their residues and
```math
 \max(q_0,q(\sigma))\le q\le A,\qquad
 Z\le Q\le\min(n-q_0,Q(\tau)),\qquad q\le Q.
```
These choices exist since the lower bound for $q$ is at most $\ell$, the upper bound for $Q$ is at least $U$, and $A\ge q_0$, $Z\le n-q_0$ together with admissibility give nonempty individual rank ranges. They give (5). If the order constraint changes the ordinary downward rounding of $A$ or upward rounding of $Z$, then the ordered ranks are consecutive across the two residue classes, with $Q-q=k-r$ and $b=2k$. Indeed $Q$ rounds up the larger of $Z$ and the lower bound for $q$, then $q$ rounds down the smaller of $A$ and $Q$. Otherwise
```math
 b\le L+Z-A\le L+h. \tag{9}
```
The last inequality uses the order of attainment of the two extrema.

To bound gap exits, empty and single-event gaps suffice immediately. For at least two events let $z_1$ be just after the first and $z_2$ just before the last. The failed prefix at $z_1$ and failed suffix at $z_2$ give a low height $F_1$ at or before $z_1$ and a high $F_2$ at or after $z_2$. Since rounding costs at most $k-1$ and an adjacent step changes the entry count by at most one,
```math
 F_1\le T+M-h+a(\sigma),\qquad F_2\ge P_0-M+a(\tau).
```
For example $F_1\le q(z_1)-1\le T+M-h+a(z_1)-1$, and the other inequality follows from $F_2\ge Q(z_2)+1$. The interval between these heights misses at most two gap exits. With $g=a(\tau)-a(\sigma)$, the number of gap exits is at most
```math
 h-(F_2-F_1)+2\le 2M-d-g+2\le 3r-2k+2\le r,
```
using $d\ge6k-r-2$. Thus we have an admissible gap.

For $m=28,30,32,34$, respectively, the bounds (7) and (9) give $b/k\le6,6,7,7$, since $b$ is a multiple of $k$ and
```math
 L+h\le \frac{mk+10r-6}{6}.
```
Only $m=28,b=6k$ could exceed the budget with the global width. In this case $Z-A\ge3k-r+2$. Enlarge the gap to the interval between those extrema, which contains it. That interval has at least $3k-r+2$ entries and at most
```math
 h-(Z-A)\le(-8k+10r-6)/6\le r+1
```
exits. By (5) it is valid and saves at least the required $2k-r$ entries. This finishes $J=9$.

## 8. Alternating high and low groups

For the remaining cases use integer levels $`H>L_*`$ with $`H+L_*=n`$. Inspect the cyclic sequence of visits to $f\ge H$ and $`f\le L_*`$, ignoring all intermediate heights. If there are visits, both types occur by antipodality. Group consecutive visits of each type. A high group is the arc from its first to its last visit, including intermediate heights between them, and likewise for a low group. Each group starts and ends at the same threshold height, so its entry and exit counts agree. The transition from a high group to the next low group is a **descent** $H$ to $`L_*`$, with all interior heights strictly intermediate. The opposite type is an ascent. There is no monotonicity assumption inside these arcs.

Represent positions by the open spaces between successive events. Boundary positions can be chosen consistently at antipodes, using one position for a group consisting of a single visit. The half-turn acts on the $2p$ groups by a cyclic shift of order two exchanging types. It must shift by $p$ places, so there are an odd number $p$ of descents. It sends descents to ascents and preserves group entry counts. Write $`d=H-L_*`$. A descent of $h$ entries has $h+d$ exits and the opposite ascent has $h+d$ entries. Thus with $h_i$ the descent counts and $s_i$ the low group counts,
```math
 n=pd+2\sum_{i=1}^p(h_i+s_i). \tag{10}
```
In Sections 9 and 11 the three chosen high and low directions already reach the thresholds in alternating order, so $p\ge3$ there.

## 9. Width $J=8$

Let
```math
 \ell=q_0+3k,\quad U=n-\ell,\quad U-\ell=w,\qquad
 H=U+2k-1,\quad L_*=\ell-2k+1,\quad H'=U+k+1,\quad L'=\ell-k-1.
```
Indeed $H=n-q_0-k-1\le n-D-2$, $`L_*\ge D+2`$. We have $d=5k-r-2$. The intermediate thresholds $H',L'$ can equal $`H,L_*`$ when $k=2$.

In this case any width at most $3k$ fits with the global $8k$. So does width $4k$ with a gap of at least $w$ entries, and for $m\ge25$ even without a gap. We argue under the assumption that no two zones fit.

### 9.1. Necessary rises

On each descent, use the last position with prefix at least $\ell$ and the first with suffix at most $U$. Both exterior tests (5) hold because $`H-U=\ell-L_*=2k-1\ge t`$. A common split or a gap of at most $r+1$ exits would give width $2k$. Consequently the first visit to $\ell-1$ precedes the last to $U+1$, and the gap from just before the first visit to just after the last contains at least $r+2$ exits. Its net rise is $w$. The two boundary steps are exits, so the inner rise from $\ell-1$ to $U+1$ contains at least $w+r+2=k+2$ entries. Thus every descent has $h_i\ge k+2$ and every ascent has at least $6k-r$ entries.

Call a descent early if it visits $L'$ before some visit to $U+1$, and late if it visits $\ell-1$ before some visit to $H'$. Each condition costs at least $2k+2$ entries. In the early case use $q=\ell-k,Q=U$ and the gap from just before the first $L'$ to just after the last $U+1$. Its inner rise has height $k+w+2$, supplying at least $r+1$ entries after the gap start, which meets the only possible shortage $`L_*+t-q=r+1`$ in (5). For the late case take $q=\ell,Q=U+k$ and go from just before the first $\ell-1$ to just after the last $H'$. The same rise covers the left shortage $Q+t-H=r+1$. Both are width $3k$ tests. The gaps must therefore have at least $r+2$ exits, giving at least $k+w+r+2=2k+2$ entries on the respective inner rises.

If both conditions hold, the cost is at least $3k+2$ entries. When the first $L'$ precedes the last $H'$, use the analogous gap with $q=\ell-k,Q=U+k$. The rise covers both shortages. The width is $4k$ and the gap rises by $2k+w$, already saving at least $w$ entries. Again it must contain at least $r+2$ exits. If the last $H'$ is earlier than the first $L'$, the two previously counted rises are disjoint. This proves the cost in both orders.

### 9.2. Choosing two descents

Call a low group affected if it reaches $H'$. It then has at least $`H'-L_*=4k-r`$ entries, as does its opposite high group. At least one low group is unaffected. If all were affected, the group pairs and transition pairs together would require at least
```math
 6(4k-r)+3(7k-r+2)>31k+r
```
entries.

For $m\le27$, there are exactly three descents, since $p$ is odd, $p\ge3$ and $5(7k-r+2)>27k+r$. By (10)
```math
 \sum h_i\le \frac{m-15}{2}k+2r+3. \tag{11}
```
For $m=23,25$ and for $m=27$ with $2r\le k$, this is less than $7k+6$. Counting early and late separately, four occurrences are impossible by Section 9.1. Thus at least two descents are not early or at least two are not late. Reverse the word as in Section 4 if needed, which interchanges early and late. If a low group in this orientation is affected, (11) drops by $4k-r$, leaving at most $4k$ for $m\le25$, or $2k+3r+3\le7k/2+3$ for $m=27$ with $2r\le k$. These are less than the $4k+6$ needed for even one occurrence. Thus either all descents are free of both conditions or all low groups are unaffected in the chosen orientation.

For $m=27$ with $2r>k$, a single early or late occurrence gives a different construction. Take the rise of height $k+w+2$ with $s\ge2k+2$ entries just proved. Discard $r-w$ entries at each end, leaving at least $4w+2$. From the remaining entries take $N=\lfloor(s-2(r-w))/w\rfloor$ disjoint groups of $w$ consecutive entries, placing endpoints immediately around each group. The available exits in the rise satisfy
```math
 s-k-w-2\le Nw+r-3w-3\le Nr-3
```
by the definition of $N$ and $r>w$. Some group therefore has at most $r+1$ exits. Its end has at least $r$ entries of the descent before it and its start at least $r$ after it. Use that group as a gap for $q=\ell-2k,Q=U+2k$ of width $6k$. The preceding and following full ascents supply at least $6k-r$ entries each. On the left the heights from the start of the preceding ascent through the high group and the descent stay at least $`L_*-1=q`$. On the right they stay at most $H+1=Q$ through the low group to the end of the next ascent. The total cost with a global zone is $28k-w=n$. Thus neither condition can occur.

For $m=29,31$, if some $h_i\ge2r$, a common split leaving at least $r$ entries of that descent on each side gives the same $6k$ test, now without a gap. Otherwise neither condition can occur since each needs at least $2k+2$ entries.

In all cases choose a descent $X$ and let $Y$ be the descent opposite the ascent immediately following $X$. We can arrange that neither $X$ nor $Y$ is early, and that the low group after $X$ is unaffected. If there are no occurrences, take any unaffected group. In the only remaining situation there are three descents, all low groups unaffected and at least two descents not early. The map $X\mapsto Y$ is a three-cycle, since the half-turn shifts the six groups by three places. Thus one ordered pair joins the two desired descents.

### 9.3. Using the pair

Take $\beta$ on $X$ just after the last $U+1$, at height $U$. The prefix has height at least $\ell-k$ since $X$ is not early, and includes the rise of at least $k+2$ entries from Section 9.1. The suffix stays at most $U$. If at least $r+1$ entries remain on $X$, the common split at $\beta$ with $q=\ell-k,Q=U$ meets (5) at width $3k$.

Otherwise take $q=\ell-k,Q=U+k$, of width $4k$. The prefix covers the left shortage $r+1$. On the right the unaffected low group keeps the height below $H'$ until the following ascent, on which we can continue until just before the first $H'$. The entry count on this part of the ascent equals the exit count on $Y$ up to just before its first $L'$ by antipodality. Since $Y$ is not early, that prefix contains its whole required rise of at least $k+2$ entries. Hence the available count is at least
```math
 H-L'-1+k+2=5k-r+1>4k.
```

Only $m=23$ requires a saving. Here $U=12k$, $2U-n=w$. The first $w$ exits after $\beta$ lie on $X$ because $`U-L_*=3k-r-1\ge w`$, and are reached using at most $r$ entries. Take the antipode of the interval from $\beta$ through these exits as the gap of the global zone. Relative to entry coordinate zero at $\beta$ it runs from $n-U$ to $n-U+w=U$ and has at most $r$ exits. Its allocation goes from $U-8k=4k$ to $n-U+8k=n-4k$, exactly complementary to the first zone. This proves the case $J=8$.

## 10. Width $J=7$

Here $m=24$ or $26$. Put
```math
 \ell=q_0+2k,\qquad U=n-\ell,\qquad U-\ell=2k-r,
 \qquad H=U+k+1,\qquad L_*=\ell-k-1.
```
Thus $`d=H-L_*=4k-r+2`$, and $H=(m/2+2)k+1$. These levels differ from the preceding case. In particular we do not assume that the chosen directions reach them. If there is no visit to $H$ or higher, antipodality gives $`L_*+1\le f\le H-1`$ throughout. The ranks $\ell-k,U+k$ then work globally at width $5k$, so two zones fit. Otherwise use the groups of Section 8, allowing $p=1$.

Assume that no two zones fit. A gap of
```math
 v=28k-n
```
entries and at most $r+1$ exits anywhere would give a global zone of cost $14k-v$, leaving $14k$ entries for a second global zone. Hence by antipodality every arc with at least $v$ exits has at least $r+2$ entries. This uses the fact that an arc with more than the desired count can be restricted to that many consecutive events of the given type. Since $d\ge v$, every descent has $h_i\ge r+2$.

### 10.1. Short arcs and their antipodes

We claim that on **any** arc going from $H$ to $`L_*`$ with $h\le k+1$ entries, the first $2k$ exits are reached from the start with at most $r-2$ entries. The same holds backwards from the end for the last $2k$ exits. In particular when $r=1$ no such short arc exists. We require no bound on intermediate heights for this claim.

Take
```math
 q=\ell+k,\qquad Q=U,\qquad b=2k.
```
The only possible shortage in (5) is $Q+t-H=r-1$ on the left, since $`q-L_*=2k+1`$. Suppose $r-1$ entries are available by the $2k$-th exit. Take $\tau$ to be the later of the first position with suffix maximum at most $U$ and the position just after the $(r-1)$-st entry, using the start for zero entries. Take $\sigma$ to be the earlier of $\tau$ and the last position with prefix minimum at least $q$. Both height tests and (5) hold. If $\sigma<\tau$, the height at $\sigma$ is $q$. When $\tau$ is the first admissible suffix position its height is $U$, so the gap has at most $h-(U-q)\le r+1$ exits. Otherwise $\tau$ was reached by the $2k$-th exit, while at least $H-q=2k-r+1$ exits preceded or reached $\sigma$. The gap then has at most $r-1$ exits. The common split case has no gap exits. In all cases this width $2k$ would fit with a global zone, a contradiction. This proves the first assertion, and reversing as in Section 4 proves the last-exit assertion.

For $m=26$ we have $v=2k-r$. The first $2k$ exits on a short descent would violate the $v$-exit requirement above. Consequently every $h_i\ge k+2$. Also $d\ge2v$, so two disjoint runs of $v$ exits on a descent give $h_i\ge2(r+2)$.

For $m=24$ consider a descent $X$ and the ascent immediately before it, with a high group of $s$ entries between them. Let $Y$ be the descent opposite this ascent. We claim it is impossible to have both
```math
 h_X\le k+1,\qquad h_Y+s\le k+1. \tag{12}
```
Indeed the arc consisting of $Y$ followed by the opposite low group goes from $H$ to $`L_*`$ and has $h_Y+s$ entries. Let $x$ be the start of $X$ and take its antipode $x'$ as entry coordinate zero, going forward one turn. Then $x$ has coordinate $`n-L_*=H=14k+1`$. By the first-exit assertion on $X$, the interval from $x'$ through the first $2k$ entries has at most $r-2$ exits. By the last-exit assertion on the extended $Y$, the interval ending at $x$ and going back through $2k$ entries also has at most $r-2$ exits.

Use as global gaps the first interval, of coordinates $[0,2k]$, and the subinterval of the second with coordinates
```math
 [12k+r,14k]\ \subseteq\ [H-2k,H].
```
The inclusion uses $r\ge1$. The second gap has $2k-r$ entries. The two allocations from Section 4 are
```math
 [-5k,7k],\qquad [7k,19k+r].
```
Since $19k+r=n-5k$, they fit exactly. This proves the impossibility of (12).

### 10.2. Combining the ascents

We now use width $5k$ with $`q=\ell-k=L_*+1`$ and $Q=U+k=H-1$. Center a common split in the interior of a descent $X$. If the preceding ascent is opposite $Y$ and the intervening high group has $s$ entries, the available left count before $X$ is
```math
 A_X=d+h_Y-1+s.
```
Start just after the first entry of that ascent, which leaves $`L_*`$. All heights from there through the high group and into the interior of $X$ are at least $q$. Similarly the available right count beyond $X$ is $B_X=d+h_Z-1+s'$ for the following low group of $s'$ entries and the following ascent opposite $Z$, stopping just before its last entry into $H$. All these heights are at most $Q$. The first and last steps of $X$ are exits, so an interior split can leave any chosen number from $0$ to $h_X$ of its entries on the left. A sufficient condition is therefore
```math
 A_X+h_X\ge5k,\qquad B_X+h_X\ge5k,\qquad
 A_X+B_X+h_X\ge10k. \tag{13}
```
Indeed reserve $\max(0,5k-A_X)$ and $\max(0,5k-B_X)$ entries on the respective sides. When $p=1$ both neighboring ascents denote the same arc on the circle. In that case (10) gives $A_X=B_X=(n+d)/2-1=H-1\ge5k$, and taking the nearest $5k$ entries on each side uses disjoint portions since $n>10k$.

For $m=26$, each ascent has at least $d+k+2=5k-r+4$ entries, so each shortage is at most $r$. The descent has at least $2(r+2)$ entries, proving (13).

Let $m=24$. For every $X$ the first inequality of (13) holds. Its failure would give
```math
 h_X+h_Y+s<5k-d+1=k+r-1.
```
Since $h_X,h_Y\ge r+2$, both inequalities in (12) would hold. The right-hand inequality $B_X+h_X\ge5k$ follows by reversal, which exchanges high and low groups and preserves the preceding short-arc argument.

It remains to find a descent with enough total room. Since each descent and its opposite ascent cost at least $d+2(r+2)=4k+r+6$ entries, $p$ is odd and at most five. If $p=5$, (12) implies $h_X+h_Y+s\ge(k+2)+(r+2)=k+r+4$ at every descent. Summing, each descent count occurs twice and each high group count once. By (10) this gives the contradiction
```math
 5(k+r+4)\le 2\sum h_i+\sum s_i\le n-5d=4k+6r-10.
```
If $p=3$, the sum over all descents of $A_X+B_X+h_X$ counts every entry once, each ascent a second time, and loses two per descent from the omitted endpoints. Hence
```math
 \sum_X(A_X+B_X+h_X)
 =n+\sum_i(d+h_i)-6\ge n+3(4k+4)-6>30k.
```
One descent satisfies (13), and $p=1$ was already handled. The resulting zone and one global zone cost $10k+14k\le n$. This completes the case $J=7$.

## 11. Width $J=6$

Here $m=23$. A global gap of $w$ entries with at most $r+1$ exits would give two global zones since $24k-w=n$. If none exists, antipodes imply that any arc with at least $2w$ exits has at least $2(r+2)$ entries, by splitting off two groups of $w$ exits.

Use
```math
 \ell=q_0+2k,\qquad U=n-\ell,\qquad U-\ell=w,\qquad
 H=U+k-1,\qquad L_*=\ell-k+1.
```
The chosen highs and lows reach these levels since $H=n-q_0-k-1$ and $`L_*=q_0+k+1`$. In a descent try $q=\ell,Q=U$ of width $2k$. Let $\sigma$ be just before the first height below $\ell$ and $\tau$ just after the last height above $U$. The prefix through $\sigma$ and suffix from $\tau$ each contain at least $2(r+2)$ entries. Indeed including one extra exit at the respective inner boundary gives at least $`H-\ell+1=U+1-L_*=2k-r\ge2w`$ exits without adding entries.

The shortages in (5) are both $r+1$. If $\tau\le\sigma$, take a common split between them with at least $r+1$ entries on either side. The prefix entry count moves by unit steps or zero, reaches at least $2(r+2)$ by $\sigma$, and at $\tau$ leaves at least that many entries to the right. The total is at least $2(r+2)$, so the required interval of counts is met. If $\sigma<\tau$ and the gap has at most $r+1$ exits, simply use it. Either construction fits with a global zone.

Consequently on every descent the gap from $\ell$ to $U$ must contain at least $r+2$ exits, hence at least $w+r+2=k+2$ entries in addition to the two exterior portions. Each opposite ascent has at least
```math
 H-L_*+k+2+4(r+2)=4k+3r+8
```
entries. Use any interior split on a descent with ranks $\ell-k,U+k$ of width $4k$. The preceding full ascent supplies enough entries on the left, and the following full ascent on the right. The heights through the high group on the left stay at least $`L_*-1=\ell-k`$, and through the low group on the right stay at most $H+1=U+k$. This zone fits with a global one.

In every case two zones with disjoint interiors have been obtained. The zone lemma contradicts $e>\lambda n$, proving (1). $\square$
