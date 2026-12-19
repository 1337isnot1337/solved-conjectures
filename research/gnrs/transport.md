# From common bags to all pairs at bounded adhesion

Let a finite connected positively weighted graph admit uniform padded partitions as in [Section 1](height.md). In a rooted tree decomposition suppose the intersections across tree edges have size at most $`k`$, where $`k\ge2`$. **The bags can be arbitrarily large.** Suppose a cut metric $`D_B\le C d`$ dominates $`c d`$ on pairs sharing a bag, with $`c>0`$. Then the whole graph has bounded $`L_1`$ distortion in terms only of $`C,c,k`$ and the padding parameters.

We use the methods and numbered lemmas of [OpenAI's treewidth paper](audit.md), abbreviated TW. The changes are to place updates and tests at the intersections, and to replace the limiting argument with a finite choice of a gap in the terminal distances. Here are details to specify exactly which parts of TW are used.

## 1. Laws and transport

Call a tree-edge intersection a separator. Use the root bag followed by the separators on a descending branch as the sequence of sets for the construction. Each separator separates all vertices on its two sides, allowing membership in the separator itself. This follows immediately from the connected occurrence subtrees. Thus distances to a fixed vertex below are nonincreasing down the sequence. For an earlier set $`A`$, a later separator $`P`$ and a vertex $`x`$ below it, a shortest path realizing $`d(x,A)`$ meets $`P`$. These are the separator facts of TW Lemma 2.1.

Maintain $`N`$ real functions on the whole graph, initially zero. A launch at a separator takes two unreserved functions having a common increasing order there, including ties. Replace them by $`f+u,f-u`$ for their average $`f`$ and a perturbation zero there with Lipschitz constant at most 3 and absolute value at most $`3\Delta`$, where $`\Delta`$ is the graph diameter. Keep both unchanged while reserved. At most $`q`$ simultaneous reservations require only $`N=2q+k!+2`$ functions. A first launch from all zero functions at the root needs no size bound.

TW Lemmas 3.1–3.2 apply directly. Each function stays $`L_p=3(N-1)`$ Lipschitz and bounded by $`L_p\Delta`$. Indeed for differences divided by three times the pair distance the sum over any $`j`$ indices stays at most $`j(N-j)`$. A subset containing just one updated index uses the mean of the bounds for sizes $`j-1,j+1`$ plus at most one. Use the same argument for values divided by $`3\Delta`$. Sweep the functions on the interval of radius $`(L_p+2)\Delta`$ about zero, giving equal weight to a labeling and its complement. On the updating set the masses are affine in the ordered values, hence the pair's combined trace there is unchanged.

Record the sum of sweeps on the entire current bag. Copy the list independently down each branch, performing the next updates at the separator just before recording the child. The bag laws agree on intersections. Glue conditionally as in [the edge-sum argument](gluing.md). Their total separation on a graph edge is at most $`U=NL_p`$ times its length, so the same bound holds globally. We write $`D`$ for the resulting metric averaged over the preparatory randomness.

Two transport estimates are needed. Suppose $`P`$ is on the path from a bag containing $`y`$ to a later separator $`Z`$ containing $`z`$. Reservations through a separator include their traces on it even if released there. There is $`b=b(k)>0`$, taken at most one, such that

* a pair launched at $`P`$ with $`u\ge d(\cdot,P)`$ and retained through $`Z`$ gives $`D(y,z)\ge b\,d(z,P)`$,
* a particle unchanged from $`P`$ through $`Z`$ whose height at $`z`$ differs from every height on $`P`$ by at least $`t\le\Delta`$ with probability at least $`\theta`$ gives $`D(y,z)\ge b\theta t`$.

To verify the size hypothesis in TW Proposition 2.4 and Lemma 5.3, use as layers just the bit at $`y`$, assignments to successive separators through $`Z`$, and the bit at $`z`$. The path is Markov by the conditional gluing, also when traversed upwards. The full testing assignment on $`P`$ already occurs as a layer. Every transition has the marginal of a containing bag. From $`P`$ onwards the reserved sweeps are common submeasures of these transitions, because no update of those particles takes place inside the segment. No whole large bag is a layer. For clarity, attach the common suffix to the prefix sampled conditionally on the assignment on $`P`$. The path masses respect all transition capacities. Their disagreeing endpoint mass is at least the sum, over assignments on $`P`$, of the smaller suffix mass for the two possible final bits. TW Lemmas 2.5–2.6 bound this uncertainty below by the indicated gap or launch distance. Splitting the two disagreement directions and applying the [symmetric Markov flow bound](audit.md) at width $`2^k`$ gives the estimates. Average after applying this argument to each fixed list history.

## 2. Reservations

Use TW Sections 5–6 with the following choices. Let $`n=2k^2+2`$, $`q=n+1`$, and take

```math
K=2+(U+1)/b,\qquad J=10(K+1),\qquad H=10^5 J,\qquad \eta=1/(20H).
```

Launch a permanent pair at the root bag. At each separator propose a fresh pair and append it to the ordered list of retained launches. If there are now $`n+1`$ entries, evict the oldest unprotected non-root entry, possibly the proposal. For each ordered pair of distinct points $`p,q'`$ in this separator let $`l=d(p,q')`$. Protect the entry immediately after a drop from above to at most either $`l/100`$ or $`Jl`$ in the list of distances from $`p`$ to successive launch sets. The list is nonincreasing by separation. At most $`2k(k-1)`$ entries are protected, so the rule is feasible and independent of all perturbations.

For a launch set $`A`$ set $`h=d(\cdot,A)`$ and $`u=\xi h+v`$ as in TW Lemma 5.1. That lemma uses only padding and the Lipschitz bound on $`h`$. Here $`\xi`$ is uniform on $`[1,2]`$ and $`v`$ is a sum of disjoint nonnegative 1-Lipschitz bumps with independent uniform multipliers on $`[0,1]`$, independent of $`\xi`$. We have $`0\le v\le\eta h/2`$. At each fixed $`x`$ with $`D_*=h(x)>0`$, with probability at least $`\rho>0`$ over the supports, a selected bump has amplitude at least $`a\eta D_*`$ there and support within distance $`4\eta D_*`$ of $`x`$, for uniform $`a>0`$. This follows by using a random logarithmic band of $`h`$ and padding at a dyadic scale comparable to $`\eta h`$, exactly as in that lemma. The average $`f`$ for the launch is fixed before the fresh randomness.

## 3. A finite gap argument

For a pair $`x,y`$ choose endpoint bags and their least common ancestor $`B`$. If both distances to $`B`$ are at most $`\epsilon d(x,y)`$ then nearest points in $`B`$ give

```math
D_B(x,y)\ge [c(1-2\epsilon)-2C\epsilon]d(x,y).
```

Choose $`\epsilon>0`$ making the bracket positive. Otherwise take $`x`$ farther than this threshold. From $`B`$ toward its endpoint bag take the first separator $`S`$. It lies on the path from the chosen bag of $`y`$, and $`d(x,S)\ge d(x,B)`$. Measure lengths, particle heights and cut masses in units of $`d(x,S)`$. Thus $`\Delta\ge1`$. Write $`\delta_P=d(x,P)`$ for the separators starting at $`S`$. These numbers start at one and are nonincreasing. Append the singleton $`\{x\}`$ as a final child if necessary, with a copy of the terminal list, no update and distance zero.

We give a uniform positive lower bound for $`D(y,x)`$ in these units. Take $`0<r<1/4`$ sufficiently small as specified below. Suppose $`D(y,x)\le r^{n+2}`$. Immediately before processing $`S`$ there are at most $`n`$ old entries including the root. For each record the distance $`\delta`$ of its terminal separator, including the eviction test itself or the final singleton for surviving entries. Of the $`n+1`$ disjoint intervals $`[r^{i+1},r^i)`$, $`0\le i\le n`$, one contains no such distance. Put $`m=r^i`$ for that interval. Take the youngest old entry $`A`$ terminating at $`Z`$ with $`\delta_Z\lt rm`$. The root guarantees existence. For a nearest point $`z\in Z`$,

```math
D(y,z)\le (1+U)rm,\qquad d(x,z)\lt rm .
```

All younger old entries terminate at distance at least $`m`$. Write $`D_*=d(x,A)\ge1`$. Test the reserved particle $`F=f+\xi h+v`$ of $`A`$.

**First, $`D_*>H`$.** Otherwise the selected bump at $`x`$ misses $`S`$. Given the favorable supports and all other randomness at launch, each point of $`S`$ has probability at most $`2t/(a\eta)`$ of a height within $`t`$ of $`F(x)`$, by the uniform multiplier. Thus for a fixed sufficiently small $`t>0`$ there is a simultaneous gap with probability at least $`\rho/2`$.

**Second, at every separator $`P`$ from $`S`$ with $`\delta=\delta_P\ge\sqrt r\,m`$, a nearest point $`p`$ to $`x`$ has a companion $`q'\in P`$ satisfying**

```math
\delta/4\le l=d(p,q')\le10D_*.
```

Otherwise all points of $`P`$ are near $`p`$ (distance less than $`\delta/4`$) or far (greater than $`10D_*`$). A shortest path from $`A`$ to $`x`$ meets $`P`$ at a near point $`w`$, since $`d(p,w)\le1+D_*`$. For each near $`s`$, $`h(x)-h(s)\ge d(x,w)-d(w,s)>\delta/2`$. Varying $`\xi`$ excludes a gap of size $`t\delta`$ with probability at most $`4t`$ per near point. Each far point misses the selected bump at $`x`$, giving bad probability at most $`2t/(a\eta)`$ there. These bounds condition on the favorable supports and integrate one coefficient at a time. Independence of bad events is unnecessary.

In both tests take the same $`0\lt t\lt1/4`$ with $`k(4t+2t/(a\eta))\lt1/2`$. The gap at $`x`$ would be at least $`t\delta`$ with probability $`\rho/2`$ or more, using $`\delta=1`$ in the first test. The gap at $`z`$ is at least half as large if $`L_p\sqrt r\lt t/2`$. The transport estimate contradicts the upper bound for $`D(y,z)`$ if $`(1+U)\sqrt r\lt b\rho t/4`$. This proves both assertions.

**Finally the successor cannot be evicted.** At any such test $`P`$, if the immediate successor $`A'`$ of $`A`$ was launched at or below $`S`$, then

```math
d(p,A')\le\min(K\delta,2),\qquad d(p,A)\ge D_*-1 .
```

Indeed $`b d(p,A')\le D(y,p)\le r^{n+2}+U\delta`$ by the launch test (or the distance is zero for a proposal), and $`d(x,A')\le1`$. For $`l\le300`$ the threshold $`Jl`$ lies between the two distances by the companion bounds. For $`l>300`$ use $`l/100`$. Thus the successor is protected.

If no younger old entry exists, the proposal at $`S`$ is this protected successor. Otherwise consider the last eviction of a younger old entry. It occurs at distance at least $`m`$, and the new proposal is retained because just one entry is evicted. In either case there is now an immediate successor launched at or below $`S`$ at distance at least $`m`$. It stays the immediate successor through every test with $`\delta\ge\sqrt r\,m`$. At its terminal separator take a point $`p'`$ nearest $`x`$. The launch test gives

```math
b(1-\sqrt r)m\le D(y,p')\le r^{n+2}+U\sqrt r\,m .
```

This is impossible for $`(1+U)\sqrt r\lt b/2`$. All smallness requirements on $`r`$ involve fixed constants only. Undoing the normalization proves the lower bound for $`D_B+D`$ and completes the reduction.
