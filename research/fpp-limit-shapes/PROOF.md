# Which planar bodies occur in i.i.d. first-passage percolation?

**Earlier answer.** [Wentao Li and ChatGPT](https://github.com/VictorLiwentao/fpp-limit-shapes/blob/912139b0eec60475cbcad86ec3563b0e3517da30/fpp-shapes.pdf) gave a radial criterion for the same planar shapes on 11 December 2026, before [this project’s 14 December proof](https://github.com/1337isnot1337/solved-conjectures/pull/2474). Both constructions associate finite laws with the listed polygons. Li and ChatGPT bound the Hausdorff error for polar bodies. Our support tests give relative inner and outer bounds for the original shapes in each fixed class $`K_j`$.

## A characterization by rational inequalities

Write $`s_B(u)=\max_{x\in B} u\cdot x`$ for the support function of a nonempty compact convex set in the plane. For each pair of integers $`j\ge 3`$, $`r\ge 1`$, the algorithm below produces a **finite nonempty list of rational polygons** $`\mathcal P_{j,r}`$. Its inputs are just the two integers. Put $`\delta=2^{-r}`$ and $`U_r=\{u\in\mathbb Z^2:0\lt\lVert u\rVert_\infty\le r\}`$.

**Theorem.** The exact class of limit shapes in [Auffinger, Damron and Hanson, (2.12)](https://arxiv.org/pdf/1511.03262v2#page=21) for the planar i.i.d. model below consists of the sets $`B`$ satisfying

```math
\exists j\ge3\quad \forall r\ge1\quad
\exists P\in\mathcal P_{j,r}\quad
\forall u\in U_r:\qquad
(1-\delta)s_B(u)\le s_P(u)\le(1+\delta)s_B(u).
```

Thus at each level the allowed vectors of support values form an explicit finite union of closed rational boxes. The same polygon must work for every direction at that level. Both the polygon and the number of directions can change with the level. The integer $`j`$ must stay fixed.

The construction uses only finite graphs, integers and rational arithmetic. It needs no oracle for a time constant, rate of convergence in a shape theorem or unknown edge distribution. It gives an infinite criterion, with no claim of a practical running time or finite decision procedure. The empty set is excluded.

### A stronger approximation statement

Take undirected nearest-neighbor edges of $`\mathbb Z^2`$ with independent weights of the same Borel law $`\nu`$ on $`[0,\infty)`$. Let $`Y`$ be the minimum of four independent weights. The hypotheses are $`\nu(\{0\})\lt 1/2`$ and $`\mathbb E_\nu Y^2\lt\infty`$. Split this domain into nested classes

```math
K_j=\left\{\nu:\ \nu([0,1/j))\le \tfrac12-1/j,\quad
\mathbb E_\nu Y^2\le j\right\}.
```

They exhaust the domain by continuity of measure from above. Each is weakly compact. Indeed $`\nu((t,\infty))^4\le j/t^2`$ for $`t>0`$ gives tightness, and the conditions are closed by the open-set inequality for weak limits and lower semicontinuity of the nonnegative moment under convergence of product laws. The half-open interval here is open in the weight space.

Denote the time norm by $`\mu_\nu`$ and its unit ball by $`B_\nu`$. We prove that for **every** $`\nu\in K_j`$ some listed $`P`$ satisfies

```math
(1-\delta)B_\nu\subseteq P\subseteq(1+\delta)B_\nu,
\tag{1}
```

and conversely **every** listed polygon satisfies (1) for an explicitly recorded finitely supported rational law in $`K_j`$. This second guarantee rules out spurious polygons. We will also prove continuity on $`K_j`$. Consequently the lists approximate the entire compact family in both directions with certified relative error.

### Classical inputs

Write $`T(x,y)`$ for the infimum of sums of weights over finite paths. We use the square-lattice bond threshold $`1/2`$, the time-constant theorem and the Cox–Durrett shape theorem. In the notation of [the survey, Theorems 2.5, 2.6 and 2.16 and (2.4)](https://arxiv.org/pdf/1511.03262v2#page=11), the hypotheses above give a norm, almost sure directional convergence and

```math
\mu_\nu(v)=\inf_{n\ge1}\mathbb E_\nu T(0,nv)/n
\quad (v\in\mathbb Z^2).
```

They give $`T(0,x)-\mu_\nu(x)=o(\lVert x\rVert_\infty)`$ almost surely, uniformly as lattice points escape to infinity. This follows by applying both inclusions of the shape theorem at times just above and below the norm of the point. We need no quantitative version.

## 1. A finite lower certificate

Consider any centrally symmetric rational polygon $`P=-P`$ with zero in its interior. Let $`h`$ be its gauge (the norm with unit ball $`P`$). Compute positive rational $`a,b`$ such that

```math
a\lVert x\rVert_\infty\le h(x)\le b\lVert x\rVert_\infty .
```

One may use the reciprocal of the largest sup norm of a vertex for $`a`$ and the largest gauge of a corner of the unit square for $`b`$. Choose the least integer $`M\ge2`$ with $`b\le\delta aM/8`$. Set

```math
D=(2M+1)^2,\qquad
\alpha=\delta a/(4b),\qquad
p_0=(4D)^{-\lceil D/\alpha\rceil}.
```

At integer scale $`L\ge1`$ partition the lattice into tiles $`Q_z=Lz+[0,L)^2`$ indexed by $`z\in\mathbb Z^2`$, always taking lattice points. Give tile $`z`$ the box $`A_z=Lz+[-ML,ML]^2`$. Call the tile bad if there is a path inside the box from some $`x\in Q_z`$ to some boundary vertex $`y\in Q_w`$ with cost at most

```math
(1-\delta/2)h(L(w-z)).
```

Here the boundary has sup distance exactly $`ML`$ from the center, so $`\lVert w-z\rVert_\infty=M`$, even on the negative faces. This event is decreasing in the weights and closed in finitely many coordinates. It suffices to test simple paths since costs are nonnegative.

**Lower test.** If $`\Pr_\nu(Q_0\text{ bad})\lt p_0`$ for one $`L`$, then $`\mu_\nu\ge (1-\delta)h`$ everywhere.

To prove this, consider sequences of $`k`$ steps from index zero, of sup length $`M`$ each, with all indices distinct. There are at most $`D^k`$ choices. Color the indices by their two residues modulo $`2M+1`$. Boxes of distinct indices of the same color are disjoint. If at least $`\alpha k`$ of the departure indices are bad, at least $`\alpha k/D`$ of them have one color. For a fixed sequence we can choose the color and subset in at most $`D2^k`$ ways and use independence within that subset. Thus the probability of any such sequence with so many bad departures is at most

```math
D(2D p_0^{\alpha/D})^k\le D\,2^{-k}.
```

Almost surely, by Borel–Cantelli, every sufficiently long such sequence has fewer than $`\alpha k`$ bad departures.

Take any path from zero to $`x`$. Starting in tile zero, stop when it first hits the boundary of that tile's box, record the tile containing the hit, and continue by this rule until the remaining path never hits the current boundary. The endpoint is within $`ML`$ of the last center. Erase loops of the **index sequence** by deleting the steps between equal indices until all indices are distinct. The two endpoint indices persist. Each retained step still corresponds to a segment of the original traversal, disjoint in step indices from all other retained segments, starting somewhere in its departure tile and ending at the indicated boundary. In particular its cost is available, even though these retained segments need not concatenate spatially.

If $`k`$ steps remain, then $`\lVert x\rVert_\infty\le(k+1)ML`$. Write $`S`$ for the sum of the $`h`$-lengths of their center displacements. For all sufficiently distant $`x`$, simultaneously over paths, $`S\ge kaML`$ and the bad steps contribute at most $`\alpha kbML\le \delta S/4`$. The path cost is therefore at least

```math
(1-\delta/2)(1-\delta/4)S
\ \ge\ (1-\delta)\big(h(x)-bML\big).
```

Taking infima and directional limits proves the lower test.

**Availability.** If $`\mu_\nu\ge(1-\delta/8)h`$, the bad probability tends to zero as $`L`$ tends to infinity. Indeed, for each fixed $`M`$,

```math
\max_{x,y\in A_0}|T(x,y)-\mu_\nu(y-x)|/L
\ \longrightarrow\ 0\quad\text{in probability}.
```

For detail, take a mesh of spacing at most $`\eta L`$ in the box, rounded to lattice points, with a bounded number of anchors for fixed $`\eta>0`$. From any one anchor the maximum error to points of the box is $`o(L)`$ in probability by translation invariance and the one-origin shape theorem on the ball of radius $`2ML`$. The finitely many points at bounded distance in that theorem contribute $`o(L)`$ too. A union bound gives this for all anchors. Replacing $`x`$ by a nearby anchor $`z`$ adds at most $`T(x,z)+\mu_\nu(x-z)`$ to the error, bounded by $`O_\nu(\eta L+1)+o(L)`$ in probability. Now let $`\eta`$ decrease to zero.

For the endpoints in the bad event, the difference between the true displacement and the center displacement has sup norm at most $`L`$. Hence

```math
\mu_\nu(y-x)\ge (1-\delta/8)\big(h(L(w-z))-bL\big)
\ge (1-\delta/8)^2 h(L(w-z)).
```

This exceeds the test threshold by at least $`\delta aML/4`$. The uniform estimate proves availability, since restricting paths to a box can only increase their cost.

## 2. A finite upper certificate

For each vertex $`v`$ of $`P`$, take a positive integer $`n`$ clearing its denominators, a finite lattice square $`H`$ containing four edge-disjoint paths from zero to $`nv`$, and a positive integer cap $`A`$. Such paths always exist. After reflection and coordinate interchange, write the target as $`(s,t)`$ with $`s>0`$ and $`t\ge0`$. For $`t>0`$ use the two boundary paths around the rectangle between opposite corners. Route a third path via $`(-1,0),(-1,t+1),(s,t+1)`$, and a fourth via $`(0,-1),(s+1,-1),(s+1,t)`$, using straight segments. For $`t=0`$ use the segment, detours via rows $`1,-1`$, and an outside path via $`(-1,0),(-1,2),(s+1,2),(s+1,0)`$.

Let $`m`$ be the number of edges in $`H`$ and $`T_H`$ its internal passage time between these endpoints. If $`T_H>u`$, each of the four paths has some weight greater than $`u/m`$. By independence between the paths and a union bound on each,

```math
\Pr_\nu(T_H>u)\le m^4\Pr_\nu(Y>u/m),\qquad
\mathbb E_\nu T_H^2\le m^6 j.
```

Thus $`\mathbb E_\nu T_H\le\mathbb E_\nu\min(T_H,A)+m^6 j/A`$ for every $`\nu\in K_j`$. This does not require a finite first moment of an individual edge.

**Upper test.** Require, for each vertex with its own witnesses,

```math
\mathbb E_\nu\min(T_H,A)+m^6 j/A\lt n(1+\delta).
\tag{2}
```

Then $`\mu_\nu(v)\le\mathbb E_\nu T_H/n\lt 1+\delta`$, so by convexity $`\mu_\nu\le(1+\delta)h`$. If $`\mu_\nu\le(1+\delta/8)h`$, witnesses exist. First take $`n`$ large along multiples of a denominator, by directional convergence in mean. Then enlarge the square, using decreasing convergence of internal times to unrestricted time, dominated by the integrable time in the first square with the four paths. Finally take $`A`$ large.

### Continuity, including atoms

For every given norm $`\mu_\nu`$ choose a rational symmetric polygon with gauge $`h`$ such that

```math
(1-\delta/8)h\le\mu_\nu\le(1+\delta/8)h.
```

For example, take convex hulls of increasingly fine symmetric finite nets of rational interior points in its unit ball. Uniform approximation of support functions gives multiplicative approximation because the ball contains a neighborhood of zero.

The two tests now have fixed finite witnesses. The lower test persists in a weak neighborhood since its event is closed and the probability bound is strict. The upper test persists since a capped shortest-path cost on a fixed graph is bounded continuous. All neighborhoods here are relative to $`K_j`$. Hence throughout some neighborhood

```math
(1-\delta)h\le\mu\le(1+\delta)h.
\tag{3}
```

As $`\delta`$ can be arbitrarily small this proves continuity of the norms uniformly on the unit square, and of the unit balls in Hausdorff distance. This also explains why possible atoms on the threshold in the bad event cause no problem.

## 3. Generating the rational lists

Run stages $`N=2j,4j,6j,\ldots`$. At a stage enumerate all probability vectors $`q`$ on

```math
\{0,1/N,2/N,\ldots,N\}
```

with masses multiples of $`N^{-4}`$ satisfying the two inequalities of $`K_j`$. These are finite rational checks, including the fourfold moment sum. The list contains the point mass at one.

For each such $`q`$, search for a polygon and witnesses passing the lower test under $`q`$, and the upper test under $`q`$ with (2) strengthened to

```math
\mathbb E_q\min(T_H,A)+m^6 j/A + m/N+Am/N^2\lt n(1+\delta),
\qquad A\le N .
\tag{4}
```

At this stage allow polygon vertices with absolute numerators and positive denominators at most $`N`$, and bound $`L,n,A`$ and the radii of the squares (centered at zero) by $`N`$. One can enumerate convex hulls of subsets of the finite rational grid of candidate vertices, retaining only admissible polygons. For each, $`M,D,p_0`$ are prescribed by Section 1. All tests use finite sums over assignments of weights to edges with probabilities given by products of the masses. If every $`q`$ succeeds, stop and return one successful polygon per $`q`$, recording that vector. Otherwise advance to the next stage.

**Termination.** If failures occurred at arbitrarily large stages, take one failed vector from each of a sequence of such stages and pass to a weakly convergent subsequence in $`K_j`$. For the limit law choose the fixed polygon and witnesses from the continuity argument. They are eventually in the search. The lower test persists and the upper tests have strict slack at the limit, while the extra terms of (4) vanish for fixed witnesses. This contradicts failure. No uncomputed bound on a stage is used by the algorithm.

**Coverage.** For any $`\nu\in K_j`$ at the successful stage, round a weight down to the grid, clipping at $`N`$. Then round the cumulative probabilities at grid sites **up** to multiples of $`N^{-4}`$. This gives a stochastically smaller grid law $`q`$. Its fourfold minimum moment can only decrease. Clipping and rounding weights preserve the event $`t\lt1/j`$ since $`1/j`$ is a grid site. Rounding the corresponding cumulative probability up cannot cross the permitted bound $`1/2-1/j`$, itself a multiple of $`N^{-4}`$. Thus $`q`$ was tested.

The lower test for $`q`$ transfers to $`\nu`$ by monotone coupling. For the upper test, clipping weights at $`N\ge A`$ leaves capped path costs unchanged, and rounding down changes the capped shortest-path cost by at most $`m/N`$ by simplicity of an optimizing path. The total variation cost of rounding the cumulative probabilities is at most $`N^2 N^{-4}`$, since each of the $`N^2`$ interior cuts moves less than $`N^{-4}`$ mass between neighboring sites. On $`m`$ edges the change of capped expectation is therefore at most $`Am/N^2`$. Thus (4) implies (2) for the original law. We have proved (3), equivalently (1), both for the original law and for the recorded grid law.

## 4. Exact realization

If $`B=B_\nu`$ choose $`j`$ with $`\nu\in K_j`$. Inclusion (1) implies all the support tests. Conversely suppose the tests hold for one $`j`$. For each $`r`$ take a witnessing polygon and its recorded law. A subsequence of those laws converges weakly to a member of $`K_j`$. By continuity and (1), the polygons on this subsequence converge to the limit law's shape. Each fixed integer direction eventually belongs to every $`U_r`$, so the tests force the support function of that shape to equal $`s_B`$ in that direction. Homogeneity and continuity extend equality to the plane. Compact convex sets are determined by their support functions. This proves the theorem.

In particular, for a fixed $`j`$ any failure of realizability in that class has a finite obstruction in finitely many rational directions. For any finite set of nonzero integer directions and positive rational coefficients, one can also optimize a positive weighted sum of support values over the class to arbitrary relative accuracy. Compute its minimum and maximum over the finite list. Each extremum lies between $`1-\delta`$ and $`1+\delta`$ times the respective true extremum by the two directions of (1). This is a uniform consequence for all laws in the class.

## 5. A geometric consequence

For example, consider the ratio $`s_B(1,1)/s_B(1,0)`$. On the class with fixed $`j`$ its exact range is a closed interval $`[1,c_j]`$ with a uniformly computable right endpoint. Indeed the lattice symmetries and convexity give the lower bound one by reflecting a point of maximal first coordinate and taking the midpoint. Constant unit edge times give the diamond and attain one. The class $`K_j`$ is convex under mixing of laws, since the second moment constraint is the integral of $`2t\,\nu((t,\infty))^4`$ over positive $`t`$, a convex functional. Hence the continuous ratio has compact connected range.

Let $`d_{j,r}`$ be the largest such ratio among the listed polygons. Applying (1) to numerator and denominator in both directions gives

```math
\frac{1-\delta}{1+\delta}d_{j,r}
\le c_j\le
\frac{1+\delta}{1-\delta}d_{j,r}.
```

The maximum among **all** bodies with the lattice symmetries would be two, attained by a square. This procedure for bounded classes does not decide whether any $`c_j`$ equals two.
