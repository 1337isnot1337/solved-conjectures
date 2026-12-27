# A planar estimate with two kinds of boundary

OpenAI Codex and Cinna Davis

The total-length estimate here improves the pants bound obtained by applying a single tree construction to the cut surface. On a closed orientable hyperbolic surface of genus $`g\ge 2`$ we obtain a pants decomposition of total length

```math
O\big(g^{3/2}\sqrt{\log g}\big).
```

Compare [Parlier, Theorem 1.1](https://arxiv.org/pdf/2611.12473v1#page=2), with exponent $`3/2`$ on the logarithm. We use the [metric selection and graph construction](https://github.com/1337isnot1337/solved-conjectures/blob/9518a7d53b46aff7955cd9ed58be7101f5fdfd42/research/guth-level-components/CUT.md) with a different choice of interval count. The improvement is for the sum of lengths. The maximum cuff length and Guth’s level-component question remain open.

## 1. Planar estimate

Let $`S`$ be a compact Riemannian sphere with $`b\ge 3`$ open disks removed. Suppose the boundary circles can be joined into a connected graph by adding finitely many piecewise smooth arcs of total length $`M`$. Color some circles blue and the others red. Write $`P`$ for the sum of the red lengths and put

```math
A=\operatorname{area}(S)+\sum_{\text{blue }i} l_i^2,
```

where $`l_i`$ is a boundary length.

**Planar lemma.** A pants decomposition exists with sum of interior cuff lengths at most

```math
C\left(\sqrt{b A}+(P+M)\log(2+b)\right).
```

All constants are absolute. Boundary curves can be piecewise smooth with ordinary corners. We use disjoint representatives and can make arbitrarily small perturbations in the interior.

The point of having two colors is that a few very large circles need not enter the square sum. They may be visited by many successive separators. We account for their inherited lengths separately from the lengths newly introduced at those visits.

## 2. A separator with collapsed circles

In any current sphere with holes, call its still blue holes the marked ones and denote their number by $`k`$. All other circles, including boundaries made during the construction, are called free here. Let $`A_*`$ be its area plus the sum of squared marked lengths. For $`k\ge 4`$ there is a separator of length at most $`C\sqrt{A_*}`$ leaving between $`k/4`$ and $`3k/4`$ marked holes on either side, under the following conventions.

Collapse each free circle to its own point. The separator is a simple closed curve in the resulting sphere with marked disks removed, away from the marked boundaries. It can pass through free points, at most once each. Away from those points it consists of finitely many simple piecewise smooth arcs in the original surface. At a visited free point it enters and leaves at distinct points of the original circle, transversely. Only the lengths of the arcs count.

Here is the metric argument, in the spirit of the short separating curve method of [Papasoglu](https://ora.ox.ac.uk/objects/uuid%3Ae9da99ec-a09a-437a-8a1a-35d9a98f52ae/files/mf9a5ee812fffde3c8069542ba020e16f#page=2) and [Balacheff and Parlier](https://arxiv.org/abs/0911.5149). Choose such a balanced Jordan curve $`J`$ of length $`p`$ within $`\epsilon`$ of the infimum. The class is nonempty by drawing a loop around any prescribed half of the marked disks. Cap the marked holes with round hemispheres of the corresponding circumferences. Each cap has area $`l_i^2/(2\pi)`$, and travel through it between boundary points cannot beat the shorter boundary arc.

Take the closed disk $`D`$ on the side of $`J`$ containing at least half the marks. Measure paths there using ordinary length on the surface and the caps, with free passage through each collapsed point. For two points $`x,y`$ of $`J`$, let $`d_J(x,y)`$ be the shorter boundary length. If a simple arc joins them through the open disk, missing the marked caps, its length is at least $`d_J(x,y)-\epsilon`$. Indeed one of the resulting disks contains at least $`k/4`$ marks, and its complement contains the whole opposite side of the original curve. Its boundary is an admissible competitor. The arc can use interior free points. At an end on a free point its attachment can be displaced arbitrarily little to be distinct from the branch it joins.

For clarity, the intrinsic distance in $`D`$ consequently satisfies

```math
d_D(x,y)\ \ge\ d_J(x,y)-(b_*+1)\epsilon,
```

where $`b_*`$ is the current total number of boundary circles. To see this, take the infimum over finite piecewise smooth paths with zero-cost jumps on the collapsed circles. On a free point belonging to $`J`$ the relevant circle portion is the interval on the chosen side. One may work in the disk with those points opened into boundary intervals and with interior free points opened into holes. A repeated visit to any one collapsed point can be erased between the first and last visit. Split the path at the visited boundary free points. There are at most $`b_*+1`$ pieces. On each piece replace passages through hemispheres by shorter boundary arcs and move the path slightly off the marked circles and the ordinary boundary into the interior, except at its ends. These operations cost arbitrarily little extra. One can first use polygonal paths in smooth charts transverse to the finitely many cap rims, keeping prescribed jumps, so that there are only finitely many passages. Keep the paths off the opened free intervals except at prescribed visits, make transverse intersections generic and erase loops. This gives the preceding simple-arc estimate on each piece. Summation uses the triangle inequality for $`d_J`$.

Divide $`J`$ into four successive equal lengths, choosing corners away from the free points. Opposite sides are at least $`a=\max(0,p/4-(b_*+1)\epsilon)`$ apart in $`D`$. Map the disk to $`[0,a]^2`$ using the distances to the first two sides, truncated at $`a`$. This map is continuous even at the collapsed points, since distance to a nearby opened boundary tends to zero there. Its boundary runs along the four sides of the square with the corners in order, so the image covers the square. Each coordinate is locally 1-Lipschitz in the smooth pieces. Thus the absolute Jacobian is at most one almost everywhere, and the seams, boundary and finitely many collapsed points have images of area zero. The area formula gives $`a^2\le A_*`$. Letting $`\epsilon`$ tend to zero bounds the infimum by $`4\sqrt{A_*}`$. An arbitrarily close admissible competitor suffices.

## 3. Splitting the surface

Stop a branch as soon as it has at most three marked holes. Otherwise use §2. If its separator visits no free point, cut along it. If it visits $`r\ge 1`$ free points, put back the corresponding circles. The arcs of the separator and the $`r`$ circles have a thin connected neighborhood with those $`r`$ holes and two further boundary circles. This follows also by opening each visited point of the Jordan curve into a disk, with one interval of its rim on either side. The remaining two connected pieces have one new boundary each. Cut along the two new circles and continue in the two pieces. Their marked counts have the balance from §2. Each old free circle not visited goes to just one child.

In either case the total length of the new cuts is at most the sum of the visited lengths plus $`C\sqrt{A_*}`$. A new circle on a given side uses the intervals on that side of all visited circles and one copy of the separator arcs. Take neighborhoods sufficiently thin to absorb the error into the displayed order of magnitude. When there were no visits, the cut has a copy on each child. The added lengths in the two children, beyond the redistributed visited lengths, are therefore bounded in total by $`C\sqrt{A_*}`$.

For $`r\ge 1`$ the central piece also needs a pants decomposition. Omit one of the cyclic joining arcs, leaving the visited circles joined in a chain. Order those circles along the chain. In a full ordered binary tree on these $`r`$ leaves each internal node encloses its consecutive block by the outer boundary of a small neighborhood of the corresponding subchain. This includes the root, separating all the visited circles from the two new exits when $`r\ge 2`$. The curves can be chosen nested by working outward. There are $`r-1`$ of them and they cut the central piece into pants. For $`r=1`$ this piece already is a pair of pants.

A block costs at most the sum of its circle lengths and twice the total length of its joining arcs, up to arbitrarily small error. Thus a circle is charged at most its depth times, and each arc at most the maximum depth times, with a factor of two for arcs. The choice of tree will matter.

## 4. Keeping track of lengths

We use two nonnegative numbers on each free circle whose sum bounds its length. Initially only the red circles are free and their original lengths have the first label. Call this part red mass. All other charges carry the second label.

When a separator visits circles, divide both labels of each between the children in the proportions of the two rim intervals on the original circle. Pool the portions going to each side on that side’s new boundary. The new arc copies and the small parallel-copy errors require only a new second-label charge of total size at most $`C\sqrt{A_v}`$, where $`v`$ denotes this step and $`A_v`$ its value of $`A_*`$. If the separator visits no free circle just create two second-label charges for its copies. Thus red mass is conserved, and all second-label mass starts at specific steps. A label can always overestimate the length it covers. No identification of pointwise length densities at the next step is needed.

### Red mass

At a step visiting $`r>0`$ circles let their red masses be $`p_i`$ of sum $`p`$. There is an ordered tree as in §3 with leaf depths bounded by $`C\log(2+r)`$ and, whenever $`p_i>0`$, also by $`C(1+\log(p/p_i))`$. For $`p>0`$ use weights

```math
u_i=\frac{1}{2r}+\frac{p_i}{2p}.
```

For $`p=0`$ use equal weights. Partition a unit interval consecutively in these lengths. Inside each interval choose a dyadic subinterval of length at least $`u_i/4`$ by taking the largest dyadic mesh at most $`u_i/2`$. The paths to these disjoint dyadic intervals in the binary subdivision tree, with unary nodes suppressed, give the required tree.

Including the two new cuts, the charge to red mass at this step is at most a constant times

```math
p+\sum_{i:p_i>0}p_i\log(p/p_i).
```

Let $`F(x)=x\log x`$, with $`F(0)=0`$. If $`p',p''`$ are the two pooled red masses, then $`p'+p''=p`$ and

```math
\sum_{i:p_i>0}p_i\log(p/p_i)
=F(p)-\sum_iF(p_i)
\le F(p')+F(p'')-\sum_iF(p_i)+p\log 2.
```

Sum this inequality over the entire recursion. Untouched labels pass to one child unchanged. All intermediate potentials cancel. The final potential is at most $`F(P)`$, and the initial one is at least $`F(P)-P\log b`$ by convexity. At each depth total red mass is $`P`$, and there are $`O(\log(2+b))`$ depths. This proves a total red charge at the splitting steps of $`O(P\log(2+b))`$.

### Terminal pieces

At a leaf, the old joining graph restricted to the piece, together with its boundary, is connected. Indeed at any split the graph in the parent touches marked holes on both sides. Every connected portion left in one child must meet the single new boundary of that child, since the graph was connected. Adding that boundary connects them all. Work in general position, with cuts transverse to the graph away from common boundary intervals. The graph at each step consists of the current boundary and surviving parts of the original interior arcs. Its total interior length over the disjoint leaves is at most $`M`$.

Use the planar tree construction of [§3 of the cut-system argument](https://github.com/1337isnot1337/solved-conjectures/blob/9518a7d53b46aff7955cd9ed58be7101f5fdfd42/research/guth-level-components/CUT.md#3-completing-the-planar-part) on each leaf. For $`a`$ holes its cost is at most a constant times the boundary and interior graph lengths times $`\log(2+a)`$. Disks or annuli require no cuts. The total number of terminal holes is $`O(b)`$, since each split creates just two new boundary copies and the tree has at most $`b`$ leaves. Thus the interior graph and terminal red charges sum to $`O((M+P)\log(2+b))`$. The blue length charge is at most $`C\sqrt{bA}`$ by Cauchy–Schwarz. Indeed each leaf has at most three blue circles, and over the leaves $`\sum\log^2(2+a)\le C b`$.

### Newly created lengths

Let $`r_v`$ be the number of visited free circles at an internal node and at a leaf let it be the total number of holes there. We have

```math
\sum_v (1+r_v)\le C b.
```

Every visited free circle disappears at its visit. Untouched circles are passed on only once. The initial circles and the two new circles per internal node pay for all visits and for all terminal circles.

Put $`R_v=\sum_{u\text{ in the subtree of }v}(1+r_u)`$ and let $`k_v`$ be the marked count. A new charge of size at most $`C\sqrt{A_v}`$ arising at an internal node pays at most

```math
C\sqrt{A_v}\,(1+\log k_v)\log(2+R_v)
```

in total. At its creation this covers the new cuts and the arc contribution in the central ordered tree. Later each share can be charged at most $`C\log(2+r_u)`$ times at node $`u`$, by the maximum depth in that tree or the leaf bound. At any descendant depth the shares still sum to at most the original charge. The depth below $`v`$ is at most $`C(1+\log k_v)`$ by balance. This proves the estimate even when charges from different ancestors have been combined.

Group internal nodes by $`K\le k_v<2K`$ for powers of two $`K\ge 4`$. A chain meets a group at most three times since each child retains at most three quarters of the marks. Incomparable subregions have disjoint area and marked sets. Consequently in this group

```math
\#\{v\}\le 3b/K,\qquad
\sum_v A_v\le 3A,\qquad
\sum_v R_v\le C b.
```

For the last estimate, each descendant contributes to at most three ancestors of the group. The inequality $`\log^2(2+x)\le C(1+\log K)^2(1+x/K)`$ for $`x\ge0`$ now gives

```math
\sum_v\log^2(2+R_v)\le C(b/K)(1+\log K)^2.
```

By Cauchy–Schwarz the charges originating in this group cost at most

```math
C\sqrt{bA}\,\frac{(1+\log K)^2}{\sqrt K}.
```

This is summable over dyadic $`K`$. Combining the three accounts proves the planar lemma. Any peripheral or parallel curves are omitted at the end. In terms of the decomposition tree this suppresses annuli and prunes disks, leaving the trivalent decomposition of the original sphere with holes.

## 5. Hyperbolic surfaces

Take the compact pieces and cellular graphs from [§4 of the cut-system proof](https://github.com/1337isnot1337/solved-conjectures/blob/9518a7d53b46aff7955cd9ed58be7101f5fdfd42/research/guth-level-components/CUT.md#4-getting-a-graph-of-linear-length-in-the-hyperbolic-surface). For clarity consider a closed input of genus $`g\ge2`$. Over the pieces the total graph length, area, genus and number of boundary circles are all $`O(g)`$. The boundary lengths are uniformly bounded.

On one piece let $`q`$ be the genus and $`M`$ its graph length. For $`q>0`$ run the cut-system construction of §2 of that proof with the following value of the interval count at remaining genus $`h`$:

```math
L=\log(2+g),\qquad
z_h=q^{1/6}h^{1/3}/\sqrt L,\qquad
k=\max(1,\lfloor z_h\rfloor).
```

Color both copies of an alternating-pair cut blue, both copies of each cut in the mutually nonalternating case red, and all original boundaries blue. If $`q=0`$ skip the construction and use just the original blue boundaries.

For a step with an alternating pair, the cut has length at most the sum of the two arc lengths plus $`C M/k`$, up to arbitrarily small errors. Since $`1/k\le 2/z_h`$, the sum of squared lengths of these cuts is at most

```math
C M^2\left(1+L q^{-1/3}\sum_{h=1}^q h^{-2/3}\right)
\le C' M^2 L.
```

Here each genus is visited at most once and the arc lengths themselves sum to at most $`M`$. For a nonalternating step reducing the genus by $`d`$ we have $`d\ge 2h/k`$. This case is impossible for $`k=1`$ since $`2h`$ mutually nonalternating bands would force negative remaining genus. Hence $`k\le z_h`$ in this case. The total cost of this step is at most $`C M`$, so the sum over these steps is at most

```math
C M\,\frac{q^{1/6}}{\sqrt L}
\sum_{\text{nonalternating steps}}d\,h^{-2/3}
\le C' M\sqrt{q/L}.
```

The last sum is at most $`\int_0^q x^{-2/3}\,dx`$. The same bounds hold with constants doubled for the two copies on the cut surface. All parallel-copy errors can be made arbitrarily small for fixed input.

Apply the planar lemma to the connected planar surface obtained from the piece. Its boundary circles can be joined with interior graph length at most $`M`$, by restricting the original graph as in §3 of the cut-system proof. For the planar surfaces indexed by $`i`$, denote by $`b_i,A_i,P_i`$ the quantities in §1, and by $`M_i`$ the original graph lengths. We have

```math
\sum_i b_i=O(g),\qquad
\sum_i A_i\le C\big(g+L\sum_i M_i^2\big)=O(g^2 L),
\qquad
\sum_i P_i\le C\sum_i M_i\sqrt{g/L}=O(g^{3/2}/\sqrt L).
```

Thus $`\sum_i\sqrt{b_i A_i}\le Cg^{3/2}\sqrt L`$ by Cauchy–Schwarz, and the other terms in the planar estimate cost at most $`C(g+g^{3/2}/\sqrt L)L`$. The cuts themselves cost no more than the total red and blue lengths, with the blue sum bounded by $`\sum_i\sqrt{b_i A_i}`$. The short geodesics at the removed collars add $`O(g)`$. Tightening the curves gives the asserted total bound.

The same argument replaces $`g`$ in the global estimate and the logarithm by $`2g-2+s`$ for a complete orientable finite-area surface of genus $`g`$ with $`s`$ cusps, no boundary, and negative Euler characteristic. Indeed all four aggregate size bounds used at the start of this section are then linear in $`2g-2+s`$ and each local genus is at most this quantity.
