# Ordered contacts with returns in a tree

Research draft for [Erdős #64](https://www.erdosproblems.com/64)
and [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. A partial criterion, without independent review or
formal verification. The main open step is to force the contacts
and simultaneous changes used here. The estimates concern simple
cycles of the ambient graph.

## A tree criterion

Take integers $`0\le x_1\lt\cdots\lt x_m\lt M`$, with $`m\ge1`$.
Assign points $`u_1,\ldots,u_m`$ of a finite metric tree, allowing
any positive edge lengths. Assume

```math
 d(u_i,u_{i+1})\le x_{i+1}-x_i .
```

Define
$`F(i,j)=x_j-x_i+d(u_i,u_j)`$ for $`i\le j`$.
Fix $`0\lt\rho\le1`$, a nonnegative real $C$, an integer
$`H\ge1`$, and any set of eligible powers of two from four through
$M$. Assume the following test for each eligible $D$.

For every pair $I,J$ of blocks of $H$ consecutive indices with
$`\min J-\max I\ge H`$, there are $`i\in I,j\in J`$ such that

```math
 D+C\le F(i,j)\le D+\rho(j-i)
 \quad\Longrightarrow\quad
 \text{a simple cycle of length }D\text{ exists}.
```

The pair and all the required paths may depend on both blocks and
the target. In particular there is no requirement to realize the
tests for different pairs simultaneously.

**Theorem.** With $`A=M/m`$, the number of missing eligible lengths is

```math
 O\big((1+\log(A/\rho))^2+\log(H+C)\big).
```

The constant is absolute. The tree need have neither bounded degree
nor bounded total length. The analogous statement with a window
$`D-\rho(j-i)\le F(i,j)\le D-C`$ also holds.

Compare the
[ordered-coordinate count of eg16](https://github.com/1337isnot1337/solved-conjectures/blob/d72fba2a3687eac2480aabee94fadececed33c28/research/erdos-gyarfas-conjecture/EG16-RETURN-CLASSES.md),
which introduces the flexible block test and gives a sharp leading
constant for a progression in the additive problem. Here the tree
distance need not be a difference of increasing coordinates. We
count both the irregularity of the marks and the excess tree travel
at the same scales.

## Proof

Round $M$ up to a power of two $Z$ with $`M\le Z\lt2M`$. On
$`[0,Z]`$ interpolate the $`u_i`$ at times $`x_i`$ at constant
speed along tree geodesics and extend constantly at the two ends.
The resulting map $f$ has Lipschitz constant at most one. Use
half-open dyadic intervals for counting marks. For each interval
$`I=[a,b)`$ put

```math
 \mu_I=\frac{\#\{i:x_i\in I\}}m,\qquad
 e_I=\frac{d(f(a),f(b))}{b-a}.
```

Thus $`0\le e_I\le1`$. On a dyadic level use the potential

```math
 \Phi=\sum_{\mu_I\gt0}\mu_I
 \left(2\log\frac{Z\mu_I}{|I|}-\log(2-e_I)\right)
```

with natural logs. Refine a positive-mass interval to any finer
dyadic level. Call the smaller intervals children, write $p$ for their
conditional distribution of marks, $U$ for uniform measure on them,
and $`\bar e`$ for the *uniform* mean of the child stretches $`e_j`$.
By the triangle inequality $`\bar e\ge e_I`$. The conditional
increment divided by the parent mass is

```math
 2D_{\rm KL}(p\Vert U)-\sum_j p_j\log(2-e_j)+\log(2-e_I)
 \ \ge\ D_{\rm KL}(p\Vert U)+(\bar e-e_I)/2 .
```

Indeed the divergence from the probability proportional to
$`U_j(2-e_j)`$ is nonnegative, and
$`\log(2-e_I)-\log(2-\bar e)\ge(\bar e-e_I)/2`$.
The potential is nondecreasing. From the root to unit intervals its
total increase is at most $`2\log(Z/m)+\log2`$ since the coordinates
are distinct integers.

Choose the least integer $k$ with $`2^k\ge4096A/\rho`$. Consider a
target $D$ with

```math
 16D\le Z,\qquad S=D/2^k\ge\max(32AH,C).
```

The unused top and bottom scales contribute at most
$`O(1+\log(A/\rho)+\log(H+C))`$ powers. Partition into intervals of
length $`16D`$ and refine to length $S$. Parents with fewer than
$`D/A`$ marks carry at most $`Z/(16M)\le1/8`$ of the total mass.
We show that any other parent with

```math
 \|p-U\|_{\rm TV}\le1/1024,\qquad
 \bar e-e_I\le1/256
```

forces the target. Translate this parent to $`[0,16D)`$. Call a child
bad if it contains fewer than $H$ marks. Each bad child has less than
half its uniform mass, so the union of the bad children has length
at most $`2(16D)/1024`$.

### Locating the endpoints

Interpolate the values of $f$ at child boundaries by tree geodesics
to get a second map $g$ of Lipschitz constant at most one. Write
$L$ for the length traversed by $g$ on tree edges it traverses more
than once, counting all traversals. Subdivide the finite tree at
all the boundary images first. Each edge used an odd number of
times is on the path between the parent endpoints, and conversely.
A repeated odd multiplicity $a$ satisfies $`a\le3(a-1)/2`$.
Consequently

```math
 L\le \tfrac32(16D)(\bar e-e_I)\le 3D/32 .
```

Put $`B(s,y)=y-s+d(g(s),g(y))`$ for $`s\le y`$. It is nonincreasing
in $s$, nondecreasing in $y$, and separately 2-Lipschitz. For a
fixed $y$ and $`s_1\le s_2\le y`$ we have

```math
 B(s_1,y)-B(s_2,y)\ge s_2-s_1-L([s_1,s_2]),
```

where $`L(E)`$ counts the repeated-edge travel during $E$.
Indeed, on a singly traversed edge, every later position of $g$
lies ahead, since going back would force retraversal. On repeated
edges the distance to the fixed later point can increase by at
most the length traveled.

For $`0\le s\le8D`$ let $`y(s)`$ be the first $y$ with
$`B(s,y)=D+8S`$. It exists by continuity, and it is nondecreasing.
Also $`D/2\le y(s)-s\le D+8S`$. The inverse image of any one bad
child is an interval, possibly empty or missing endpoints. For two
parameters $`s_1\lt s_2`$ in it let $`y_j=y(s_j)`$. Then
$`s_2\lt y_1`$ since $`y_2-y_1\le S`$, and

```math
 B(s_1,y_1)-B(s_2,y_1)=B(s_2,y_2)-B(s_2,y_1)\le2S .
```

Thus the length of the inverse image is at most $`2S`$ plus its
repeated-edge travel. Summing over the disjoint inverse images, and
excluding the bad starting children too, discards at most
$`3(32D/1024)+L\lt8D`$. There are therefore good children containing
$s$ and $`y(s)`$ respectively.

Take **any** marks $`x_i,x_j`$ in these two children. Replacing a
parameter and its $g$-image by the mark time and its $f$-image
costs at most $S$ in time and $`2S`$ in tree distance via the
common left boundary. Hence

```math
 D+C\le D+2S\le F(i,j)\le D+14S .
```

The union of whole children strictly between the two has length
at least $`D/4`$. It contains at least
$`(1/64-1/1024)D/A`$ marks by total variation. This exceeds both
$H$ and $`14S/\rho`$. We may choose blocks of $H$ consecutive
indices in the two good children and use the test. The opposite
window uses $`D-8S`$ instead. Then $`y-s\ge(D-8S)/2`$ still leaves
more than $`D/4`$ between the children and all the estimates apply
with the signs reversed at the target.

### Counting scales

If the target is missing, every parent carrying at least $`D/A`$
marks fails one of the two regularity tests. By Pinsker's inequality
and the increment inequality, the total increase of the potential
across the $`k+4`$ levels is at least an absolute positive constant.
Each single level increment occurs in at most $`k+4`$ of these
sums over eligible powers. The upper bound on the total increase,
together with the omitted scales, gives the theorem.

## When the tree test is available

Let $P$ be a simple path (or a proper arc on a simple cycle) with
ordered distinct marked vertices at integer positions $`x_i`$. A
tree in the graph has these vertices as leaves and meets $P$ only
there. In the cycle case assume the tree avoids the rest of the
cycle too. Suppose each consecutive tree path between marks has
length at most the corresponding arc. This holds, in particular,

- if the underlying object is longest among simple paths with
  the given ends or among cycles, by substituting the tree path,
  as long as a proper cycle remains in the cycle case, or
- if all these individual substitutions are admissible in a
  longest-object problem with constraints.

Use at least three leaves in the ordinary unweighted graph
application so that a return between leaves always has length at
least two. A prescribed edge outside the chosen arc causes no
problem. A prescribed total label may prevent the substitutions.
The [label-preserving shortening theorem](CIRCUMFERENCE-RESIDUES.md)
does not give this metric inequality for arbitrary returns.

Suppose each intervening gap on $P$ permits a menu of path
replacements fixing its ends with losses in
$`A_i\subseteq\{0,\ldots,K\}`$ for some positive integer $K$.
Include zero via the original gap, and suppose each menu has
positive gcd one or two. Require changed paths to have interiors
disjoint from the tree and from $P$ outside their own open gap,
and interiors for different gaps to be mutually disjoint. Then the
number of powers of two from four through $M$ missing in the
graph is $`O((1+\log A+K)^2)`$.

To see this, root the tree at any vertex and retain the larger
parity class of $`x_i+d(u_i,\text{root})`$. The new value of $A$
is at most twice the original. For retained marks $i,j$ the arc
and its tree return form a simple cycle of **even** length $F(i,j)$.
There are at least $`j-i`$ original gaps there, using new ranks.
Any combination of their choices gives one simple cycle, because
only the ends of the return lie on the arc, the changed interiors
do not meet the return, and the changes concatenate injectively.

At least $`(j-i)/2^K`$ gaps have one common menu. A menu of the
given kind supplies every even loss $`s\ge K^2`$ with at most $s$
nonzero summands. Indeed, modulo its least positive element $a$,
the residues generated by the menu form the subgroup of multiples
of the gcd. Reach the desired residue in at most $`a-1`$ additions
by deleting loops, then add copies of $a$. This proves the test
with $`H=1`$, $`C=K^2`$ and $`\rho=2^{-K}`$.
The same conclusion holds for menus of gains using the opposite
window. More efficient bounded-menu arguments appear in
[eg17's terminal note](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md)
and the work cited there.

More generally the path interiors may conflict across *different*
tests. For each tested pair it suffices that at least a fraction
$`\beta\gt0`$ of its rank gap can be used simultaneously and avoid
the actual return. Discard the other gaps and take
$`\rho=\beta 2^{-K}`$, after parity thinning. Even this hypothesis
need hold only for one pair per block test. For example, if the
available changes are private except for the tree, at most $b$
changes meet the return, and each original gap has one such menu,
$`H=2b+1`$ and $`\beta=1/2`$ suffice.

One other direct case is two disjoint paths with contacts joined
by unit edges in the same order. Selecting two such edges closes
one simple cycle, with both intervening arcs traversed in opposite
directions. In any intervening pair of subarcs, two inverted links
can replace those subarcs by joining the two starting sites to the
two opposite ending sites. This exchanges the continuing paths.
For disjoint such rectangles in the same order along both rails,
*any* subset of exchanges leaves two disjoint through paths,
possibly permuted, still closed by the two outer contacts. The
saving on a rectangle is the sum of its two spans minus the two
link lengths. This conclusion requires the outer contacts and the
selected rectangle ends to be distinct, the interiors of links
private, and no interleaved rectangles.

For a fixed common positive saving $d$ with $`4\nmid d`$ in each
gap of this last construction, retain a largest class of sums of
the two contact positions modulo $d$. The length before exchanges
is now a difference of these sums plus two. There are infinitely
many powers of two congruent to two modulo $d$, in an exponent
progression by periodicity modulo the odd part. This is an
additive problem as in eg16's criterion, or in the entropy argument
above with a constant map, targeting $`D-2`$ by shifting the
search value $`D+8S`$ to $`D-2+8S`$. Use $`S\ge2`$ and absorb
the shift in the lower bound on separation. In general a tree
root gives a parity choice, but its varying branch points can
change the distance residue modulo the odd part of $d$.

## A weaker estimate without a Lipschitz hypothesis

For $`1\le i\le j\le m`$ suppose
$`F(i,i)=0`$, $`F(i,j)\ge j-i`$ and, for $`i\lt j`$,

```math
 F(i,j)-F(i,j-1)\le a_j,\qquad a_j\ge0.
```

Write $`V=\sum_{j=2}^m a_j`$. Suppose that for **every** pair of
rank gap at least $H$ and each eligible power $D$ the test with
$`C=0`$ holds, in the shortening direction. The number of missing
eligible powers through $m$ is

```math
 O(1+\log H+V/(\rho m)).
```

This applies to returns in any metric space using
$`a_j=x_j-x_{j-1}+d(u_{j-1},u_j)`$. It also permits costs that
are not distances.

For each $`i\le\lfloor m/2\rfloor`$ charge each missing power
$`H\le D\le m/2`$ to its first crossing
$`F(i,j-1)\lt D\le F(i,j)`$. Cases $`m\le2`$ are trivial.
If $`j-i\lt H`$, then $D$ is at most
$`U_i=\sum_{i\lt j\le\min(m,i+H)}a_j`$. The number of such
powers is at most $`2U_i/H`$, by doubling, and
$`\sum_i U_i\le HV`$.
Otherwise, writing $`r=j-i`$, a charge requires
$`a_j\gt\rho r`$. For fixed $j$ and $r$, the number of charges is
at most

```math
 1+\log_2(1+2a_j/r)
```

since for $`r\ge2`$ the previous cost is at least $`r/2`$, and
for $`r=1`$ all targets are at least four. Summing over
$`1\le r\le a_j/\rho`$ gives $`O(a_j/\rho)`$, by integration of
the decreasing function (use $`\int_0^1\log(1+2/t)\,dt\lt\infty`$).
Sum over $j$, divide by the number of starts, and add the omitted
powers.

The dependence on $`V/m`$ is necessary up to constants for fixed
$`H,\rho`$ in this numerical problem. Take $`m=2^s`$ leaves of a
perfect binary tree in their natural order, $`x_i=i-1`$, and put
each internal vertex with $r$ descendant leaves at height $`3r`$
above the leaves. Edges have lengths equal to height differences.
At a pair's first split, the tree contribution is $`6r`$ and the
coordinate difference is between one and $`r-1`$. Even allowing
every adjustment in either direction of up to half the rank gap
leaves the cost strictly between $`4r`$ and $`8r`$. Each internal
vertex accounts for the split of one consecutive pair, giving
$`V=m-1+6ms`$. The example concerns the inference from one return.
It says nothing about cycles that use the tree more than once,
and violates the Lipschitz hypothesis.

## What the combination still needs

The [common-cycle theorem of eg11](https://github.com/1337isnot1337/solved-conjectures/blob/3f12cbcbffbafcf009adab0e2199bb9d987f9591/research/erdos-gyarfas-conjecture/DFS-COMMON-CYCLE.md)
and [eg14's frontier constructions](https://github.com/1337isnot1337/solved-conjectures/pull/1984)
give many independent physical choices in a hypothetical
3-connected cubic counterexample. An order-$`n^{4/5}`$ supply
on an object of length up to $n$ still permits mean spacing
$`n^{1/5}`$. There is also no supplied sequence of ordered tree
returns interleaving those choices, nor a guarantee of gcd one
or two. A cycle containing the choices need not be longest.
[eg17's longest-cycle argument](https://github.com/1337isnot1337/solved-conjectures/blob/96fc694bdbb93c5bdb7767a83d79ca1d08255c3c/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md)
controls the number of far-reaching disjoint paths at bounded
width and degree, but that alone gives no frequent, adjustable
return tree at unbounded width. The present criterion would
suffice, for example, with bounded menus, an ordinary longest arc,
$`H=M^{o(1)}`$ and a family satisfying the test on that arc with
$`\log(M/m)=o(\sqrt{\log M})`$.

## Sources, overlap and finite checks

Further check on 12 December 2026 UTC, in addition to the searches
in [the bridge note](LONGEST-CYCLE-BRIDGES.md#overlap-check-2026-12-12-utc).

- [EvanDashRust, discrete scales](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/discrete_scales.md)
  uses relative entropy over coordinate scales. See also
  [eg10's sharp additive estimate](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md).
  For the basic multiscale length-excess argument compare
  [R. Young, §1](https://cims.nyu.edu/~ryoung/courses/qdiff/diffNotes.pdf).
  The potential here couples the two quantities and controls
  repeated tree edges on inverse images of sparse cells.
- [Permuted local banks](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/PermutedLocalBankOverlap.md)
  treats bounded variation of return coordinates on a rail with
  private corrections. [Arbitrary cell order](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ArbitraryCellOrder.md)
  uses a rectifiable case and a global construction for permuted
  blocks. [Common splits](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/CommonSplitSpanBarrier.md)
  studies a different hierarchy obstruction on three trees, and a
  repair by using many visits. Also checked the nondefault
  [two-terminal menus](https://github.com/EvanDashRust/Conjecture-Killers/blob/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64/work/astra63/menu_switches.md).
- Queries included “dyadic cycles” with “first crossing”, “tree metric”
  with “cycle lengths”, “tree distances”, “return paths”, “cycle lengths”
  with “powers of two”, “entropy” with “Gyarfas”, and “longest cycle”.
  Checked GitHub branches, commits and issues,
  [Hexagon Math](https://hexagonmath.org/api/v1/works?q=tree%20metric),
  [DataCite](https://api.datacite.org/dois?query=%22cycle%20lengths%22%20AND%20%22powers%20of%20two%22),
  [Zenodo](https://zenodo.org/api/records?q=%22Erdos%20Gyarfas%22&size=20),
  [OpenAIRE](https://api.openaire.eu/search/publications?keywords=cycle%20lengths%20powers%20of%20two&format=json&size=100)
  and arXiv. GitHub code search hit rate limits. The searches are
  bounded, with no priority claim.
- [M. Devine, v1](https://doi.org/10.5281/zenodo.25075222) gives the
  even-subgraph relaxation, which does not ensure a single cycle
  without further conditions. [M. Tröger, v1.0.0](https://doi.org/10.5281/zenodo.24579634)
  addresses small pathwidth and treewidth by finite states.
  [J. J. Gebendorfer](https://doi.org/10.5281/zenodo.18644575)
  studies the lattice-to-single-cycle obstruction in a finite
  vertex-transitive collection. [A. S. Pirolo](https://doi.org/10.5281/zenodo.20575510)
  studies fundamental cycles in several spanning trees.
  [J. Wang](https://doi.org/10.5281/zenodo.21459884) studies a
  different certificate approach. None supplies the missing
  interleaving or an unconditional single-cycle theorem.

Run [the finite checks](check_tree_returns.py) with Python 3 and
assertions enabled. On an asymmetric tree they test 45,671 lazy
walks and 269,536 discrete first-crossing preimages. On 315 orders
of eight leaves up to tree symmetry they trace 111,510 explicit
simple cycles including 5,535 dyadic choices. They also check
174,251 weighted leaf pairs in the variation example. They do not
verify the asymptotic theorem.
