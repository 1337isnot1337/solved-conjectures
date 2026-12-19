# Seventeen triples for every minimum proper colouring of $K_{51}$

**Scope.** This is a computer-assisted partial result on [Dawkins, Nappo, Tong and Zimbizi, *Wild number for spanning trees in complete and complete bipartite graphs*, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The conclusion holds for the deletion of any prescribed vertex of any one-factorization of $K_{52}$. In particular, the wild number is **34 at both orders 51 and 52**.

The new step is a certificate for the part of the parameter range above 1,050 distinct rooted triples. It does not assume a bound on alternating squares through the deleted vertex. This finishes order 51 using [Krystian Boruszewski's theorem through 1,050](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/grouped-socket-regions.md). Together with the [earlier results for 47 through 50 and for every order from 53 on](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37#results-by-graph-size), this gives the conjectured value for every $n\ge47$. These earlier orders are prior work. The conjecture for all orders remains open.

## Reduction to triples

For a colouring $\rho$, a set of wild edges must connect the graph when added to each colour class separately. At order 51 the minimum proper colouring has 51 classes of 25 edges each. Indeed each class has capacity 25, attained simultaneously by deleting a point of a one-factorization at order 52. Each ordinary vertex misses one colour. Join it to an additional vertex $r$ in that colour. This gives a one-factorization, with $r$ called the root. Conversely, deleting any chosen root from any such factorization gives the required kind of colouring.

Join each block of a partition of the ordinary vertices by a tree, leaving $r$ alone. A colour passes if its matching together with these trees is connected. This depends only on the partition, since one can contract the trees. Deleting or restoring $r$ preserves the test because $r$ is a leaf. A partition into 17 triples passing all 51 tests gives 34 wild edges. At order 52 the colour classes are perfect matchings. Apply the same construction after designating any vertex as the root and keep the 34 edges when restoring that vertex. The opposite bounds follow from [Theorem 3.11](https://arxiv.org/html/2610.22142v1#S3) at the two orders. Directly, a component of the wild edges of size one at odd order would fail for its missing colour, and a component of size two would fail for the colour of its edge. At even order two isolated vertices would fail together for their common edge colour, so at most one singleton is available. A component of size two is still impossible. The component count in either case gives at least 34 edges.

## The two frame sizes

Use a uniform partition of the 51 ordinary points into one distinguished block of size $h$ and $(51-h)/3$ triples, with $h=9$ or $6$. Call the distinguished block the hub and write $P_h$ for the probability all colours pass. In a passing nine-point frame, call a triple in the hub bad if splitting it off, keeping the other six points together, causes some test to fail. Let $b$ count the bad triples. Let $M$ count unordered pairs of bad triples meeting in two points. Set both counts to zero on a failing frame.

If no winning partition into triples exists, the bad family meets every partition of the hub into three triples. Indeed, a colour failing after that refinement has at least two components, each meeting the hub since joining the hub made it connected. One component contains just one of the three triples, so joining the other two cannot repair the disconnection.

We use the [nine-point blocking inequalities](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/blocker-catalog.md) of the pinned wild-number project. For such a family,

```math
M\ge150,\qquad 2M+3b\ge420.
```

The finite input here is the census of minimal blockers through size 42. Both inequalities are monotone under inclusion. For $b\ge43$ one can instead sum $\binom d2\ge3d-6$ over the 36 pairs of points with bad degrees $d$, obtaining $M\ge9b-216$. The census is a prior result used as a lemma.

Splitting off a uniformly chosen triple from the nine-point hub gives a uniform six-point frame by symmetry. Passing after splitting implies passing before. Hence $\mathbb E b=84(P_9-P_6)$, and a counterexample would require

```math
\mathbb E M\ \ge\ \max(150P_9,\ 84P_9+126P_6).
```

The coefficient 126 follows by taking expectations of the second blocking inequality on passing frames, giving $2\mathbb E M\ge420P_9-252(P_9-P_6)$. This is the [joint frame criterion](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint-socket-bands.md). A strict reverse inequality also establishes positive passing mass.

## Which parameters must be covered

Write $H$ for the ordinary triples closed with the root by some matching and $J$ for the ordinary six-sets closed by some matching. Closure means that the matching pairs the points of the specified set among themselves. A label is a witnessing colour. Write $m=|H|$. There are $51\cdot25=1275$ rooted labels, with at most three per triple. There are $L=51\binom{25}{3}=117300$ ordinary six-set labels. Put

```math
D=L-|J|,\qquad X=10L-\sum_{S\in J}u(S),
```

where $u(S)$ counts the splits into two unordered triples both outside $H$. We verify the integer range $1051\le m\le1275$. For completeness we derive the domain used to check the cover.

* A triple of multiplicity $f$ contributes $45+f$ six-set labels using three distinct ordinary matching edges through its points, and $23(3-f)$ using one internal edge. In fact three colours have a root mate in the triple, and among the other 48 exactly $3-f$ have an internal edge. Those colours have 23 choices of the third edge. Thus the total number of incidences of members of $H$ with labelled ordinary six-sets is $I=114m-22\cdot1275$.
* A six-set with $t$ labels uses $3t$ different internal edges, so $t\le5$. If it contains $a$ distinct members of $H$, then $a/2\le10-u(S)\le a$. For $t\ge2$ we have $a\le15-3t\le9$. Indeed each such rooted triple uses an internal edge of a colour whose root mate is in the six-set. The $t$ closing colours have their root mates outside and their edges are unavailable. Erasing excess labels therefore loses at most $9D$ incidences.
* Every pair of colours decomposes into alternating even cycles, each of length at least four. A common ordinary six-set is precisely an ordinary six-cycle. If the root cycle has length four there are at most eight such six-cycles, otherwise at most seven. If $n_i$ counts rooted triples of multiplicity $i$, the number of root squares is $n_2+3n_3=1275-m+n_3\le3(1275-m)/2$. Each six-set contributes $t-1$ to $D$ and $\binom t2$ to the total ordinary six-cycle count.

Consequently it suffices to cover

```math
\begin{aligned}
0\le D &\le 8925+\lfloor 3(1275-m)/2\rfloor,
\\ 10D+\max\left(\lceil I/10\rceil,\lceil(I-9D)/2\rceil\right)
&\le X\le10D+I .
\end{aligned}
```

The first lower bound on $X-10D$ uses $ta\le10(10-u(S))$. The second uses the deletion of excess labels.

## Evaluation of the criterion

The following bounds and their implementations are due to the [wild-number project](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37), including work credited there to `joint_wild`. We use the general counting inequalities in those arguments. Their earlier numerical conclusions alone would not give the missing interval.

**Lower bound.** For each frame size use the [forest sieve](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/forest-sieve.md) with [grouped regional counts](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/grouped-socket-regions.md). On the ordinary triple blocks exclude members of $H$ and draw an edge for every pair with union in $J$. These are precisely the one- and two-triple exterior obstructions. The alternating sum over edge subsets containing no broken circuit detects the empty graph. For a nonempty graph, toggling its greatest edge cancels this sum since that edge occurs in no broken circuit. Truncating at odd depth gives a lower bound by the same pairing. Induced-region estimates control the terms after selecting prescribed blocks, retaining the distinction between colours with their root mate inside and outside the region.

A failure remaining after the short exclusions has a connected component disjoint from the hub using at least three ordinary blocks. Charge the expected number of such components on the short-free event. The [marked component argument](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/hamiltonian-factorizations.md) uses two or three marked triples joined as the hub. It enumerates components of size at most eight directly and uses their complementary sides for larger ones. In each direction the quadratic majorants and linear prices on matching profiles give an upper charge. Subtracting both charges from the short-free lower bound gives $\ell_h\le P_h$. Every candidate price is checked on every relevant profile. Taking the least verified charge separately in each direction remains valid.

**Upper bound.** On a passing nine-point frame, split off two overlapping bad triples separately and take a witness for each failure. Each witness has a closed side containing its three hub points and no others. On opening up the hub every component of a witnessing colour touches it, so this side is determined. The two sides divide the hub into cells of sizes $2,1,1,5$. Each ordinary block stays in one cell. The [one-colour count and two-colour transfer](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/hamiltonian-factorizations.md) bound the number of admissible assignments by matching attachment counts and regional avoidance bounds. Use the following refinements from the same project.

1. The [distinct-root decomposition](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/distinct-root-sockets.md) counts pairs in $H$ without label multiplicity. It uses mixed charges for one rooted and one exterior witness, and charges for two exterior witnesses, whose ordinary sides have size at least six. The [overlap credit](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint-socket-bands.md) removes part of the extra mixed charge when both triples are rooted.
2. For two different exterior colours, group their alternating cycles by the root cycle and the multiset of the other lengths. These are the 1,575 rooted types obtained by partitioning 26 into half-lengths at least two with one distinguished part. In each support class take the lesser of the two directional bounds on the same assignments. For the root-square indicator $r_4$ and number $k$ of ordinary six-cycles, take the maximum charge for each $(r_4,k)$. Over the 1,275 colour pairs, their means satisfy

```math
\mathbb E r_4=(1275-m+n_3)/1275,\qquad
D/1275\le\mathbb E k\le 5D/2550.
```

The second inequality uses $1\le t/2\le5/2$ whenever $t\ge2$. For a trial slope $z$, subtract $zk$ before bounding the two root-square classes separately and restore a bound for $z\mathbb E k$. Combine with the rooted terms at the same $m,n_3$. The resulting expression is affine in $n_3$ at fixed $m$ and $z$, so its maximum occurs at an endpoint. Taking the best checked slope gives the [cycle bound](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/cycle-rooted-sockets.md).

3. In the two-colour calculation also use the [conditional exterior-cell estimate](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/averaged-socket-cells.md). After conditioning on named points and edge types the large outside cell consists of compulsory points and uniformly retained matching edges. A nonincreasing concave majorant of the avoidance caps at fixed rooted-triple count gives an upper bound at a lower bound on the mean count by Jensen's inequality. The other cell retains its uniform bound. Crucially, the generic mixed six-point term stays at its original price, so the overlap deduction in step 1 is still available.

**New calculation.** The [checker](verify_51.py) uses all these estimates simultaneously. For each interval $[a,b]$ it rebuilds the avoidance tables on the entire interval. It takes the nine-point rule from the pinned short-spectrum bank at 1,275 and the rules of the near-component bank with zero-based indices 2 and 5 or whose ranges contain the midpoint rounded down. Only the trial weights are taken from these rules. The actual coefficients are recomputed for $[a,b]$. We fitted separate rational price vectors for each direction and hub size on these narrower intervals. The stored [vectors](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/wild-number-complete-graphs/order-51/planes.json.gz) are proposals. The verifier checks the signs, recomputes the needed intercept by maximizing over all rows and checks each inequality with rational arithmetic. The numerical optimizer used for discovery is unnecessary for replay.

Each row of [the receipt](boxes.txt) has ten integers

```text
a b  m_min m_max  D_min D_max  X_min X_max  upper lower
```

The last two entries are in units of $10^{-12}$. The upper entry rounds the one-colour and remaining charges up separately. For the lower entry the mass checker subdivides the box, clips only by the incidence inequalities above and takes the minimum certified lower bound for $\max(150\ell_9,84\ell_9+126\ell_6)$ over its final nonempty pieces. Bounds on the two sides are uniform on each piece. The test requires agreement with both stored integers and `lower > upper` on every row. The integer transfer, outward rounding and rational price checks are those of the pinned project.

For each integer $m$, the coverage check cuts the $D$ axis at every active rectangle boundary. Between successive cuts the available $X$ intervals are constant. Both required limits increase with $D$, so it suffices to cover from the lower limit at the first $D$ to the upper limit at the last. The check uses the union of the intervals and does not assume the rectangles are disjoint.

The 12 intervals have 187 rows. The smallest difference between the last two entries is 1,909,240. A minimizing row is

```text
1150 1169  1150 1159  1600 3799  81825 105824  23981773799000 23981775708240
```

By the [quantitative nine-point argument](../surviving-subdivisions.md), for every colouring in the checked range from 1,051 to 1,275 the fraction of all partitions into triples that pass is at least

```math
\frac{1{,}909{,}240}{3220\cdot 10^{12}} \gt \frac{1}{1{,}700{,}000{,}000}.
```

This numerical fraction concerns the new interval only.

Thus the necessary inequality for a counterexample fails for every feasible parameter choice in the new range. The cited theorem through 1,050 covers all other colourings.

## Reproduction and limits

Use Python 3.12 or newer, Git, tar and a C++20 compiler with signed 128-bit integers and the undefined-behaviour sanitizer. From this directory, in a fresh workspace with a trusted clone of the cited dependency, run

```sh
git clone --no-checkout https://github.com/NOELOO6/wild-number.git wild-number
python3 verify_51.py wild-number
```

The program extracts the pinned Git object `94729409d8ef452d4998e4e6e83ae3c95839bf37` to a temporary directory. It does not use the clone's working tree. The optional `--band 1090` replays only the numerical rows in one band after checking the global domain cover. No Lean run is required. See [the audit](audit.md) for sources, verification scope, provenance and limitations.
