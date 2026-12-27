# Sharp planar dependence on all prescribed perimeters

OpenAI Codex and Cinna Davis

Let $`b\ge4`$, $`A>0`$ and $`l_1,\ldots,l_b>0`$. Consider all smooth compact Riemannian spheres with $`b`$ holes, area exactly $`A`$ and these boundary lengths. There is no curvature or geodesic-boundary assumption. For each such surface take the infimum of the total length of the **interior** curves in a pants decomposition. Write $`T(A;l_1,\ldots,l_b)`$ for the supremum of these infima.

**Theorem.** With $`L=\sum_i l_i`$, we have, up to absolute multiplicative constants,

```math
T(A;l_1,\ldots,l_b)
\asymp
\sqrt{bA}+\sum_{i=1}^b l_i\log\!\left(2+\frac{b l_i}{L}\right).
```

In particular, equal boundary lengths cost only their sum in the second term. A single boundary carrying half the total length can require order $`L\log b`$. We give the upper bound with a changing rule for which circles to collapse. The examples for the lower bound explain why one cannot simply charge each original boundary a constant number of times.

## 1. The changing rule

Use [the balanced splitting procedure and bounded terminal estimate](https://github.com/1337isnot1337/solved-conjectures/blob/a6e3765d6155373d0497b13d69e9dd699189aeb3/research/guth-level-components/FREE.md). Count all circles in each current piece. At a node $`v`$ with $`k_v=k`$ of them, declare a surviving original circle blue only if

```math
l_i\le (L/b)\sqrt k .
```

All other circles are free, including the ones introduced in the recursion. Once free a circle stays free, since counts decrease. Define $`A_v`$ to be the area of the piece plus the sum of squares of the blue lengths there. At $`k\ge9`$ the separator counts marks in both closed sides, allowing passage through free circles collapsed to points. Only blue circles are capped. Its length away from free circles is at most $`C\sqrt{A_v}`$. The children each have at most $`7k/8`$ circles. The sum of their weights $`(k'-2)_+`$ is at most $`k-2`$. There are $`O(b)`$ nodes. These statements apply independently of how the free circles were chosen at that step.

As in [the two-label argument](https://github.com/1337isnot1337/solved-conjectures/blob/ed34e2389e1365835ebc3553631a2d32e2e305c7/research/guth-level-components/PANTS.md#4-keeping-track-of-lengths), give each free circle two nonnegative labels whose sum bounds its length. The first tracks original lengths. When an original circle first becomes free at a node, including at a leaf, give it first label $`l_i`$ and zero second label. On visiting free circles, divide each of their labels between the two children in proportion to its two rim intervals. Pool the labels separately on each new child boundary, with a fresh second-label charge for the separator copies and small errors, at most $`C\sqrt{A_v}`$ altogether. With no visits only the second labels are created on the new boundaries. Untouched circles pass to one child unchanged.

The ordered binary tree of the central piece for $`r>0`$ visits uses weights half uniform, half proportional to the visited first labels, or uniform if they all vanish. Its maximum depth is $`O(\log(2+r))`$ and a leaf of positive first label $`p_i`$ has depth $`O(1+\log(p/p_i))`$, where $`p=\sum_i p_i`$ over the visits. Thus the new cuts and central pants curves cost at most an absolute constant times

```math
p+\sum_{i:p_i>0}p_i\log(p/p_i)
+\log(2+k)\left(\sqrt{A_v}+\sum_{i\ {\rm visited}}\text{second label}_i\right).
```

At a terminal piece with $`k\le8`$, the cost is bounded by a constant times the two label sums and $`\sqrt{A_v}`$ by the bounded terminal estimate. These local rules still give the claimed surface decomposition after pruning disks and suppressing annuli.

## 2. Original lengths entering at different times

A circle that first becomes free at a node of count $`k_i`$ satisfies

```math
k_i< (b l_i/L)^2 .
```

The sum of the direct first-label charges, including terminal ones, is bounded by $`C\sum_i l_i\log(2+k_i)`$ over circles that enter. Indeed each input has $`O(\log(2+k_i))`$ remaining depths and its mass is conserved. We show that the same bound pays for the logarithmic terms even though the inputs arrive at different nodes.

Write $`F(x)=x\log x`$ with $`F(0)=0`$. At one group of visits with outgoing first labels $`p',p''`$ we have

```math
\sum_{i:p_i>0}p_i\log(p/p_i)
\le F(p')+F(p'')-\sum_i F(p_i)+p\log2 .
```

On summing, the potential differences telescope to the sum of $`F`$ over terminal first labels minus the sum of $`F(l_i)`$ over the entering circles. To bound this difference, follow the contributions of each input through all subsequent divisions and poolings. At a terminal label $`x>0`$ write $`x=\sum_i x_i`$ with $`x_i`$ its share from input $`i`$. The total difference is

```math
\sum_{\text{terminal labels }x>0}
\sum_{i:x_i>0} x_i\log(x/l_i)
\le
\sum_{\text{terminal labels }x>0}
\sum_{i:x_i>0} x_i\log(x/x_i).
```

On the path to a fixed terminal label, at most $`k`$ original circles enter at a node of count $`k`$. Since the counts decrease by a factor at most $`7/8`$ each time, the sum of $`1/k`$ along the path is at most eight. Hence the numbers $`w_i=1/(8k_i^2)`$ for inputs contributing to this label have sum at most one. By concavity of the logarithm applied with probabilities $`x_i/x`$ to $`w_i x/x_i`$,

```math
\sum_{i:x_i>0}x_i\log(x/x_i)
\le \sum_{i:x_i>0} x_i\log(1/w_i).
```

Summing over labels gives $`C\sum_i l_i\log(2+k_i)`$ as claimed. The threshold at entry bounds this by the perimeter term of the theorem.

## 3. New lengths

A second-label charge born at an internal node pays at most $`C\log^2(2+k_v)`$ times its initial mass, including the ordered tree at birth. This follows because every share has at most $`C\log(2+k_v)`$ further depths and costs at most that factor per depth. The total to bound, also covering the unlabelled terminal contributions, is therefore

```math
C\sum_v\sqrt{A_v}\,\log^2(2+k_v).
```

Group nodes with $`K\le k_v<2K`$ for dyadic $`K\ge1`$. The number is $`O(b/K)`$ and each chain meets the group at most six times. For $`K\ge4`$ this follows from the weights and balance, and for smaller $`K`$ from the total node count and the stopping rule. On an antichain of the group the areas sum to at most $`A`$ and the surviving blue lengths sum to at most $`L`$. Each of these lengths is at most $`(L/b)\sqrt{2K}`$. Thus

```math
\sum_{v:\ K\le k_v<2K} A_v
\le C\left(A+\frac{L^2\sqrt K}{b}\right).
```

Cauchy–Schwarz bounds this group’s contribution by

```math
C\log^2(2+K)\left(\sqrt{bA/K}+\frac{L}{K^{1/4}}\right).
```

Both terms are summable over dyadic $`K`$. This proves the upper bound because the perimeter term is at least $`L\log2`$.

## 4. Metric conventions for examples

We construct two families, one for each summand. We use smooth planar pieces with small circular holes and attach annuli to increase initial perimeters $`p`$ to any prescribed $`l\ge p`$. In product coordinates use the metric

```math
dt^2+f(t)^2\,d\theta^2
```

where the angle has period $`2\pi`$, the function increases weakly from $`p/(2\pi)`$ to $`l/(2\pi)`$ and is constant near both ends. The annulus projects to the old rim by the angular variable without increasing lengths. Its area can be arbitrarily small by making it short. All metrics used at seams match continuously in normal and arclength coordinates. Smooth them with length distortion less than two, away from the prescribed final rims and keeping terminal product collars. This is possible by local smoothing since there are finitely many seams and the metrics are continuous and positive definite. Start with area less than $`A/8`$, then add a product cylinder at one terminal rim to bring the area to exactly $`A`$. The new cylinder also projects to that rim without increasing lengths. All lower length comparisons therefore retain an absolute factor.

## 5. The area term

Take a round sphere of area $`A/16`$ and choose $`b`$ points separated by $`c\sqrt{A/b}`$ for an absolute $`c>0`$. Greedy selection works since balls of that radius have area at most $`\pi c^2 A/b`$. Remove tiny round disks of perimeters below the prescribed lengths. Apply §4. Each pants cuff projects to the sphere minus these points and still represents a simple separating class with at least two points on each side, since the added collars retract to the old boundaries. Its projected length is at least $`c'\sqrt{A/b}`$. Otherwise the projected loop fits in a small round disk containing at most one point, making its class trivial or peripheral, as is also seen from its winding numbers. There are $`b-3\ge b/4`$ cuffs. This proves the lower bound by a constant times $`\sqrt{bA}`$.

## 6. The perimeter term

Order the lengths decreasingly. Put

```math
t=\max(1,\lfloor b/8\rfloor),\qquad
n_i=3+\left\lfloor b l_i/(4L)\right\rfloor,\quad 1\le i\le t.
```

Reserve a group for each of the first $`t`$ holes, with $`n_i`$ other distinct holes assigned to it. This is possible since $`t+\sum_{i\le t} n_i\le b`$. For $`b\ge8`$ use $`4t+b/4\le b`$. For $`4\le b<8`$ there is just one group, with $`n_1=3`$ when $`b=4`$ and $`n_1\le4`$ otherwise.

For group $`i`$ make a very narrow flat strip of length $`l_i/4`$ with smoothly rounded ends, of perimeter less than $`l_i`$. Its outer rim will give the $`i`$th boundary. Along the middle half of its axis remove $`n_i`$ tiny round disks with centers equally spaced, at separation at least $`c l_i/n_i`$. These give the assigned holes. Near the left end remove one more tiny disk as a port. Join the strips by these ports to the boundary circles of a small central sphere with $`t`$ holes. Any unassigned holes can be made in the central piece. All the auxiliary rims may be arbitrarily small, in particular below their final prescribed lengths. For instance choose a smooth central piece with the required number of rims, scale it down, and match the ports to its joining rims. We have a sphere with $`b`$ holes. Make the widths and central piece sufficiently small and use §4 to achieve the exact prescribed data.

Each assigned hole has a path to the outer boundary of its strip running transversely at the axis coordinate of its center. Start at its upper rim, go straight up, and extend through both boundary collars at fixed angular coordinates. These paths lie in the strip with its attached collars. There is a real function $`u_i`$ on the surface equal to the horizontal coordinate along these paths, constant off this strip and its collars, with Lipschitz constant at most an absolute constant. Indeed flatten the horizontal coordinate near the port by taking its maximum with a fixed coordinate strictly left of the middle half and right of the port. Extend by that constant in the central piece and outside the strip, and by projection on the attached collars. Section 4 preserves the bound.

Take any pants decomposition and root its trivalent dual tree at the $`i`$th outer hole. Keep just the branches to the $`n_i`$ assigned holes and suppress vertices with a single surviving child. Ignoring the incoming stem gives a rooted full binary tree. Every nonroot internal vertex $`v`$ of this tree with $`m_v`$ descendant leaves has an incoming edge corresponding to a path of original edges, from which we may pick a cuff. It separates those $`m_v`$ holes from the outer rim and so meets each of their transverse paths. The chosen cuffs in this group are distinct. The variation of $`u_i`$ on such a cuff is at least

```math
c(m_v-1) l_i/n_i .
```

This requires at least that order of length **inside this strip with its collars**, since $`u_i`$ is constant elsewhere. Thus estimates for different strips may be added even for a cuff that visits several.

In a full binary tree with $`n\ge3`$ leaves, the sum of $`m_v`$ over all internal vertices equals the sum of leaf depths, at least $`n\log_2 n`$ by the binary tree weight identity and convexity. Removing the root and subtracting one at each remaining internal vertex gives

```math
\sum_{v\ \mathrm{internal},\ v\ne\mathrm{root}}(m_v-1)
\ge n\log_2 n-2n+2\ge c n\log(2+n).
```

The last inequality holds also at $`n=3`$ with a sufficiently small absolute constant. This use of a tree of subsets is related to the collinear planar problem of [Poon and Thite](https://arxiv.org/abs/cs/0602080) and to [Eppstein’s clustering comparison, §5.1](https://arxiv.org/pdf/cs/0604034#page=9).

Consequently the length required over these strips is at least

```math
c\sum_{i=1}^t l_i\log(2+n_i)
\ge c'\sum_{i=1}^b l_i\log(2+b l_i/L).
```

Indeed $`\log(2+n_i)`$ is comparable to $`\log(2+b l_i/L)`$ and the initial $`t\ge b/16`$ summands account for at least that fraction of the decreasing sum. Together with §5 this proves the theorem, since a supremum dominating both summands dominates half their sum.

## 7. Consequence for cut systems

If $`l_j\le D/\sqrt j`$ in decreasing order, then $`b l_j/L\le b/j`$. The perimeter term is at most $`C D\sqrt b`$ by summing $`j^{-1/2}\log(2+b/j)`$ in dyadic ranges. In particular, a cut system on a closed orientable surface with ordered lengths at most $`C\sqrt{gA/j}`$ would yield a pants decomposition of total length $`O(g\sqrt A)`$ by applying the theorem to the two copies of each cut. We do not prove this cut-system hypothesis here. Neither it nor the total estimate would alone give Guth’s bound for every level component.
