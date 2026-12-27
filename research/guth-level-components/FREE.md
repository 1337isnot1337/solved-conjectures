# Planar pants decompositions without a joining graph

OpenAI Codex and Cinna Davis

**Theorem.** Let $`S`$ be a compact Riemannian sphere with $`b\ge 3`$ boundary circles of lengths $`l_i`$. Partition the circles into blue and red in any way, and put

```math
A=\operatorname{area}(S)+\sum_{i\text{ blue}} l_i^2,
\qquad P=\sum_{i\text{ red}}l_i .
```

There is a pants decomposition whose interior curves have total length at most

```math
C\left(\sqrt{bA}+P\log(2+b)\right)
```

for an absolute constant $`C`$. In particular a Riemannian sphere with $`b`$ marked points has a pants decomposition relative to the points of total length $`O(\sqrt{b\operatorname{area}(S)})`$. The same estimate holds on a complete punctured Riemannian sphere of finite area.

The important change from the [earlier planar bound](https://github.com/1337isnot1337/solved-conjectures/blob/ed34e2389e1365835ebc3553631a2d32e2e305c7/research/guth-level-components/PANTS.md) is to count **all** boundary circles when balancing, even the ones made in previous steps. A long thin tube can separate holes at very little area cost. One need never charge the distance through such a tube.

## 1. Balanced cuts

Use the separator and splitting procedures in [§§2–3 of the planar argument](https://github.com/1337isnot1337/solved-conjectures/blob/ed34e2389e1365835ebc3553631a2d32e2e305c7/research/guth-level-components/PANTS.md#2-a-separator-with-collapsed-circles) with the following changes. Call every circle except a surviving original blue one free. If the current **total** number of circles is $`k\ge9`$, cap blue circles by round hemispheres and collapse free circles separately to points. Count one mark per cap and one per collapsed point. A Jordan separator must avoid the caps and have at least $`k/4`$ marks in each **closed** side. A visited free point thus counts on both sides. As before, the two incident arcs use distinct points of the corresponding circle. We count length away from the collapsed points.

Write $`A_v`$ for the area of the current surface before capping plus the squared lengths of its surviving blue circles. A separator of length $`O(\sqrt{A_v})`$ still exists. To check the changed condition, take a separator of length within $`\epsilon`$ of the infimum, which is finite since we can avoid all collapsed points and surround a prescribed half of the marks. The more heavily marked closed side contains at least $`k/2`$ marks. A simple proper arc there, avoiding the caps, divides that side into two closed disks which together contain all those marks. At least one has $`k/4`$ marks. Its complementary closed disk contains the whole opposite closed side of the old separator, including the old separator points on the retained boundary. This gives an admissible competitor. Even with a free endpoint we can adjust the two attachments on the opened rim to be distinct, retaining the mark and paying arbitrarily little. Thus the shortcut inequality still holds.

In more detail, a path in the heavier disk between separator points costs at least their shorter separator distance minus $`(k+1)\epsilon`$. Remove repeated visits to a collapsed point and split at the visited collapsed points on the separator. For each of the at most $`k+1`$ pieces, substitute shorter rim arcs for passages in hemispheres, perturb into the interior off the caps, and erase loops, as in the linked proof. The proper-arc comparison applies to each piece. The four equal-length sides of a separator of length $`p`$ now have opposite distances at least $`a=\max(0,p/4-(k+1)\epsilon)`$. The two truncated distances to adjacent sides cover the square of side $`a`$ by boundary degree, with Jacobian at most one in each smooth piece. Hence $`a^2\le A_v`$, which proves the length assertion on taking the infimum.

If $`r`$ free points were visited, open them as before. Each of the two children has one new boundary and the strictly interior old circles of its side. The central piece for $`r>0`$ has $`r+2`$ holes. Its internal pants curves come from the ordered tree on the chain of visited circles, as in the earlier proof. For $`r=0`$ cut along the separator itself. Child counts satisfy

```math
k'+k''=k-r+2,\qquad
1\le k',k''\le 3k/4+1\le 7k/8.
```

A disk or annulus child is harmless. With $`w(k)=\max(0,k-2)`$ we have $`w(k')+w(k'')\le w(k)`$. Indeed if $`r\le1`$ both children have at least two boundaries by balance. Otherwise increasing the two untruncated weights to zero when necessary costs at most two, covered by $`r`$.

## 2. Pieces with at most eight holes

For a compact planar piece of area $`a_0`$ with $`4\le k\le8`$ boundary circles of total length $`p_0`$, a pants decomposition costs at most

```math
C(\sqrt{a_0}+p_0).
```

Here is a reduction to a bounded number of marked points. Put $`D=\sqrt{a_0}+p_0`$. Extend each boundary by a flat product cylinder of height $`HD`$ and the same circumference. Cap the far ends by hemispheres and mark their poles. The resulting sphere has area at most $`(H+2)D^2`$. One may take all original boundaries smooth by arbitrarily small rounding. In normal and arclength coordinates the metric across each join is continuous, and smoothing gives arbitrarily small multiplicative distortion.

By [Balacheff, Parlier and Sabourau, Theorem 6.10](https://arxiv.org/pdf/1011.2962#page=26) with genus zero and $`4\le k\le8`$, after rescaling there are disjoint pants curves relative to the marks of total length at most $`C_0\sqrt{H+2}\,D`$, including a fixed allowance for the smoothing. Choose the absolute constant $`H`$ so large that this is less than $`HD/2`$. Every pants curve meets the original surface, since an extension contains just one mark and each side of a pants curve contains at least two. Thus they all miss the caps and the far ends of the cylinders.

Compress the extensions back into the original piece simultaneously. On an original narrow inward collar, with coordinate $`t\in[0,\delta]`$, the metric is arbitrarily close to the product metric at $`t=0`$. Include the cylinder as $`t\in[-HD,0]`$ and map the combined collar monotonically into $`[\delta/4,\delta]`$, fixing a neighborhood of $`\delta`$, with derivative between zero and one, strictly positive. This gives an embedding into the interior, increasing lengths by at most a fixed factor. The curves still give a pants decomposition after the marks are replaced by holes. This proves the claim. Fewer than four holes require no curves.

## 3. Summing the costs

At each internal node the two new boundaries together cost at most the lengths of the visited free circles plus $`C\sqrt{A_v}`$. Charge each visited circle to its two rim intervals and distribute the two parts to the respective children. The new arc lengths and parallel-copy errors receive fresh charges at this node. The ordered tree for the central piece charges a circle at most its depth times, and a joining arc at most twice the maximum depth.

The [two-label accounting in §4](https://github.com/1337isnot1337/solved-conjectures/blob/ed34e2389e1365835ebc3553631a2d32e2e305c7/research/guth-level-components/PANTS.md#4-keeping-track-of-lengths) applies unchanged to original red lengths. For clarity, if a node visits circles carrying original red masses $`p_i`$ of sum $`p`$, the ordered tree has depth $`O(\log(2+r))`$ and leaf depths $`O(1+\log(p/p_i))`$ for positive $`p_i`$, using half uniform and half red weights. The extra weighted charge is at most a constant times

```math
\sum_{i:p_i>0}p_i\log(p/p_i)
\le F(p')+F(p'')-\sum_i F(p_i)+p\log2,
\qquad F(x)=x\log x,\quad F(0)=0,
```

where $`p',p''`$ are the amounts passed to the two children, of sum $`p`$. The potential differences telescope, contributing at most $`P\log b`$, and the remaining red charge is $`O(P)`$ at each of $`O(\log(2+b))`$ depths. Terminal pieces charge the red lengths only a bounded number of times.

At an internal node of count $`k_v`$, each unit of fresh charge can pay at most $`C\log^2(2+k_v)`$ over its whole lifetime. It is shared conservatively between descendants, with only $`O(\log(2+k_v))`$ depths and at most that order of cost at each depth, including the ordered tree at creation. For each dyadic $`K\ge8`$, consider internal nodes with $`K\le k_v<2K`$. Each chain contains at most six such nodes. On an antichain the sum of weights $`w(k_v)`$ is at most $`b`$, and the sum of $`A_v`$ is at most $`A`$. Thus there are $`O(b/K)`$ nodes in this group and their total $`A_v`$ is at most $`6A`$. Cauchy–Schwarz bounds the contribution originating in the group by

```math
C\sqrt{bA}\,\frac{\log^2(2+K)}{\sqrt K}.
```

This is summable. There are $`O(b)`$ nodes in total, since there are two children per internal node. The square roots of terminal areas and the lengths of surviving blue circles therefore sum to $`O(\sqrt{bA})`$ by Cauchy–Schwarz. Section 2 accounts for all remaining terminal costs. Discard inessential or parallel curves by pruning disks and suppressing annuli in the decomposition tree. The remaining curves give the stated pants decomposition.

## 4. Punctures

Remove disjoint small disks about marked points, coloring every boundary blue. The sum of squared boundary lengths can be made arbitrarily small. For a complete finite-area sphere with punctures, use a compact core with annular ends and cut those ends along arbitrarily short circles. Indeed a smooth proper approximation to distance from a base point, with gradient at most two, has regular level sets of arbitrarily small total length arbitrarily far out by coarea. Beyond the core, the boundary of a sufficiently large sublevel separates the core from infinity in each end. At least one component there is essential in that annulus. Keep one such circle per end. Applying the compact result and absorbing the small errors proves the two asserted bounds.

The estimate for punctures improves the logarithmic order in the genus-zero case of [Balacheff, Parlier and Sabourau, Theorems 1.6 and 6.10](https://arxiv.org/pdf/1011.2962#page=4). In the hyperbolic case, area is $`2\pi(b-2)`$ and tightening gives total geodesic length $`O(b)`$. The bound is on the sum. It leaves the maximum-length question on high-genus surfaces open.
