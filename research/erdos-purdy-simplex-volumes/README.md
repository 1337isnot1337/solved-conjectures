# Erdős–Purdy equal-volume simplices

**Partial result.** The density threshold holds in every simplex dimension. The sharp leading coefficient at the threshold holds through simplex dimension eight without a prescribed vertex and through seven with one prescribed vertex. A restricted theorem at all orders covers patterns with ellipse centers in an affine four-flat.

**Lean status:** none. These are written proofs with [exact example checks](verify.py). Two independent internal written reviews covered the new eight-simplex argument and its geometric inputs. These do not cover every earlier result. The exact example checks do not certify the new theorem. See the [source and proof audit](REVIEW.md) and [tracking issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373).

## The question

Fix an integer $`k\ge2`$. In the notation of P. Erdős and G. Purdy, [Some extremal problems in geometry](https://doi.org/10.1016/0097-3165(71)90028-8), J. Combinatorial Theory A 10 (1971), 246–252, let $`g_d^{(k)}(n)`$ count the maximum possible number of unordered $k$-simplices of one positive volume determined by $n$ distinct points of $`\mathbb R^d`$. For $`G_d^{(k)}(n)`$ each simplex uses a prescribed additional vertex and $k$ of the $n$ points. One may fix the volume at one, by dilation. See the [definitions and two predictions on pp. 247–248](https://old.renyi.hu/~p_erdos/1971-20.pdf#page=2).

The first prediction asks whether Oppenheim's use of the Lenz construction is asymptotically optimal in dimension $`2k+2`$. The second concerns the exponent one dimension lower. These are higher-dimensional questions associated with [Erdős 1086](https://www.erdosproblems.com/1086). The planar triangle estimate is separate.

## Results

For every fixed $k$ and $d$, put $`s=3^d+1`$. Below the respective thresholds the following power savings hold.

```math
\begin{aligned}
g_d^{(k)}(n)&=O_{d,k}\left(n^{k+1-1/s^k}\right) &&(d\lt2k+2),
\\ G_d^{(k)}(n)&=O_{d,k}\left(n^{k-1/s^{k-1}}\right) &&(d\lt2k).
\end{aligned}
```

At and above the thresholds the respective orders are $`n^{k+1}`$ and $`n^k`$. Split the points as evenly as possible among $r$ unit circles in mutually perpendicular two-planes through a common center, with $`r=k+1`$ or $`r=k`$, respectively. Taking one point per circle, and adding the center in the prescribed-vertex case, gives mutually congruent nondegenerate simplices. The order upper bounds follow by counting all choices.

The sharp leading terms at the thresholds are

```math
\begin{aligned}
g_{2k+2}^{(k)}(n)&=(1+o(1))\left(\frac n{k+1}\right)^{k+1} &&(2\le k\le8),
\\ G_{2k}^{(k)}(n)&=(1+o(1))\left(\frac nk\right)^k &&(2\le k\le7).
\end{aligned}
```

The leading constants beyond those ranges remain unresolved here. The power savings give upper bounds. We do not establish a pure-power asymptotic equivalent below the threshold.

**Bounds in every order.** Fix $`r\ge2`$ in $`\mathbb R^{2r}`$. Among the $`\binom nr`$ sets of moving points, let $`d_r^{\rm pin}`$ and $`d_r^{\rm free}`$ be the limiting maximum fractions giving a common positive volume as $`n\to\infty`$. The simplex has dimension $`r`$ with one prescribed extra vertex and $`r-1`$ without it. Both fractions equal $`1/2`$ at order two. For $`r\ge3`$,

```math
\begin{aligned}
\frac{r!}{r^r}&\le d_r^{\rm pin}\le 2^{1-r},
\\ \frac{r!}{r^r}&\le d_r^{\rm free}\le
\min\left\{\frac{2(r-2)^{r-2}}{(r-1)^r},\ \frac23 r\,2^{2-r}\right\}.
\end{aligned}
```

Thus either density $`d_r`$ satisfies $`d_r\le(13/3072)^{r/13}\lt e^{-21r/50}`$ for $`r\ge3`$. Taking $`r\to\infty`$ after the point-count limit, we obtain $`\log 2+1/10\le\liminf_{r\to\infty}(-\log d_r)/r\le\limsup_{r\to\infty}(-\log d_r)/r\le1`$. Oppenheim's use of the Lenz construction gives the lower bounds on the densities. The general sharp coefficient remains open.

## Proof guide

1. The [dimension argument](dimension.md) proves that $r$ independently moving vertices require at least $`2r`$ dimensions for a constant positive simplex volume. The [finite argument](finite.md) converts this obstruction to a power saving.
2. The [weighted reduction](triangles.md) identifies the threshold coefficient with a supremum over finite patterns of arcs. It also gives a short proof for triangles and an example showing why a congruence theorem alone would be insufficient.
3. The [equality structure](structure.md) shows that all factors of a threshold product are plane ellipses. A matrix identity controls how their planes and centers can be arranged.
4. The [link argument](links.md) removes a circle at which the velocity is normal to the simplex span. In a minimum maximizing support, any competing edge must either use this circle in the same role or have at least two factors blocking it. This proves both leading terms through $k=4$. A [direct argument for tetrahedra](tetrahedra.md) gives a different view of the low-dimensional geometry.
5. [Counting the blockers on perpendicular planes](offsets.md) and using the second derivative test at the maximum yield $k=5$.
6. The [center restriction](centers.md) proves the sharp weighted bound at every order if all centers lie in an affine subspace of dimension at most four, including the origin in lifted problems. For lifted products it also suffices that each edge separately has its centers in a linear subspace of dimension at most two. Neither hypothesis is known for arbitrary extremizers.
7. A [second moment and deletion argument](deletion.md) gives the new unrestricted cases. Two different edges cannot share all but one vertex on a pair-covered lifted support. Counting what remains after deleting two vertices gives the positive-height result at order seven, which in turn gives the unpinned result at order eight.
8. A [refined count at height zero](pinned-seven.md) gives the matching prescribed-vertex range. It uses a larger set of blockers and a separate estimate when a sink occurs on many edges.

9. [Eight-simplices in eighteen dimensions](EIGHT.md) extends the unpinned result to nine moving vertices. Projecting a whole link along one perpendicular axis gives a second incidence count. This closes the positive-height induction at order eight and gives the required unpinned step at order nine. The appendices include the finite reduction and the ellipse proof.

10. [Exponential bounds for equal-volume simplices](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/DEPTH.md) uses simplicial depth and the positions of the ellipse centers to bound both fractions at every order.
11. [An improved exponential rate for equal-volume simplices](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/RATE.md) combines a rank bound for extensions of an edge with a weighted depth inequality.

The [review of the two papers](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/DEPTH-REVIEW.md) records the probability conventions, endpoint checks and scope of the written proofs.

The [audit](REVIEW.md) details the inputs and limits of the argument. To reproduce the exact arithmetic checks, run `python3 -I -O -B results/erdos-purdy-simplex-volumes/verify.py` from the published repository root, or run `python3 -I -O -B verify.py` from this directory.

## Exchange bounds on 12 December 2026

The [coefficient and sink comparison](exchange.md) bounds how many shared factors can change their coefficients or cease to be sinks after several replacements. It includes sharp examples for the sink count and a one-edge result when incident edges can be connected by exchanges of size at most two at every vertex in the positive-height or unpinned problem. This is separate from the lower-order argument and does not require a common choice of speeds across products.

The [two-factor completion theorem](pairs.md) locates all the pairs completing a fixed set of the other factors in relation to one four-dimensional space. At every order, in both versions and at either type of height, it gives a sharp bound on their combined weight for arbitrary incidence probabilities.

The [common change of coordinates](background.md) works for any number of missing factors. Two of them occupy restricted subspaces, with the second subspace determined by the choice of the first. This gives necessary conditions on a smallest violation of the proposed counting bound.
