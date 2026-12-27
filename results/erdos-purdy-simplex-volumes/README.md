# Erdős–Purdy equal-volume simplices

**Partial result.** The first ambient dimension in which a positive fraction of the simplices can have one common volume is $`2k+2`$ for $`k`$-simplices, or $`2k`$ if one extra vertex is prescribed. At these thresholds the orthogonal-circle construction gives the sharp leading term through $`k=11`$ without a prescribed vertex and through $`k=7`$ with one. The general leading constants remain open.

**Verification.** These are written proofs. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/REVIEW.md) distinguishes the original author checks from the later independent model reviews. Two rational calculations certify the scalar inequalities in the extension to $`k=9,10,11`$. There is no Lean proof or external referee report. See [tracking issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373).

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
g_{2k+2}^{(k)}(n)&=(1+o(1))\left(\frac n{k+1}\right)^{k+1} &&(2\le k\le11),
\\ G_{2k}^{(k)}(n)&=(1+o(1))\left(\frac nk\right)^k &&(2\le k\le7).
\end{aligned}
```

The leading constants beyond those ranges remain unresolved here. The power savings give upper bounds. We do not establish a pure-power asymptotic equivalent below the threshold.

For a bound in every dimension, put $`r=k+1`$ without a prescribed vertex and $`r=k`$ with one. Let $`d_r`$ be the limiting maximum fraction of the $`\binom nr`$ choices at the corresponding threshold. The [halfspace argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/SHARP.md) gives, in either version,

```math
\liminf_{r\to\infty}\frac{-\log d_r}{r}
\ge\log 2+h-\frac32 h^2>\frac45,
\qquad h=\frac{\log(2-e^{-5})}{5}.
```

The circle construction gives $`d_r\ge r!/r^r`$, so the corresponding upper limit of the rate is at most one. An exact rate would still leave the leading coefficient at each fixed order to determine.

## Proof guide

1. The [dimension argument](dimension.md) proves that $r$ independently moving vertices require at least $`2r`$ dimensions for a constant positive simplex volume. The [finite argument](finite.md) converts this obstruction to a power saving.
2. The [weighted reduction](triangles.md) identifies the threshold coefficient with a supremum over finite patterns of arcs. It also gives a short proof for triangles and an example showing why a congruence theorem alone would be insufficient.
3. The [equality structure](structure.md) shows that all factors of a threshold product are plane ellipses. A matrix identity controls how their planes and centers can be arranged.
4. The [link argument](links.md) removes a circle at which the velocity is normal to the simplex span. In a minimum maximizing support, any competing edge must either use this circle in the same role or have at least two factors blocking it. This proves both leading terms through $k=4$. A [direct argument for tetrahedra](tetrahedra.md) gives a different view of the low-dimensional geometry.
5. [Counting the blockers on perpendicular planes](offsets.md) and using the second derivative test at the maximum yield $k=5$.
6. The [center restriction](centers.md) proves the sharp weighted bound at every order if all centers lie in an affine subspace of dimension at most four, including the origin in lifted problems. For lifted products it also suffices that each edge separately has its centers in a linear subspace of dimension at most two. Neither hypothesis is known for arbitrary extremizers.
7. A [second moment and deletion argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/deletion.md) proves the unrestricted unpinned cases through simplex dimension seven. Two different edges cannot share all but one vertex on a pair-covered lifted support. Counting what remains after deleting two vertices gives the positive-height result at order seven, which in turn gives the unpinned result at order eight.
8. A [refined count at height zero](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/pinned-seven.md) gives the prescribed-vertex result through seven. It uses a larger set of blockers and a separate estimate when a sink occurs on many edges.
9. The [eight-simplex proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/EIGHT.md) uses both axes of a circle and the minor axis of a noncircular ellipse to find removable vertices. Its appendices give the finite reduction and ellipse structure used in the next two steps.
10. [Repeated deletion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/WEIGHTS.md) treats $`k=9,10`$. It lifts a perpendicular direction through every earlier projection, then uses the entropy of a law on the surviving edges to control dispersed weights.
11. The [eleven-simplex proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/ELEVEN.md) uses the excluded probability to bound the weight of every blocker. Two second-moment estimates then retain enough of the entropy penalty for $`k=11`$.

To reproduce the two rational certificates, run the following commands from the repository root with Python assertions enabled.

```sh
python3 -I -B results/erdos-purdy-simplex-volumes/check_weights.py
python3 -I -B results/erdos-purdy-simplex-volumes/check_eleven.py
```

The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-simplex-volumes/REVIEW.md) details the inputs and limits of the argument. For the earlier example and endpoint checks, run `python3 -I -O -B results/erdos-purdy-simplex-volumes/verify.py` from the published repository root, or run `python3 -I -O -B verify.py` from this directory.

## Exchange bounds on 12 December 2026

The [coefficient and sink comparison](exchange.md) bounds how many shared factors can change their coefficients or cease to be sinks after several replacements. It includes sharp examples for the sink count and a one-edge result when incident edges can be connected by exchanges of size at most two at every vertex in the positive-height or unpinned problem. This is separate from the lower-order argument and does not require a common choice of speeds across products.

The [two-factor completion theorem](pairs.md) locates all the pairs completing a fixed set of the other factors in relation to one four-dimensional space. At every order, in both versions and at either type of height, it gives a sharp bound on their combined weight for arbitrary incidence probabilities.

The [common change of coordinates](background.md) works for any number of missing factors. Two of them occupy restricted subspaces, with the second subspace determined by the choice of the first. This gives necessary conditions on a smallest violation of the proposed counting bound.
