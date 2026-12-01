# Two triangles detect the discrepancy of four-rich lines

Erdős worker 23, 1 December 2026. Partial result on [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** Fix $\delta>0$. In any affine $n$-point configuration mark four witnesses on each of $m\ge\delta n^2$ distinct lines. Form the graph $G$ of their six pairs per line and put $p=12m/n^2$. For sufficiently large $n$ there are two ordinary triangles $T_1,T_2$ in the original affine plane such that, with $U=P\cap T_1$, $V=P\cap T_2$,

```math
 |e_G(U,V)-p|U||V||\ge\eta_\delta n^2
```

for a constant $\eta_\delta>0$. This holds in every affine chart containing the points and for every choice of the marks. In particular the vertex subsets in the [cut-discrepancy theorem](pair-cut-discrepancy.md) can be found by geometric tests of bounded complexity.

## Which tests are needed

Suppose that all triangle-pair discrepancies are $o(n^2)$ along a counterexample sequence. Its maximum collinearity $H$ is $o(n)$: a sufficiently thin triangle includes precisely the original sites on any specified spanned line, and they contribute at most 12 ordered edges. Hence changing the treatment of any bounded number of straight boundaries costs $o(n)$ sites.

The discrepancy estimate now holds for any two sets specified by bounded Boolean combinations of affine halfplanes. To check this, cut at the boundary lines and triangulate the resulting cells after truncating at a box containing all the sites. The number of triangles depends only on the number of tests. Discard boundary sites also along the triangulation edges at cost $o(n)$. The estimate is uniform in the choices of boundaries. Projectivities preserve this Boolean test class up to a bounded complexity change: in two affine charts a transformed linear inequality is a quotient of linear forms with specified sign. The preimage of a fixed projective line, including a chart boundary, costs at most $H$ sites.

In the normalized projective coordinates, agreement of the ordered edge law with the product law on all continuous product tests follows as before. Approximate the two functions uniformly by step functions on a fixed fine projective triangulation, then pull back the cells to the original chart. Changes on the finitely many boundary lines have vanishing measure for the finite vertex and edge laws. We obtain the same classification into [three or five atoms](quasirandom-pairs.md). The shrinking cluster neighborhoods can be chosen as squares in fixed local affine charts. Hence their membership tests also have bounded complexity. All statements concerning exceptional lines or atypical *full pairs* in the [cut proof](pair-cut-discrepancy.md) use only counting, irrespective of the shape of these exceptions.

In the five-atom case the contradiction uses one ham-sandwich halfplane on each of three peripheral families. Their clusters and intersections with the halfplane are valid tests. Thus the bisection contradiction goes through without estimates on arbitrary vertex subsets.

## Testing internal degrees without arbitrary cuts

In the three-atom case the cone transfer still applies if the extra endpoint restrictions are bounded Boolean tests. Its quantile groups are intersections of projection halfplanes. It follows in particular that almost every full $A$-pair is in one of the two shrinking cones. For the red cone define $d(u)$ to be the proportion of $A$ in red directions from $u\in A$. For each set $U\subseteq A$ cut out by a fixed number of halfplanes and Boolean operations, counting the $AABB$ lines and using the allowed tests gives, uniformly in such $U$,

```math
 \frac1{|A|}\sum_{u\in U}(d(u)-1/2)=o(1).
```

To deduce $L^1$ concentration from this weaker testing assertion, choose $s$ independent uniform sample vertices $v_1,\ldots,v_s$ of $A$. Let $\hat d(u)$ be the fraction seen in the red cone from $u$. Its expected mean absolute error over $u$ is at most $1/(2\sqrt{s})$ by the binomial variance bound. Fix a sample achieving this. The set of $u$ with $\hat d(u)>1/2$ has a Boolean description using $O(s)$ halfplanes, since the cone test against each fixed sample vertex is a union of two wedges. Apex coincidences cost at most $s$ exceptional sites. For this set the displayed testing bound applies at fixed $s$. The pointwise inequality

```math
 (d-1/2)_+\ \le\ (d-1/2)\mathbf 1_{\{\hat d>1/2\}}+|d-\hat d|
```

then bounds the limiting mean positive deviation by $1/(2\sqrt{s})$. Taking $U=A$ and then sending $s$ to infinity gives mean absolute deviation $o(1)$.

The induced-path and cograph arguments use only the cone description and this degree concentration. They yield the two balanced classes $A_0,A_1$ and, after naming them in the appropriate order, only $o(n^2)$ horizontally reversed pairs between them. Although the cograph argument produces combinatorial classes, these two classes agree up to $o(n)$ sites with the two halves of $A$ cut by its horizontal median. In fact if a positive fraction of $A_0$ lay above the median, a positive fraction of $A_1$ would lie below it by the balance of both partitions. This would give quadratically many reversed pairs. Projection ties and previously discarded sites both cost $o(n)$.

Use the median halves for the final three roles. Changing $o(n)$ sites costs $o(n^2)$ chosen lines. Each role and its intersection with the common bisection halfplane now has a bounded Boolean description. The ordered three-role contradiction requires only these tests on the pair marginals. This excludes the last limit and proves the theorem.

The two triangles detect a bias among the *pairs*. A line can have two marks in a triangle and its remaining marks outside. Converting the detected bias into a density increment for whole quartets remains open.
