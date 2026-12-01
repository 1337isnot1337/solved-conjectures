# Singleton neighborhoods covered by pencils

**Partial result toward Erdős #713.** The sharp leading coefficient for the [mixed quadrilateral chain](mixed-side-counterexample.md) is $L=0.5180287852\ldots$ in the incidence construction below. The point and line selections may overlap in their ambient coordinates. Cross edges may be deleted arbitrarily, and the paired internal graph is arbitrary. Only the available cross support and the complexity of the singleton neighborhoods are restricted.

## Construction class and pencil count

In a projective plane of order $Q$, or an affine plane of order $Q$ using nonvertical lines, select a point subset $X$ and a line subset $B$. Let their sizes in units of $Q^2$ tend to $a,b$. Double each point of $X$ into a nonadjacent pair. The available cross edges are both physical edges above each point-line incidence. Keep any subset of them, and require the [paired condition](paired-vertices.md). The assumption of positive combined density gives $a+b\gt0$. One can also allow $o(Q^3)$ cross edges outside the available support, by deleting them at lower-order cost.

For each singleton vertex, require that its singleton neighbors can be covered by pencils of ambient lines, one pencil for each chosen ambient point. The sum of the numbers of pencils used, over all singleton vertices, is $o(Q^{5/2})$. This includes a bounded number of pencils per vertex and imposes no injectivity between vertices. Assign each ordered singleton edge to one covering pencil at its starting vertex, partitioning each neighborhood into pieces.

Let the number of pieces be at most $KQ^2$, where $K\ge1$ and $K=o(\sqrt Q)$. Take $\epsilon=(K\sqrt Q)^{-1/2}$, so $\epsilon K=o(1)$ and $\epsilon^2 Q\to\infty$. Pieces of size below $\epsilon Q$ contribute $o(Q^3)$ to the degree sum. Fix an ambient point $p_0$ and consider its remaining pieces. Let $m$ be their count, $k$ their total size, and $z$ their union size. Each pair of pieces comes from distinct singleton centers and intersects in at most one line, since the singleton graph is quadrilateral-free. Cauchy–Schwarz on the line multiplicities gives, when $k>0$,

```math
 k^2/z\le k+m(m-1)\le k+k^2/(\epsilon Q)^2.
```

Since $z\le Q+1$, this gives $k\le z+O(\epsilon^{-2})$. The error summed over all pencils is $o(Q^3)$.

For $p_0$ outside $X$, the union size is at most the number of selected lines through $p_0$. Its sum over such points is at most $((1-a)b+o(1))Q^3$, by [ambient incidence mixing](plane-incidence-spectrum.md#properties-of-the-ambient-incidence-matrix). If $p_0$ belongs to $X$, each of its two copies can meet at most one neighbor in any one piece. Otherwise that copy and the starting singleton have two common singleton neighbors, forming a forbidden quadrilateral. Thus at most $2m$ lines of the union meet either retained copy of $p_0$. The remaining lines each account for two distinct missing physical incidences. The error $2m$ sums to $o(Q^3)$, since $m\le k/(\epsilon Q)=O(1/\epsilon)$ per pencil. Writing $d$ for the limiting fraction of available physical cross edges deleted, the singleton degree sum satisfies

```math
 2e(B)\le(1-a)bQ^3+ab d Q^3+o(Q^3).
```

In particular the limiting mean singleton internal degree in units of $Q$ is at most $1-a+ad$ if $b>0$.

## Degree bounds

If $a+b\lt1$, the [affine cross-support bound and its operator-norm extension](affine-cross-sharpness.md#extension-to-other-cross-supports) apply. Hence consider $a+b\ge1$. If either part has vanishing density, the cross contribution is lower order and each internal part is quadrilateral-free, giving coefficient at most $1/2$.

Use the [masked cross moment parameters](masked-affine-cross-moments.md#an-upper-optimization) $d,\xi,\eta,v,u$, where $v,u$ are the limiting mean internal degrees in units of $Q$. The moment proof continues to apply when $a+b\ge1$. Its incidence inputs are concentration of available cross degrees and a vanishing covariance between bounded endpoint functions on a random available edge. Both follow here from the operator-norm approximation of the available matrix by $J/Q$, with the paired rows duplicated. The subset codegree counts hold under the paired condition. Thus

```math
 d\le\xi,\eta\le1,\qquad \xi+\eta\le1+d,
```

```math
 v\le\sqrt{2a(1-b(1-2d+d\eta))},\qquad
 u\le\min\{1-a+ad,\sqrt{b(1-a(1-2d+d\xi))}\},
```

and, using $\phi=\sqrt{2a(1-b(1-\xi)^2)}$ and $\psi=\sqrt{b(1-a(1-\eta)^2)}$,

```math
 v+u\le1+d(\phi+\psi).
```

For $d=0$ the allocation parameters can be arbitrary in their stated range. Put $s=2a+b$ and $r=b/s$. The edge coefficient is $(av+bu/2+2ab(1-d))/s^{3/2}$. The previous [degree bound](affine-coordinate-masks.md#optimizing-with-the-deletion-bound) handles $r\le11/29$. Also, if $s(1-d)^2\le31/40$, the [small-order estimate](complete-affine-cross-edges.md#optimizing-the-moments) applies after using Jensen's bound $(1-d)^2$ for both cross second moments and dropping the mixed constraint.

## The region containing the construction maximum

Put $t=a/b$ and $h=a+b-1\ge0$. The certified region near the construction maximum is

```math
 17/100\le t\le22/100,\qquad
 81/100\le b\le87/100,\qquad 0\le d\le6/100.
```

Here $b/2\ge a$. Write $\gamma=13/25$. Combine the pencil cap on $u$ with weight $1-\gamma$ and the second-moment cap with weight $\gamma$. For the latter, concavity of the square root gives the tangent at $d=0$, and $\sqrt{b(1-a)}\le1-a+h/2$. Therefore

```math
 u\le1-a+\gamma h/2+
 ad\left(1-\gamma+\frac{\gamma(2-\xi)}2\sqrt{b/(1-a)}\right).
```

Use $v+u\le1+d(\phi+\psi)$ to bound the normalized edge count in units of $Q^3$. The coefficient of $ad$ is at most

```math
 H=\phi+\psi-2b+(b/2-a)
       \left(1-\gamma+\frac{\gamma(2-\xi)}2\sqrt{b/(1-a)}\right).
```

The [exact checker](verify-affine-cross-sharpness.cpp) certifies $H\le0$ throughout the region, using $\eta\le\min(1,1+6/100-\xi)$ in its increasing term. The remaining bound divided by $s^{3/2}$ is

```math
 \frac{A(t)/\sqrt b+B(t)\sqrt b}{(1+2t)^{3/2}},\qquad
 A(t)=0.37+0.26t,\quad B(t)=0.13+1.37t+0.74t^2.
```

It decreases with $b$, since $bB(t)\le0.87B(0.22)\lt A(0.17)\le A(t)$. At $b=1/(1+t)$ the overlap $h$ vanishes and the bound is exactly the [partial duplication expression](affine-bilinear-templates.md#optimizing-the-edge-count), at most $L$.

## Outside the region

Use the two upper bounds on $v$ and $u$ separately to bound their weighted sum, and also use the mixed cap by assigning its coefficient to the smaller of $a,b/2$ and bounding the remaining larger-weight term. Taking either individual cap on $u$ gives four valid expressions, including one identical pair when $a\ge b/2$.

The [interval checker](verify-affine-cross-sharpness.cpp) verifies that the minimum of these expressions divided by $s^{3/2}$, after including the cross term, is below $259/500\lt L$ outside the preceding region. It uses $(r,s,d,\xi,\eta)$, with $r\ge11/29$, $s\ge2/(1+r)$ from overlap, and $s\le1/r$ from $b\le1$. The previous small-order estimate leaves only $s(1-d)^2\ge31/40$, so $s\le29/11$ gives $d\le46/100$. These are the initial intervals and clipping constraints in the certificate. It covers real boxes by exact outward rounding, and can use the first-order mean-value formula on convex combinations of upper bounds as in the [affine certificate](affine-cross-sharpness.md#verification). The pencil checks counted 2,317 inner boxes and 55,240 outer boxes.

Finally the partial duplication construction has its singleton neighborhoods assigned by the same polarity as the cross incidence and attains $L$. In particular, any construction on this plane support with a leading coefficient above $L$ needs a total of at least order $Q^{5/2}$ pencils to cover its singleton neighborhoods. The unrestricted leading coefficient remains open.
