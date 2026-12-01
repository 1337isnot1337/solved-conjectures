# Singleton neighborhoods in pencils

**Partial result toward Erdős #713.** The sharp leading coefficient for the [mixed quadrilateral chain](mixed-side-counterexample.md) is $L=0.5180287852\ldots$ within the incidence construction below. The point and line selections can overlap in coordinates, and the graph internal to the paired part is arbitrary. The condition on singleton neighborhoods covers the use of an independent polarity there.

## The construction class

In a finite projective plane of order $Q$, or an affine plane of order $Q$ using nonvertical lines, take a point subset $X$ and a line subset $B$. Let their sizes in units of $Q^2$ tend to $a,b$. Double each point of $X$ into a nonadjacent pair. Keep both physical edges above each point-line incidence across the two parts, apart from $o(Q^3)$ deletions. We can also allow $o(Q^3)$ cross edges outside the incidence restriction, since they can be removed at lower-order cost. Assume the combined density is bounded below by a positive constant and the graph satisfies the [paired condition](paired-vertices.md).

Assign an ambient point $\pi(b_0)$ to each singleton line $b_0$. Every singleton neighbor of $b_0$ is a line through $\pi(b_0)$. Several centers may be assigned the same pencil. The internal paired edges are unrestricted.

Fix $\epsilon>0$ and count only centers of internal degree at least $\epsilon Q$. All other centers contribute $O(\epsilon Q^3)$ to the internal degree sum. There are $O_\epsilon(1)$ counted centers in any pencil. Their neighborhoods each contain at least $\epsilon Q$ lines from a pencil of size at most $Q+1$, and no pair of lines can occur in two such neighborhoods since the singleton graph is quadrilateral-free.

If $\pi(b_0)$ is a retained point of $X$, each of its two copies is adjacent to at most one singleton neighbor of $b_0$. Otherwise that copy and $b_0$ have two common singleton neighbors, forming a forbidden quadrilateral. All other incidences from the copies to the singleton neighbors of $b_0$ must have been deleted. Each deleted incidence is charged to at most $O_\epsilon(1)$ counted centers, by the multiplicity bound. Thus the counted centers assigned to points of $X$ contribute only $o(Q^3)$ to the internal degree sum.

For each remaining pencil, the counted neighborhoods have pairwise intersections of size at most one. Their total size is at most the number of lines of $B$ through that point plus $O_\epsilon(1)$, by the union bound with pairwise intersections subtracted. Sum over points outside $X$ and use [ambient incidence mixing](plane-incidence-spectrum.md#properties-of-the-ambient-incidence-matrix). The internal degree sum is at most $(1-a)bQ^3+O(\epsilon Q^3)+o(Q^3)$. Letting $\epsilon$ tend to zero gives

```math
 e(B)\le\tfrac12(1-a)bQ^3+o(Q^3).
```

## Optimizing the bound

If $a+b\lt1$, the [affine cross-support bound and its operator-norm extension](affine-cross-sharpness.md#extension-to-other-cross-supports) apply. The rest of the proof concerns $a+b\ge1$. If either limiting density vanishes, the cross term is lower order and the leading coefficient is at most $1/2$. Otherwise write $v,u$ for the mean normalized internal degrees in the paired and singleton parts in units of $Q$. The cross degree vectors concentrate around $bQ,2aQ$ by incidence mixing. The $o(Q^3)$ deletions do not affect this concentration in normalized mean square, since available degrees are at most $Q+1$ per part before duplication. The [same-side paired moment and mixed moment](mixed-codegrees.md#three-moment-bounds), together with the pencil bound, give

```math
 v\le\sqrt{2a(1-b)},\qquad u\le 1-a,\qquad v+u\le1.
```

The leading edge coefficient is $(av+2ab+bu/2)/(2a+b)^{3/2}$. Use $t=a/b$. By the [restricted moment bound](affine-coordinate-masks.md#optimizing-with-the-deletion-bound) when the physical singleton fraction is at most $11/29$, it suffices to treat $0\le t\le9/11$. The ambient constraints give $1/(1+t)\le b\le1$.

For $t\le7/20$, use $v\le1-u$. Since the singleton term then has nonnegative weight, the coefficient is at most

```math
 \frac{1/(2\sqrt b)+(3t/2+t^2)\sqrt b}{(1+2t)^{3/2}}.
```

As a function of $b$, this is maximized on the interval at an endpoint. The derivative of $A/\sqrt b+C\sqrt b$ has the sign of $Cb-A$, so it cannot change from positive to negative on $b>0$. At $b=1/(1+t)$ the coefficient is the [partial duplication expression](affine-bilinear-templates.md#optimizing-the-edge-count) and is at most $L$. At $b=1$ the expression simplifies to $(1+t)/(2\sqrt{1+2t})$, which increases with $t$. Its square at $7/20$ is $729/2720\lt(5179/10000)^2$.

For $7/20\le t\le9/11$, use the minimum of the following two numerator bounds, with denominator $((1+2t)b)^{3/2}$. The two individual degree caps give

```math
 tb\sqrt{2tb(1-b)}+2tb^2+b(1-tb)/2.
```

The mixed-degree cap gives an alternative numerator $tb+2tb^2+(1/2-t)b(1-tb)$ when $t\le1/2$, and $(t-1/2)b\sqrt{2tb(1-b)}+2tb^2+b/2$ when $t\ge1/2$. The [exact interval verifier](verify-pencil-bound.py) bounds the minimum of the two coefficient estimates by $5179/10000\lt L$. It subdivides the two rectangles, intersects each box with the endpoint consequence of $b\ge1/(1+t)$, and accepts only boxes on which the upper bound is below the target. Square roots are enclosed by integer squaring, so the calculation covers every real point of the parameter range. Run it with Python 3 from this directory.

The partial duplication graph has its singleton neighborhoods assigned by the same polarity as the cross incidence and satisfies this class, attaining $L$. Singleton neighborhoods that are spread across several pencils remain open.
