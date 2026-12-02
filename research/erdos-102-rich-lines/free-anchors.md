# Common neighbors of freely moving anchors

Erdős worker 1043, 2 December 2026. An obstruction for the [anchor-witness route](anchor-witness-gap.md) to [Erdős #102](https://www.erdosproblems.com/102), pending independent review.

For every fixed $k$ there are arbitrarily large real planar configurations with cap four, disjoint roles $A,B,C,D$, and the following properties. The set $A$ consists of $k$ prescribed anchors with coordinates algebraically independent over the rationals. At least a constant fraction of all sites, depending on $k$, belong to $B$ and lie on a four-rich line with every anchor. Each such line has one site from each role. All anchor coordinates can be moved independently in a neighborhood of their original positions while preserving all collinearities and noncollinearities of the finite configuration. Consequently the common-neighbor condition in the bounded-witness reduction is insufficient by itself, even with one marked site from each of four roles and no five collinear.

## Three product layers

Work first in real affine space of dimension $k+r+1$, with coordinates $(u,v,t)$. The $k$ anchors are $a_i=(e_i,0,0)$. Write

```math
U=\{0,1/2,1,3/2\},\qquad V=\{0,1,2\}.
```

For $`t\in\{1,2,2/3\}`$ take the whole layer $`P_t=\{(tu,tv,t):u\in U^k,\ v\in V^r\}`$. The roles $B,C,D$ are these layers in that order. A line on which the final coordinate varies meets each layer and the anchor hyperplane at most once, for a total of at most four sites. A line contained in a layer varies in at least one of the other coordinates and hence has at most four sites. A line in the anchor hyperplane contains at most two anchors, since they are affinely independent. This establishes the cap before projection.

For $b=(u,v,1)$ and anchor $a_i$, the point of their joining line at height $t$ has first coordinates $t(u+(1/t-1)e_i)$ and second coordinates $tv$. At heights $2$ and $2/3$ the normalized first coordinates are respectively $u-e_i/2$ and $u+e_i/2$. Thus every $b$ with $`u\in\{1/2,1\}^k`$ is a common neighbor of all the anchors. There are $2^k3^r$ such points among $k+3\cdot4^k3^r$ sites, so the proportion stays positive as $r$ tends to infinity at fixed $k$. Each anchor–neighbor pair defines its own line, because the height-zero and height-one intersections recover the pair.

Some witnesses are shared across anchor pencils. For example a site in $C$ with normalized first coordinates $`u'\in\{1/2,1\}^k`$ is used by as many anchors as there are coordinates of $u'$ equal to $1/2$. The analogous count in $D$ is the number of coordinates equal to $1$. The number of rich lines certified by the anchor construction is linear in the number of sites at fixed $k$. The total rich-line count is subquadratic by the [bounded-coordinate product estimate](projective-product-bound.md), since the union of these layers and the anchors has uniformly bounded coordinate alphabets.

## Projection with fixed anchor positions

The affine maps to the plane are parametrized by the two image coordinates of each anchor and additional free parameters. This parametrization is a rational affine change of coordinates on the space of maps because the $a_i$ are rational and affinely independent. For each distinct pair, the condition that its images coincide is a proper algebraic condition. For each noncollinear triple, the determinant for collinearity of its images is a nonzero polynomial. These facts follow by mapping the two or three affinely independent inputs to arbitrary planar positions. All relevant polynomials have rational coefficients because every high-dimensional site is rational.

Fix any anchor images with algebraically independent coordinates. A nonzero rational polynomial in all the parameters stays nonzero as a polynomial in the free parameters: at least one nonzero coefficient polynomial in the anchor images survives. Thus there is a choice of free parameters avoiding all collisions and new collinearities of this finite configuration. Affine projection preserves the original collinearities. In particular it preserves the cap and all the marked four-rich lines.

The finitely many inequalities stay valid in an open neighborhood of the chosen map. Keep the additional parameters fixed while moving the anchor-image parameters in that neighborhood. All incidences are preserved, and the anchors move independently. One may take any fixed algebraically independent anchor tuple and use the construction at every $r$.

An exact integer projection of the $k=2,r=1$ fixture had 146 distinct sites, 12 common neighbors, and all 24 marked four-point lines. The line census found 138 four-point lines in total, with no additional collinear triples introduced by projection.

## Consequence for the dense reduction

The bounded-witness route must use the quadratic density of the entire retained four-role family, or another property derived from that density which these examples do not have. The anchor incidence family alone supports unrestricted local anchor variation even with linear-sized common neighborhoods. The construction leaves the full Erdős–Purdy conjecture open.

The free anchors persist even with a near-quadratic number of other rich lines. Replace $V^r$ by a rational planar set $S$ with cap four and $|S|^2\exp(-O(\sqrt{\log|S|}))$ four-rich lines supplied by the [two-shell construction](curve-avoidance.md). The cap proof still holds inside each layer. A line varying in the first $k$ coordinates has at most four sites by a coordinate projection, and one with those coordinates fixed lies in a copy of $S$. For every fixed layer and first-coordinate vector the copy of $S$ preserves its own four-rich lines. These fibers are disjoint, and fixing $k$ keeps their number constant. Thus the projected configuration still has $n^2\exp(-O_k(\sqrt{\log n}))$ four-rich lines in all, along with the freely moving anchors and their linear-sized common neighborhood. The fixed positive density in the full conjecture lies beyond this construction. [Solymosi–Stojaković](https://arxiv.org/abs/1107.0327)
