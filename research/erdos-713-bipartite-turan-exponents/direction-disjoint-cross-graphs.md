# Direction-disjoint cross incidence

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), a cross construction using quadratic functions of the first coordinate also fails to attain the [constant-degree upper bound](linear-codegree-stability.md). The obstruction reduces it to the [incidence completion theorem](plane-incidence-spectrum.md). More general direction-disjoint configurations give a construction problem outside the quadratic case.

## The model

Take a prime field $\mathbb F_Q$ and two sets $U,V\subseteq\mathbb F_Q^2$. One side consists of $(u,y)$ for $u\in U$, $y\in\mathbb F_Q$, and the other of $(v,z)$ for $v\in V$, $z\in\mathbb F_Q$. Join them when

```math
 y+z=u\mathbin{\cdot}v.
```

For the paired construction, double the vertices on the $U$ side. Allow arbitrary deletions of the available cross edges and arbitrary internal graphs subject to the paired condition.

The available incidence matrix is quadrilateral-free exactly when

```math
 (u-u')\mathbin{\cdot}(v-v')\ne0
 \quad\text{for all distinct }u,u'\in U\text{ and }v,v'\in V.
```

Indeed, for a quadrilateral the four equations imply this dot product vanishes. Two same-side vertices with the same $u$ and different second coordinates cannot share a neighbor, and the corresponding fact holds on the other side. Conversely given a vanishing dot product for distinct first coordinates on both sides, choose one second coordinate freely and solve for the other three. The fourth edge equation then holds. In particular $|U|,|V|\le Q$ when both sets have at least two points, by injectivity of projection in any fixed difference direction of the other set.

If one set lies on a line, the incidence is a restriction of ordinary affine incidence. For example, write $v=v_0+mt$ on a line in $V$. Subtract $u\mathbin{\cdot}v_0$ from the second coordinate at $u$ and use $u\mathbin{\cdot}t$ as its first coordinate. This projection is injective by the dot-product condition. The equation becomes the affine rule. The same argument applies to a line in $U$. Also, if $V$ can be extended to size $Q$ while preserving the dot-product condition, the enlarged incidence graph has $|U|Q$ rows, $Q^2$ columns and row degree $Q$. It is one of the rectangular parents excluded by the incidence completion theorem.

## Quadratic graphs of first coordinates

Now let $`U=\{(x,x^2):x\in S\}`$ for $S\subseteq\mathbb F_Q$. The $V$ coordinates give quadratic functions of $x$ whose free term is the second coordinate $z$. We suppose the available incidence graph satisfies the dot-product condition. For $x\ne x'$ in $S$, its difference direction is $(1,x+x')$. Thus the directions in $V$ avoid every direction perpendicular to $(1,h)$ for $h\in S\mathbin{\dot+}S$, the restricted sumset of two distinct members. These prohibited directions are all distinct. Dias da Silva and Hamidoune's restricted sum theorem gives $|S\mathbin{\dot+}S|\ge\min(Q,2|S|-3)$. If $V$ is noncollinear, Szőnyi's direction theorem gives at least $(|V|+3)/2$ directions for $V$. [Dias da Silva–Hamidoune](https://doi.org/10.1112/blms/26.2.140) · [Szőnyi](https://doi.org/10.1006/jcta.1996.0042)

The two direction sets occupy at most $Q+1$ positions together. If the restricted sumset reaches $Q$, a noncollinear $V$ is impossible. Otherwise

```math
 4|S|+|V|\le 2Q+5
```

is necessary for noncollinear $V$.

Now suppose a sequence in the paired model approaches the constant-degree bound at $61/100\le r\le5/8$. Write $a,b$ for the limiting values of $|U|/Q,|V|/Q$. Nonzero limiting densities are required, since otherwise the cross edge contribution vanishes at leading order and both internal graphs are quadrilateral-free. The singleton fraction gives $a/b=(1-r)/(2r)$. The available row degree is $bQ+o(Q)$, so the actual limiting normalized cross degree $w$ satisfies $w\sqrt{2a+b}\le b$, hence $\rho=w^2/r\le b$. From the constant profile, $\rho\ge0.936$. Therefore

```math
 4a+b=b(2/r-1)\ge0.936\,(2/(5/8)-1)>2.
```

This forces $V$ to be collinear for all sufficiently large orders. The incidence is then an affine restriction, which is excluded even after arbitrary cross-edge deletions. The proof allows the set of coefficients $V$ to grow with the field, and does not restrict the pairings or the internal graphs beyond the paired condition.

## A noncollinear incidence with a completion

The same direction argument does not force collinearity for reciprocal coordinates. For instance take odd $Q$, a nonempty $S\subseteq\mathbb F_Q^\times$ in one quadratic character class, and use $`U=\{(x,x^{-1}):x\in S\}`$. For a fixed distinct pair, the difference vector is $(x-x')(1,-1/(xx'))$, with $xx'$ always a square. On the two coordinate axes choose the points $(m,0)$ with $m$ a nonzero square, the points $(0,t)$ with $-t$ a nonsquare, and the origin. Their union is a set $V$ of size $Q$. Differences within an axis are nonorthogonal to the vectors from $U$. For differences between the axes, vanishing would require $m=-t/(xx')$, impossible by the character choices. Thus both first-coordinate sets can be noncollinear. The resulting cross graph, or any mask of it, still has the rectangular completion given by this full $V$, so the completion obstruction applies.

A direction-disjoint construction aimed at the constant-degree upper bound must avoid such a completion. The quadratic graph argument uses the large restricted sumset and leaves other first-coordinate configurations open.
