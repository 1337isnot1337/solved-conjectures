# A one-site replacement bounds hull sides at finite multiplicity

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This bypasses the fixed-end obstruction to moving the full roof chain: remove one roof vertex and replace it strictly inside the available region.

**Theorem.** In every sufficiently large finite-multiplicity exact optimizer, every consecutive hull side has length strictly less than five. Consequently such an optimizer has $`\Theta(D)=\Theta(\sqrt n)`$ hull vertices and at least $`D/5`$ diameter pairs. In particular this improves the earlier $`\Omega(n^{1/4})`$ lower bound on diameter pairs at finite-multiplicity orders. This is not a lower bound on the number of optimizers.

## An empty-triangle replacement

Suppose a unit-separated packing has a hull side $`[0,\ell]\times\{0\}`$ with no site in its relative interior, and a site $`p=(x,h)`$ with $`h>0`$, $`m=\min(x,\ell-x)\ge2`$. Suppose the open triangle with vertices the side endpoints and $`p`$ contains no site. Let $`q=(x,0)`$. Then $`q`$ is at distance **strictly greater** than one from every site other than $`p`$.

To prove this, suppose another site $`y=(x',y_2)`$ has $`|q-y|\le1`$. It lies in the supporting half-plane $`y_2\ge0`$, and $`|p-y|\ge1`$. Subtracting the squared distances yields
```math
             |p-y|^2-|q-y|^2=h^2-2hy_2\ge0,
```
so $`0\le y_2\le h/2`$ and $`|x'-x|\le1`$. In fact if $`y_2>0`$, $`|x'-x|<1`$. At such an $`x'`$, the upper edge of the empty triangle has height at least $`h(1-|x'-x|/m)>h/2`$. Hence $`y`$ would lie strictly inside the triangle. If $`y_2=0`$, it would instead lie in the relative interior of the hull side. Both are impossible, proving strict separation from all remaining sites.

Since there are finitely many sites, strict separation persists for an open set of replacement positions just inside the triangle near $`q`$. Keeping $`X\setminus\{p\}`$ and any of these positions produces a packing in the same hull. At an exact optimizer all these packings have exactly the minimum diameter. They are infinitely many up to isometry: the distance to any one fixed remaining site takes infinitely many values in the open set, whereas each unlabeled isometry class has finitely many possible pair distances.

## Find the empty triangle on a long side

At finite multiplicity every hull site is an extreme vertex by [hull endpoint density](hull-endpoint-density.md). For large $`D`$ no diameter is a hull side: the midpoint of every diameter lies in the deep interior by the [near-disk rim argument](diameter-crossing-free-rim.md). The [convex contact lifting](contact-lifting-and-diameter-roof.md) makes the face adjacent to a nonunit side convex, and [boundary-face separation](boundary-contact-face-separation.md) says this face borders no other nonunit hull side. Hence above the open base interval its upper roof consists solely of unit edges. A convex face has no sites strictly inside, since it is a face of the contact graph augmented by the hull cycle.

If $`\ell\ge5`$, the interval of abscissae $`[2,\ell-2]`$ has length at least one. It contains the abscissa of a roof vertex: otherwise its whole closed interval would lie strictly inside the horizontal projection of one roof edge, but a unit edge projects to length at most one. The vertex has height $`h>0`$, because over the interior of a face's base the upper graph is strictly above the base. The triangle from that vertex to the endpoints lies in the convex contact face; its open interior is strictly inside the face, so it is empty. The replacement gives infinitely many exact optimizers, contradicting finite multiplicity.

Finally $`P(K)\ge2D`$, by the two hull boundary paths between any diametral endpoints. Since every side has length less than five, $`m>2D/5`$. Every hull site is a diameter endpoint, so at least $`m/2>D/5`$ diameter pairs are needed. Also $`m\le P(K)\le\pi D`$ by unit separation and Cauchy's formula, and $`D\asymp\sqrt n`$ by elementary packing bounds. This yields the stated orders.

More locally, even on a side of length below five, **no roof vertex may project at distance at least two from both ends** in a finite-multiplicity optimizer. The still-open regime has bounded hull side lengths, many diameters, and no identified movable site or alternative exact optimizer. The full conjecture remains unresolved.
