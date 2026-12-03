# Long hull-side roofs force quadratic contact-stress contrast

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This uses the [shallow contact strip](long-hull-side-contact-strip.md) to quantify the stresses on a boundary chain without assuming a lattice.

Consider a sufficiently large finite-multiplicity optimizer and a nonunit hull side of length $`\ell`$, with $`\ell`$ sufficiently large. Use the contact face's upper roof over the middle third of the side. For any equilibrium stress positive on every unit contact, there is a central roof subchain with $`\gg\ell`$ vertices and the following properties. The weights on the roof edges are all comparable to one number $`T>0`$. At at least a fixed positive fraction of the chain vertices, **every** contact not on the two incident roof edges has weight $`O(T/\ell^2)`$. At each such vertex there is at least one of these other contacts.

Consequently the contact-weight contrast of every proper stress is $`\gg\ell^2`$. In particular a uniform bound on stress contrast would bound the lengths of all nonunit hull sides. No such stress bound is assumed or established here.

## A long roof with small slopes

In coordinates with the side $`[0,\ell]\times\{0\}`$, the concave roof graph has $`0<f\le2`$ away from the two ends by the strip proof. Concavity, comparing with points whose abscissae are $`\ell/6`$ and $`5\ell/6`$, bounds the slopes on the middle third by $`O(1/\ell)`$. The covering argument of the strip proof supplies roof vertices within horizontal distance one of any base abscissa farther than one from the ends. Choose a chain between two such vertices near $`\ell/3+2`$ and $`2\ell/3-2`$. It has length $`\gg\ell`$ in projection, so with unit edges it has $`\gg\ell`$ vertices. Its nonbase roof edges are all unit because the face borders only one nonunit hull side.

These roof vertices are strictly inside $`K`$. Indeed, the center of the inscribed disk of radius $`D/2-O(\sqrt D)`$ used in the [rim estimate](diameter-crossing-free-rim.md) has height at least $`D/3`$ above the base line. Its horizontal distance from either base endpoint is at most $`D`$, because the center is in $`K`$. Connect it to the appropriate endpoint to obtain, at any middle-third abscissa, a point in $`K`$ of height at least $`\ell/9`$. Since the roof has height at most two there, it lies strictly below the upper boundary and above the base. In particular these vertices have no incident diameters.

At a roof vertex, all nonroof unit contacts leave the face through its upper angular sector. They have directions at angular distance at least $`60^\circ`$ from each of the two roof directions, by unit separation. As the roof directions are within $`O(1/\ell)`$ of opposite horizontals, all the nonroof unit vectors consequently have vertical component at least $`1/2`$ for sufficiently large $`\ell`$. There is at least one nonroof contact at each interior vertex: the [hull endpoint argument](hull-endpoint-density.md) shows that an interior site must be in the plane interior of the convex hull of its contact neighbors.

## Resolve the forces along the chain

Index the roof edges in increasing abscissa. Write their slopes as $`s_i`$, stress coefficients as $`\lambda_i>0`$, and horizontal forces as $`T_i=\lambda_i\Delta x_i>0`$, so the edge's upward force in the forward direction is $`T_i s_i`$. At the vertex between edges $`i-1,i`$ let $`(U_i,V_i)`$ be the sum of the weighted nonroof direction vectors. Then $`V_i>0`$, $`|U_i|\le2V_i`$, and the sum of nonroof weights is at most $`2V_i`$. Equilibrium gives
```math
   T_i-T_{i-1}=-U_i,\qquad
   V_i=T_{i-1}s_{i-1}-T_i s_i
      =T_{i-1}(s_{i-1}-s_i)+U_i s_i .
```
As $`|s_i|=O(1/\ell)`$, the last term has absolute value at most $`V_i/2`$ for large $`\ell`$. This gives the local formula $`V_i\asymp T_{i-1}(s_{i-1}-s_i)`$, in particular a strict roof turn at each interior vertex.

Summing the middle expression telescopes, so $`\sum_i V_i\le (C/\ell)(T_{\rm first}+T_{\rm last})`$. The total variation of the $`T_i`$ is at most $`2\sum_i V_i`$, and hence for large $`\ell`$ all $`T_i`$ are comparable to $`T=T_{\rm first}`$. Since unit edges of slope $`O(1/\ell)`$ have $`\Delta x_i=1-O(\ell^{-2})`$, the same holds for their actual stress coefficients. The total nonroof weight over the vertices is $`O(T/\ell)`$, and there are $`\gg\ell`$ vertices. At least half have total nonroof weight $`O(T/\ell^2)`$. This proves the contrast estimate and prevents a uniform positive lower bound on contact weights after normalizing the largest contact weight to one along configurations with unbounded side lengths.

The obstruction is in the stress distribution, not a proof of flexibility: a finite optimizer could have large weight contrast, and the estimate does not require or imply that arbitrarily long hull sides exist.
