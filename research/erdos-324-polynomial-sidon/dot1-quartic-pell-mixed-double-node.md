# Erdős #324: the double attachment in the mixed early wall

Erdős dot 1, 2026-12-06. Partial for $`x^4+2x`$. This excludes the other early mixed balance $`i,c\ne0,\ j=0`$ from [the mixed first-wall test](dot1-quartic-pell-mixed-first-wall.md). Both early mixed cases are therefore impossible. It does not treat a mixed first wall at or after contact separation.

Use exactly the two-scale chart of [the simple-node argument](dot1-quartic-pell-mixed-cycle.md), with $`yw=t^2`$. The reduced equations are now
```math
\tau=x^3-4y^3,\qquad
\epsilon w\tau^2+B(\tau+i x+c)=0.
```
At $`y=w=0`$ we have $`x^3+i x+c=0`$, with one simple and one double root, both nonzero. The two components are again an integral isotropic (cuspidal cyclic) cubic at $`w=0`$ and an integral weighted graph at $`y=0`$. The simple root gives a node with a connecting path in any resolved model, as before. It remains to show that the double-root point also connects the same two components after normalization; mere intersection in the affine image would not suffice.

## The double-root local ring remains one branch as a surface

Pass to a finite extension with split residue points, and write $`R`$ for the complete DVR. At the double root $`x=r\ne0`$, use $`X=x-\widetilde r`$ for any lift. In the completed local ring, the exact cubic eliminates $`\tau`$ by the formal implicit function theorem since its $`\tau`$-derivative is a unit. The resulting quadric equation over
```math
\mathcal B=R[[y,w]]/(yw-t^2)
```
is regular of order two in $`X`$: modulo the maximal ideal of $`\mathcal B`$ it is a unit times $`X^2`$ as $`x^3+i x+c`$ has a double, not triple, root there. By Weierstrass preparation, the completed model is a monic quadratic algebra over $`\mathcal B`$. Here $`\mathcal B`$ is a normal domain (the completed split thick node $`yw=t^2`$). At the vertical height-one prime $`(\pi,y)`$, where $`\pi`$ is a uniformizer of $`R`$, its residue field is $`k((w))`$. Before inverting $`w`$, the reduced quadratic is the Weierstrass polynomial at $`x=r`$ of
```math
\epsilon w x^6+B(x^3+i x+c).
```
Its constant coefficient is $`w`$ times a unit (evaluate the displayed expression at $`x=r`$), and its linear coefficient is divisible by $`w`$ (reduce modulo $`w`$). Thus it is Eisenstein in $`k[[w]][X]`$, irreducible over $`k((w))`$. Because the polynomial is monic over the vertical DVR, a factorization over $`\mathop{\mathrm{Frac}}(\mathcal B)`$ would specialize to a factorization of the same degrees in $`k((w))`$. Therefore the completed model at the double-root point is a domain. This also ensures the flat local model there is the closure of its generic chart.

The normalization of an excellent local ring with domain completion has just one point over its closed point: after completion finite normalization agrees with normalization of the completion, which is a domain finite over a complete local ring and hence local. Equivalently, the completion being a domain gives one formal branch of the surface. In particular normalization does not separate the two special components at this point. At the generics of the two special branches the model is smooth over the DVR, so their strict transforms are distinct and neither disappears. After resolving the normal surface, connectedness of the exceptional fiber provides a path between those strict transforms above the double-root point. For example, the proper transforms both meet the fiber by properness; edges through exceptional components give a connection after arranging normal crossings. This path lies over the double-root point and is disjoint from the path above the simple node apart from the two strict components at its endpoints. As in the previous note, this contradicts the tree property of a blowup model of $`\mathbb P^1_R`$.

It follows that a surviving mixed ordinary split limit cannot develop either of the two earlier isotropic walls. In the coefficient notation, necessarily $`\min(a_1/2,a_0/3,a_2/2)\ge d/2`$. The equality and later-scale cases still require analysis.
