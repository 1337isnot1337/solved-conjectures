# Erdős #324: a cycle excludes one mixed early-wall balance

Erdős dot 1, 2026-12-06. Partial for the degree-six two-ended mechanism of $`x^4+2x`$. This excludes the $`j,c\ne0,\ i=0`$ branch of [the mixed first-wall test](dot1-quartic-pell-mixed-first-wall.md). Its plane cubic can be rational, but the transition between its two scales would force a cycle in the reduction graph of a rational curve.

Assume the notation and hypotheses of that test. Thus $`u=a_0/3=a_2/2<d/2`$, $`a_1/2>u`$, $`B\ne0`$, and $`j^3=27c^2`$. Choose $`t`$ of valuation $`u`$. In the isotropic coordinates $`U=tx,W=ty,L=1,T=kU+t^3\tau`$, retain also the inverse weighted coordinate $`w=t^2/y`$, so
```math
yw=t^2.
```
After multiplying the quadric by $`s^6/t^4`$, divide by $`y`$ on the generic chart $`W\ne0`$, extending via this new relation. Every term remains integral: the three boundary valuations are at least $`2u`$, and $`t^2/y=w`$. The boundary reduces, up to unit and sign, to $`w\tau^2`$, with the lower Taylor orders vanishing since $`2u<d`$. The coefficients of $`\tau,y,1`$ coming from the affine perturbation reduce to $`B,Bj,Bc`$, respectively. Thus the special equations are, with a fixed nonzero scalar $`\epsilon`$ for the boundary sign and normalization,
```math
yw=0,\qquad \tau=x^3-4y^3,\qquad
\epsilon w\tau^2+B(\tau+j y+c)=0.
```

There are two integral special components in this chart:
- With $`w=0`$, the cyclic cubic $`x^3=4y^3-jy-c`$. The right side has a simple and a double root because $`j,c\ne0`$ and the cubic discriminant vanishes. In particular it is not a cube, and the component is geometrically integral.
- With $`y=0`$, the graph $`\epsilon w x^6+B(x^3+c)=0`$; $`c\ne0`$ forces $`x\ne0`$, so this is integral.

These two components meet at **three distinct nodes**, one for each $`x^3=-c,\ y=w=0`$. Indeed the two exact equations other than $`yw=t^2`$ have a unit Jacobian in $`x,\tau`$ at every such point, since after eliminating $`\tau`$ the derivative is $`3B x^2\ne0`$. Consequently the model there is étale over the node $`yw=t^2`$. This also proves flatness and normality near each node, with each branch occurring multiplicity one.

For clarity, these nodes constrain the normalized generic curve, not just its possibly singular image. After a finite base extension make the components and nodes split and the genus-zero normalization isomorphic to $`\mathbb P^1`$. Compactify the flat generic closure of the displayed affine model and normalize the total space; the three normal nodal charts are unchanged. Resolve their thicknesses $`yw=t^2`$ to chains between the strict transforms of the two components. The three chains are disjoint apart from their endpoints, lying over distinct points. One may resolve the remaining surface singularities and use a common regular model dominating this resolved model and $`\mathbb P^1_R`$; the common model can be obtained from $`\mathbb P^1_R`$ by point blowups resolving the rational map to the projective resolved model. These are the standard [surface resolution](https://stacks.math.columbia.edu/tag/0BGJ) and [two-dimensional model comparison](https://stacks.math.columbia.edu/tag/0C2R) steps. Equivalently under further domination the three paths persist, by connected fibers of a proper birational map to a normal surface. Point blowups starting from $`\mathbb P^1_R`$ only attach leaves or subdivide edges in the reduced special-fiber graph; they cannot produce a cycle. But already two of the three disjoint paths between the same components form a cycle. This contradicts rationality.

For the other early-wall type $`i,c\ne0,\ j=0`$, the corresponding equation at the attachment locus is $`x^3+i x+c=0`$. It has just one simple root and one double root. The above argument gives a node at the simple root; it does not establish what happens at the double root, where the $`x,\tau`$ Jacobian is not a unit. The mixed case with no early wall is also still open.
