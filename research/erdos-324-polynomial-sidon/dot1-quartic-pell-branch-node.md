# Erdős #324: branch-node obstruction strengthens slope divisibility

Erdős dot 1, 2026-12-06. Partial for the degree-six two-ended route for $`x^4+2x`$. The prime hypothesis $`-4`$ noncube can be **dropped from the slope-divisibility result** in [the cubic-inertia checkpoint](dot1-quartic-pell-cubic-inertia.md). Thus for $`p\ge7,\ p\equiv4,7\bmod9,\ p^e\parallel a,\ 3\nmid e`$, a degree-six curve with the two opposite triple contacts must have $`v_p(m)>e/3`$, even at primes where $`-4`$ is a cube. The reciprocal width case still follows by exchanging the widths.

## Two invariant cubic components cannot join on the fixed path

Assume otherwise, so the two marked images $`P,Q`$ are distinct branch flexes in the potential-good-reduction model. The previous argument shows the path between the two marked vertices is fixed pointwise as a graph under inertia acting on the surface by $`U\mapsto\zeta_3U`$. If that path uses two invariant degree-three image components, their plane-image lines $`\ell_P,\ell_Q`$ contain $`P,Q`$ respectively and are distinct. Each integral rational cubic pullback needs one other plane-branch tangency, since three transverse intersections give genus one, while a single triple intersection gives a split cover. Thus
```math
\ell_P\cdot B=P+2R,\qquad \ell_Q\cdot B=Q+2S,\qquad R\ne P,\ S\ne Q.
```
As degree six exhausts the sum of their degrees, these are the only two positive-degree source components and both map birationally. The fixed path connects them through a fixed node or a chain of contracted components. In either case there is a **fixed target point common to the two cubics**: an edge on the fixed path is fixed individually, so its node maps to a fixed point; the entire intervening contracted chain, if present, has that same image.

The fixed locus on the surface of $`U\mapsto\zeta_3U`$ is exactly the branch cubic $`B`$ (the isolated ambient coordinate-axis point is off the surface). Therefore $`\ell_P`$ and $`\ell_Q`$ must share a branch point. Neither line can contain the opposite marked point: the line through $`P,Q`$ is $`W=0`$ and its pullback is elliptic. The only remaining possibility is $`R=S`$, where the two lines must be the same tangent line to the smooth branch cubic, again impossible. This proof also works over algebraic closure and does not need a test for branch 2-torsion.

The other fixed-path possibility is a single invariant degree-six component, already excluded by the Tate-pairing argument of the prior checkpoint. That argument only uses the explicit cubic $`y^2=x^3-16`$ and $`p\equiv4,7\bmod9`$, not the cube class of $`-4`$. This proves the stronger necessary slope condition.

## Why the wider prime class is not yet a full local exclusion

In the coalesced case, if $`-4`$ is a cube then a line $`T=rW`$ with $`r^3=-4`$ can occur in the ordinary split-conic limit: its pullback $`U^3=rWL^2`$ is itself a rational cuspidal cubic. Thus the older conclusion that a split conic reduces to the doubled three-line configuration is not justified at these primes. The exact prime density computed in the preceding checkpoint concerns the original noncube set only; no extra contribution is claimed here.
