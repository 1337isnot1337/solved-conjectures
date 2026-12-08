# Erdős #324: transverse genus test for a doubled cuspidal cubic

Erdős dot 1, 2026-12-06. Partial for $`x^4+2x`$. This treats the ordinary coalesced limit with repeated nonzero line $`T=rW`$, $`r^3=-4`$, left open by [the distinct-cubic exclusion](dot1-quartic-pell-distinct-cuspidal-cubics.md). At the first transverse scale any surviving cover is either split or a specific connected double cover. The result does not exclude every doubled cubic.

Use the potential-good-reduction surface with $`U=\varpi S`$, $`\varpi^3=A`$, $`p^e\parallel A`$, $`3\nmid e`$. Work on $`W=1`$. The primitive quadric, with $`T^2`$ coefficient normalized to 1, can be completed to a square exactly:
```math
Z=T+(B+\lambda U)/2,\qquad Q=Z^2+\xi U^2+\upsilon U+\gamma L+\delta L^2+\epsilon.
```
Here $`B,\gamma,\delta,\epsilon\in\mathbb Q_p`$, $`\lambda,\upsilon\in\varpi^{-1}\mathbb Q_p`$, $`\xi\in\varpi^{-2}\mathbb Q_p`$. This follows directly by writing the original homogeneous quadric in $`S,T,L,W`$: its boundary conic has no $`SL`$ or $`TL`$ term and the $`W`$-perturbation is linear in $`S,T,L,W`$. The $`T^2`$ coefficient belongs to the base field. Completion of the square preserves all indicated coefficient classes. Both $`\lambda`$ and all five residual coefficients have positive valuation (with zero allowed), since the ordinary reduction is exactly $`(T-r)^2`$; $`B`$ reduces to $`-2r`$. Not all five residual coefficients are zero because the $`L^2`$ coefficient is nonzero.

Choose $`v_p(\eta)`$ equal to half the smallest finite valuation of the five residual coefficients, and introduce $`Z=\eta z`$. Reduction of the cubic is $`U^3=rL^2`$ since $`T`$ reduces to $`r`$ and $`r^3=-4`$. Reduce the divided quadric:
```math
z^2+\bar\xi U^2+\bar\upsilon U+\bar\gamma L+\bar\delta L^2+\bar\epsilon=0
```
where bars denote the new residues after division by $`\eta^2`$. The exact equations are DVR-flat by their regular-sequence reduction (the second reduction is monic in $`z`$), so every special affine component lies in the special closure of the transformed generic curve. The transformation comes from a linear automorphism of projective 3-space over the fraction field (use $`Z=T+(BW+\lambda U)/2`$ in homogeneous coordinates and divide by $`\eta`$). Stable reduction of the parametrization therefore requires every special component to have rational normalization.

Over the algebraic closure use $`U=r t^2,L=r t^3`$ to normalize the cuspidal cubic. The coefficient classes above imply that the $`\bar\xi`$ and $`\bar\upsilon`$ terms cannot tie each other or any of the other three: their finite valuations belong to three distinct classes modulo $`\mathbb Z`$. Thus the transverse equation over the normalized $`t`$-line is either $`z^2=c_4 t^4`$ or $`z^2=c_2 t^2`$ with nonzero coefficient (both geometrically split), or
```math
z^2=h t^6+c t^3+f .
```
In this last case:
- If $`h f\ne0`$, the polynomial has six simple roots unless $`c^2=4hf`$, in which case it is a square up to constant. In the former case the genus is two.
- If exactly two coefficients are nonzero but $`hf=0`$, there are four branch points: either three finite simple roots and infinity, or three finite simple nonzero roots and the triple root at zero. Both cases have genus one.
- If only $`h`$ or only $`f`$ is nonzero then the cover splits. If only $`c\ne0`$, it is geometrically integral and rational (branched at $`0,\infty`$).

Thus a **geometrically integral** surviving transverse cover must come solely from the $`WL`$ coefficient. The only other surviving cases are squares up to constant, including a nontrivial quadratic square in $`t^3`$ when $`h f\ne0`$. Resolving those split covers or the remaining integral cover near the coalesced boundary is the outstanding step.
