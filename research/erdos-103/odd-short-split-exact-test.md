# An exact odd short-split criterion and five-angle theorem

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This removes the angular product condition from the [short-split positivity theorem](three-terminal-split-positivity.md) for three and five matching cables. For larger odd systems it reduces the entire split-flow obstruction to a single explicit candidate. It is not a resolution of the conjecture.

## One candidate for each ordered geometry

Assume the circular resistance splits have length at most three, and $`m\ge3`$ is odd. Write $`p_i=\mu_i d_i`$, with $`p_{i+m}=-p_i`$, and let
```math
 c_i=\det(p_i,p_{i+1})>0,\qquad
 d_i^\flat=\det(p_i,p_{i+2})>0 .
```
The superscript distinguishes the scalar $`d_i^\flat`$ from the direction vector $`d_i`$. Let $`w_i`$ be the length-three split weight starting at $`i`$, and $`v_i`$ the length-two split weight starting at $`i`$. The two-gap flux is $`d_i^\flat w_i`$, and the one-gap flux is $`c_i(v_i+w_i+w_{i-1})`$. A unit normalized total flux across every gap is therefore equivalent to
```math
 a_i w_i+b_i w_{i-1}\le 1,\qquad
 a_i=c_i+d_i^\flat,\quad b_i=c_i+d_{i-1}^\flat,\qquad w_i\ge0 .
```
Indeed the unused slack divided by $`c_i`$ is $`v_i`$, and equality of the cut fluxes implies conservation. Zero total flux has no nontrivial interval terms and can be omitted. For a fixed geometry this is a compact polytope.

By the domino criterion, a circulation decomposes into winding-one cycles iff $`\sum_i d_i^\flat w_i\le(m-1)/2`$. If any $`w_i=0`$, pair the other $`m-1`$ consecutive indices along a path, using the adjacent inequalities $`d_j^\flat w_j+d_{j-1}^\flat w_{j-1}\le1`$, and the bound follows. If the bound fails anywhere, it fails at a vertex, which must then have all $`w_i>0`$. At a strictly positive vertex all $`m`$ upper-bound constraints must be tight, since fewer than $`m`$ independent active equations allow a two-sided perturbation. The cyclic system has determinant
```math
 \Delta=\prod_i a_i+\prod_i b_i>0
```
for odd $`m`$, by its diagonal and cyclic permutation terms. Thus there is a unique candidate $`w^*`$, given by the cyclic recurrence
```math
 \Delta w_i^*=\sum_{k=0}^{m-1}(-1)^k
      \prod_{\ell=0}^{k-1} b_{i-\ell}\;
      \prod_{\ell=k+1}^{m-1} a_{i-\ell}.
```
Empty products are one. This also follows by iterating $`w_i^*=(1-b_iw_{i-1}^*)/a_i`$ exactly $`m`$ times. A genuine obstruction to winding-one for this balance polytope occurs iff $`w^*`$ is strictly positive and violates the bound. The qualifier “balance polytope” matters: its weights need not come from a planar network, or admit the nonnegative singleton weights necessary for radial equilibrium. Likewise, to prove PSD on this entire polytope, it is enough to check the corrected stress at $`w^*`$ when this candidate is strictly positive: all other vertices have winding-one, the split matrices are affine in $`w`$ and its slack, and the PSD cone is convex.

## An unconditional five-angle certificate for short splits

Define the numerator $`\mathcal N=(m-1)\Delta/2-\sum_i d_i^\flat(\Delta w_i^*)`$. For $`m=3,5`$ it is strictly positive for every ordered geometry, even if $`w^*`$ is not feasible. To see this, make an orientation-preserving linear change so that the first and last weighted directions lie along the positive coordinate axes. This is possible since their ordered determinant is positive. It multiplies all the determinants by the same positive factor, hence scales $`\mathcal N`$ by a positive factor. The remaining rays are inside the positive quadrant. Write
```math
 p_i=u_i(1,t_i)\quad(0\le i\lt m-1),\qquad p_{m-1}=u_{m-1}(0,1)
```
with $`u_i>0`$, $`t_0=0`$, and consecutive slope gaps $`x_j=t_{j+1}-t_j>0`$ for $`0\le j<m-2`$. Each lifted determinant occurring in $`c_i,d_i^\flat`$ is either $`u_i u_j`$ if it uses the vertical final vector, or $`u_i u_j`$ times the sum of the $`x`$'s between the reduced labels. In a wrap the order reverses and the second lifted vector changes sign, giving the same positive expression.

The [exact coefficient checker](verify-short-split-five-angles.js) expands $`\mathcal N`$ using these positive variables and the recurrence above. All coefficients are integers, kept in BigInt with no numerical tolerance. It encodes each exponent in base $`m+1`$, sufficient because each term multiplies $`m`$ determinant factors and each factor is square-free in these variables. For $`m=3`$ it returns one nonzero monomial with coefficient 4; for $`m=5`$ it returns 90 nonzero monomials, all positive, with largest coefficient 6. Run:

```math
 \texttt{node research/erdos-103/verify-short-split-five-angles.js}.
```

Thus the odd bound is strict at the only possible violating vertex, and the winding-one criterion gives PSD for all short splits in these two sizes, with arbitrary angles and multipliers. For $`m=7`$ the same direct expansion has 101 negative coefficients among 2090 nonzero terms. That is a failure of the coefficient check, not a negative evaluation or a counterexample: the variables are positive, and the dangerous vertex must also be feasible.

For an explicit five-direction example outside the older angular product condition, before changing coordinates use $`p_i=(1,t_i)`$ with $`t=(0,1,2,100,200)`$. The products are $`\prod_i d_i^\flat=780159600>62720000=32\prod_i c_i`$. This is exactly the sine-product comparison after cancelling lengths of the weighted vectors. The pure-three candidate has positive coordinates with common denominator $`17653320000`$, and its total $`d_i^\flat w_i^*`$ is $`27077960000/17653320000<2`$. The new proof does not need this example; it demonstrates a concrete difference in scope.
