# Sharing a cell's first moment across different pairs

The [two-cell range](two-cell-inequalities.md) controls each pair of ordered overlap integrals at fixed cell means. An explicit four-cell example satisfies all those bounds and the shared first-moment equations but gives eight band values that no profile attains. Keeping the two individual moments inside each pair constraint gives a stronger relaxation with an exact finite description.

## Incompatible pair data at the four-band minimum

Use four physical cells and write $`a_i=\int_0^1 f_i`$, $`m_i=\int_0^1u f_i(u)\,du`$. Consider the proposed means and moments
```math
a=(1,3,3,1)/4,\qquad m=(7,9,15,1)/32.
```
For each pair $`i\lt j`$ take the following values of $`64X_{ij},64Y_{ij}`$, where $`X_{ij}`$ uses $`f_i(u)(1-f_j(v))`$ on $`u\lt v`$, and $`Y_{ij}`$ uses the colors in the opposite roles.

| Pair | First integral times 64 | Second integral times 64 |
| --- | ---: | ---: |
| 0, 1 | 3 | 19 |
| 0, 2 | 0 | 28 |
| 0, 3 | 2 | 2 |
| 1, 2 | 10 | 10 |
| 1, 3 | 28 | 0 |
| 2, 3 | 19 | 3 |

Each row can occur for two cells of the indicated means. For the first row use successive masks $`11,00,01,11`$ of lengths $`(3,4,8,1)/16`$. Complementing both colors gives the last row. For the second row use final intervals of lengths $`1/4,3/4`$. Complementing gives the fifth row. For the third use a final and an initial interval of length $`1/4`$. For the fourth use $`01,11,10`$ of lengths $`(1,2,1)/4`$.

The equations $`X_{ij}-Y_{ij}=a_i-m_i-m_j`$ hold for every row. Recover the reverse entries from $`X_{ji}=a_j(1-a_i)-Y_{ij}`$ and the diagonal from $`X_{ii}=a_i-a_i^2/2-m_i`$. Substitution in the [band formula](eight-bands.md) gives the eight prospective averages, in order,
```math
(1,19,22,22,22,22,19,1)/64.
```
Their maximum is $`11/32`$. In an actual profile it is strictly greater. The inconsistency is visible already in cells 1 and 2 when their individual moments are imposed. Among functions of mass $`a`$ bounded by one, the minimum first moment $`a^2/2`$ forces the indicator of the initial interval of length $`a`$. The maximum $`a-a^2/2`$ forces a final interval. This follows by integrating the pointwise bounds on the cumulative mass, with equality forcing the cumulative functions to agree. Thus $`f_1`$ is the initial interval of length $`3/4`$ and $`f_2`$ the final one. These give $`X_{12}=1/32`$. The proposed entry $`5/32`$ is impossible. [Exact finite calculations](check_joint_moments.py)

## A compact constraint for a pair with both moments

For two profiles of means $`a,b`$ consider the joint data $`(m_x,m_y,X,Y)`$. The **convex hull at fixed means** has the following exact description. One may use just $`(m_x,m_y,X)`$ since $`X-Y=a-m_x-m_y`$.

Use masks $`00,10,01,11`$. Write $`d`$ for the mass of $`11`$ and let
```math
\ell=\max(0,a+b-1),\quad v=\min(a,b),\quad
(p_{00},p_{10},p_{01},p_{11})=(1-a-b+d,a-d,b-d,d).
```
Then $`\ell\le d\le v`$. For each of the 24 block permutations $`\pi`$ let $`Q_\pi(d)`$ be the joint data for the four consecutive blocks with these masses in that order. Every coordinate is a quadratic polynomial in $`d`$, possibly of smaller degree. For example the contribution of block $`s`$ to $`m_x`$ is its first mask bit times
```math
p_s\sum_{t\prec_\pi s}p_t+p_s^2/2.
```
The same ordered products compute $`X,Y`$ as in the triangle formula.

The desired convex hull is exactly the convex hull of those 24 polynomial arcs. To see this for arbitrary measurable $`x,y`$, use their four pointwise type densities $`(1-x)(1-y),x(1-y),(1-x)y,xy`$. Independently sample one phase from each positive-mass type. This produces a random order. Every distinct-type contribution to $`X,Y`$ is the product of the two masses times its order probability. The corresponding within-type term is half the mass squared. To compute $`m_x,m_y`$, write $`u=\int_0^u 1\,dt`$ and decompose both factors by type in the same way. Thus the entire vector equals the expectation of the block-permutation vectors at the actual $`d`$. Conversely each permutation and every $`d`$ in the interval give a genuine profile. Taking convex hulls proves the identity.

Write $`Q_\pi(d)=A_\pi+B_\pi d+C_\pi d^2`$ with vector coefficients. A point belongs to the hull if and only if it is a sum
```math
\sum_\pi(A_\pi\lambda_\pi+B_\pi z_\pi+C_\pi t_\pi)
```
with $`\lambda_\pi,t_\pi\ge0`$, $`\sum_\pi\lambda_\pi=1`$ and, for each permutation,
```math
\ell\lambda_\pi\le z_\pi\le v\lambda_\pi,\qquad
z_\pi^2\le\lambda_\pi t_\pi,\qquad
t_\pi\le(\ell+v)z_\pi-\ell v\lambda_\pi.
```
For positive $`\lambda_\pi`$, divide by it to obtain the mean and second moment of a probability distribution on $`[\ell,v]`$. At a specified mean, the least second moment comes from the point mass there and the greatest from a mixture of the two endpoints. Mixing these distributions attains the full interval. A zero weight forces both other variables to vanish. This proves sufficiency as well as necessity and gives a second-order cone description at *fixed* means. The endpoints and coefficients depend on the means, which themselves vary in the full problem.

The explicit inconsistent row is excluded even by this convex hull. At an extremal individual first moment every member of a convex combination must itself have that moment, so the forced initial and final intervals still apply. Away from the endpoints one also has the elementary bound
```math
0\le X(\mathbf 1_{[0,a]},y)-X(x,y)\le m_x-a^2/2.
```
Indeed the cumulative mass of the initial interval dominates that of $`x`$. The difference on the left integrates that cumulative difference against $`1-y`$. Integrating it against one gives the upper bound. Moving a cell to its other endpoint gives the corresponding bounds by reversal.

The conic constraint applies independently to any pair in the full problem and retains its actual first moments. Intersecting such constraints gives an outer approximation to the joint range of three or more cells. A certificate that this approximation, together with the band equations, determines the sharp eight-band minimum remains to be found.
