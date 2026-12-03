# Planar three-dipole positivity for an arbitrary diameter matching

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This supersedes the concurrence assumption in the [earlier positivity proof](three-concurrent-diameter-stress.md) by using the original contact network rather than only its circular minors.

**Proposition.** Every nonnegative equilibrium whose positive cable graph is a matching of three planar diameters has positive semidefinite signed stress. Neither the contact weights nor the diameter geometry need be symmetric, and the three cables need not concur.

## A sign obstruction for any disk network

Consider a finite connected positive-conductance plane network whose six designated terminals are distinct boundary points in cyclic order $`a_0,a_1,a_2,b_0,b_1,b_2`$. For $`\delta=(\delta_i)`$, minimize the energy $`\sum_{uv}\lambda_{uv}(f(u)-f(v))^2`$ subject to $`f(a_i)-f(b_i)=\delta_i`$. The minimizer is unique modulo a constant, linear in $`\delta`$, and the minimum is a positive definite quadratic form $`\delta^{\mathsf T}S\delta`$ with $`3`$-by-$`3`$ symmetric $`S`$. At a minimizer the current at each nonterminal is zero and the two currents within each pair sum to zero. The outward current at $`a_i`$ is $`(S\delta)_i`$: this follows by differentiating the energy with respect to the difference constraints, or by polarization and discrete summation by parts.

We claim that $`S_{01}`$ and $`S_{12}`$ cannot both be strictly positive. Drive only the middle pair with $`\delta_1=1`$, $`\delta_0=\delta_2=0`$. Shift values so $`f(a_1)=1,f(b_1)=0`$. The other pairs have common values $`e_0,e_2`$, respectively. After shorting those pairs, the maximum principle puts all potentials in $`[0,1]`$. If both cross entries are positive, $`a_0,a_2`$ each have positive outward current and $`b_0,b_2`$ each have negative outward current.

If $`e_0\le e_2`$, follow a strictly decreasing path from $`a_0`$ and a strictly increasing path from $`b_2`$. Such paths can start by the current signs; once a path reaches a nonterminal from a higher (respectively lower) potential, harmonicity ensures a lower (respectively higher) neighbor. By finiteness the decreasing path must reach $`b_1`$, since no other terminal has potential below its starting value. Likewise the increasing path reaches $`a_1`$. The two paths are disjoint by their potential ranges, including when $`e_0=e_2`$ since only the distinct initial vertices can then have that common value. But the endpoint pairs $`a_0,b_1`$ and $`a_1,b_2`$ alternate on the boundary, impossible for disjoint paths in a disk. If $`e_2\le e_0`$, instead use the strictly decreasing path from $`a_2`$ to $`b_1`$ and the strictly increasing path from $`b_0`$ to $`a_1`$. Those endpoints also alternate. This proves the claim.

Cyclically relabeling the terminals preserves this claim but may reverse the sign of a pair difference. The two further shifts give that **at most one** entry of the triple
```math
                        S_{01},\qquad S_{12},\qquad -S_{02}
```
can be strictly positive. This proof uses only planarity, not equilibrium or straight-line geometry.

## Application to a diameter stress

Use the connected [positive unit support](connected-positive-stress-support.md) of the equilibrium. The three positive diameter edges cross pairwise, so label their endpoints in the cyclic order above. Let $`\mu_i>0`$ be the cable multipliers. Both scalar position coordinates are energy minimizers with their own three differences, since force balance is exactly the zero first variation for changes with those differences fixed. Their difference lists are in the kernel of $`S-\mathop{\mathrm{diag}}(\mu_i)`$, by the current formula and equilibrium.

The three vectors $`d_i=a_i-b_i`$ have positive oriented determinants $`\det(d_i,d_j)`$ for $`i<j`$, choosing the cyclic order counterclockwise. Indeed at the intersection of chords $`i,j`$, the rays to $`a_i,a_j,b_i,b_j`$ occur in that order and opposite endpoints have opposite rays. Therefore the two coordinate difference lists are independent and their orthogonal complement is spanned by a vector $`r`$ of signs $`+,-,+`$, using the three determinants. The symmetric matrix $`S-\mathop{\mathrm{diag}}\mu`$ is thus $`\kappa rr^{\mathsf T}`$. If $`\kappa<0`$, both $`S_{01}`$ and $`S_{12}`$ would be strictly positive, which the planar path argument forbids. Hence $`\kappa\ge0`$.

For arbitrary scalar site data $`f`$, the signed stress energy is
```math
 \left(E(f)-\min_{\text{same }\delta}E\right)
       +\delta^{\mathsf T}(S-\mathop{\mathrm{diag}}\mu)\delta ,
```
with both terms nonnegative. This proves the proposition for the full stress and consequently for its reduced stress. If $`\kappa>0`$, the null data are exactly affine functions of the site coordinates: the null difference list must be a linear combination of the two coordinate lists and the minimizing extension is unique modulo constants. If $`\kappa=0`$, all three independent difference excitations give null data, and a further analysis of this case is required for a motion lift.
