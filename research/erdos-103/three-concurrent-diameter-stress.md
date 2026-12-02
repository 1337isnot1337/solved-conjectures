# Positivity for three concurrent diameters with unequal midpoints

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This extends the [antipodal positivity theorem](six-antipodal-positivity.md) to unequal splits along the three chords.

**Proposition.** If the positive cables of a nonnegative equilibrium are three disjoint diametral pairs with concurrent supporting lines, then its reduced signed stress and its full signed quadratic energy are positive semidefinite. The concurrence need not be any chord's midpoint.

## A projective balancing of the terminal ratios

Put the concurrence at the origin. The cyclic anchor list is $`r_i d_i,-t_i d_i`$, taking the first three positive endpoints together, with $`r_i,t_i>0`$, $`d_i`$ unit, $`r_i+t_i=D`$. The directions $`d_0,d_1,d_2`$ lie in an open half-turn. Choose $`s_i>0`$ with $`\sum_i\epsilon_i s_i d_i=0`$, where $`\epsilon_i=(-1)^i`$. On each line, call the direction $`\epsilon_i d_i`$ its **signed positive** direction, and let $`R_i^+,R_i^-`$ be the radial lengths to the corresponding signed positive and negative endpoints. Write
```math
 P_i=s_i/R_i^-,\quad N_i=s_i/R_i^+,\quad
 D_i=(P_i+N_i)/2,\quad C_i=(P_i-N_i)/2,\quad I=\sum_i C_i.
```
The signed positive and negative terminals alternate around the polygon.

For each $`i`$ there are strict inequalities
```math
                 P_i\lt N_j+N_k,\qquad N_i\lt P_j+P_k,             \tag{1}
```
where $`j,k`$ are the other two groups. Indeed put $`f_i=\epsilon_i d_i`$. From the diameter bound, the projection on $`f_i`$ of each signed positive terminal $`R_j^+f_j`$, $`j\ne i`$, is strictly greater than $`-R_i^-`$: equality would give distance at least $`D`$ to $`R_i^+f_i`$, with equality only at the distinct opposite endpoint of that same pair. Thus $`1/R_j^+>-(f_i\cdot f_j)/R_i^-`$ (trivial if the right side is nonpositive). Multiply by $`s_j`$ and sum, using $`\sum s_i f_i=0`$, to obtain the first inequality. Reverse all signs for the second.

Cyclically choose the start so the middle group $`j`$ of the first three has largest $`D_j`$; call the extremes $`i,k`$. Equation (1) gives
```math
            |I|\lt J_0:=D_j-|D_i-D_k|.
```
For example $`I+D_i-D_k<D_j`$ is $`P_i<N_j+N_k`$, and the other three sign choices are the other inequalities at $`i,k`$. A projective change $`p\mapsto p/(1+\ell\cdot p)`$ preserves $`D_i`$ and changes $`C_i`$ by $`-s_i\ell\cdot f_i`$. The attainable adjustments are exactly the triples with sum zero, since the $`f_i`$ span the plane and $`\sum s_if_i=0`$. If $`D_i\ge D_k`$, the trial offsets $`(C_i^*,C_j^*,C_k^*)=(D_i,D_j-2D_i,D_k)`$ have sum $`J_0`$, absolute values at most their respective $`D`$'s, and satisfy $`|C_i^*+C_j^*|\le D_j-D_i`$, $`|C_k^*+C_j^*|\le D_j-D_k`$. If $`D_k>D_i`$, interchange the extremes for this construction. Scale these offsets by $`I/J_0`$ and choose the projective change obtaining the resulting offsets. They are strictly inside each allowed interval $`(-D_i,D_i)`$, so the projective denominators are positive at all terminals. The new ratios satisfy
```math
          P_j\ge N_i,N_k,\qquad N_j\ge P_i,P_k.               \tag{2}
```
These four inequalities follow directly from the bounds on $`|C_i+C_j|`$, $`|C_k+C_j|`$.

The projective change may alter cable lengths, but retains the algebra used below. With $`H`$ the positive diagonal matrix of projective denominators, the congruence $`M\mapsto HMH`$ preserves inertia and annihilates constants and the new coordinate lists. Multiply every cable and effective weight $`uv`$ by $`H_{uu}H_{vv}`$; their Laplacian difference equals $`HMH`$ by the off-diagonal entries and the common zero row sums. Nonnegativity, connectivity, cyclic order and the signs of circular minors are all preserved.

## Two circular minors control the Schur complement

Use transformed radii and positions. For scalar terminal data, let $`e_i`$ be linear interpolation at the origin along pair $`i`$. Also let $`h`$ be the sum over $`i`$ of $`s_i`$ times the data at its signed positive terminal minus the data at its signed negative terminal, divided by the current length of pair $`i`$. The four data $`e_0,e_1,e_2,h`$ determine the scalar terminal values modulo the two coordinate lists, since each into-the-origin interpolation is zero on coordinates and $`\sum s_i f_i=0`$. If $`q_v>0`$ is the terminal's coefficient in its group interpolation, the ratio of its $`h`$ coefficient to $`q_v`$ is $`P_i`$ on the signed positive terminal and $`-N_i`$ on the other.

The form in these coordinates is
```math
                 e^{\mathsf T}L_a e+2h\,b^{\mathsf T} e+c h^2 ,
```
where $`a_{ij}`$ is the sum of the four effective conductances between groups, their group triangle is connected, and $`\sum b_i=0`$. Between different groups a scaled effective weight $`w_{uv}/(q_u q_v)`$ is
$`a_{ik}-R_u b_k-R_v b_i-cR_uR_v`$, where $`R_u,R_v`$ are the signed ratios above. The equality follows by taking matrix entries; there is no cable between different groups. Weighted averaging across a group cancels its signed ratio.

Write $`A=a_{ij}, B=a_{jk}, E=a_{ik}`$, $`x=b_i,y=b_j,z=b_k`$, and $`X=Az-Bx,\ T=A+B,\ \Delta=AB+AE+BE`$, with $`T,\Delta>0`$. In cyclic labels $`0,\dots,5`$ starting at a signed positive terminal, the crossing chords $`04,15`$ give the circular minor against $`01,45`$. Applying the scaled weights and canceling the difference of the two middle ratios yields
```math
        X-y(Uz+Vx)\le c(AV+BU),\qquad U=P_i,\quad V=N_k.     \tag{3}
```
Indeed the two relevant families of weights at middle ratio $`R`$ are $`(A-Uy)-R(x+Uc)`$ and $`(B+Vy)-R(z-Vc)`$; expand the product inequality with $`R=P_j,-N_j`$. The half-turn of this minor gives (3) with $`x,y,z`$ negated and with $`U=N_i,V=P_k`$ and the middle magnitudes exchanged. Use the orientation with $`X\ge0`$. In that orientation its positive middle magnitude $`P`$ dominates $`V`$, and its negative magnitude $`N`$ dominates $`U`$, by (2).

The Schur bound wanted is $`Q=b^{\mathsf T}L_a^\dagger b\le c`$. As in the antipodal calculation, $`Q=(y^2+X^2/\Delta)/T`$ and
```math
 Q(AV+BU)+y(Uz+Vx)=X C/T,\qquad
 C/T=\frac{(E\delta-BU)x+(AV+E\delta)z}{\Delta},
 \quad\delta=V-U.
```
To see $`C/T\le1`$, the cross-weight averages give $`x\in[-A/N,A/P]`$, $`z\in[-B/N,B/P]`$, and also $`x\ge-E/V,\ z\le E/U`$.

* If $`\delta\ge0`$ and both coefficients in the numerator are nonnegative, the numerator is at most $`\delta\Delta/P\le\Delta`$. If the first coefficient is negative, use $`x\ge-E/V,z\le B/P\le B/V`$ to get $`AB+BE-E^2\delta/V\le\Delta`$.
* If $`\delta<0`$, put $`\gamma=-\delta`$. If both coefficients are nonpositive, the bound is $`\gamma\Delta/N\le\Delta`$. Otherwise the first coefficient is negative and the second positive; use $`x\ge-A/N\ge-A/U,z\le E/U`$, giving $`AB+AE-E^2\gamma/U\le\Delta`$.

Because $`X\ge0`$, substituting $`C/T\le1`$ into the identity and (3) gives $`Q\le c`$. Completing the square proves PSD in the transformed chart, hence in the original chart as well. The full energy is its terminal energy plus the nonnegative Dirichlet residual on the positive contact network.

This covers all concurrent three-edge matchings, including unequal midpoints. It still does not classify equality in the Schur bound or establish the full lifting theorem when that equality occurs. Three nonconcurrent diameter lines and six-anchor cable graphs that are not matchings remain outside this argument.
