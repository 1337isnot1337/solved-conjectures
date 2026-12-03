# Six antipodal anchors: positivity without symmetric weights

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This removes the conductance symmetry assumption in the [previous six-anchor positivity proof](six-antipodal-anchor-stresses.md), but still assumes the anchors themselves form three antipodal pairs.

**Proposition.** Suppose the positive cables of a nonnegative equilibrium have six anchors, in cyclic order $`p_0,p_1,p_2,-p_0,-p_1,-p_2`$, all with the same norm $`D/2`$. Then its reduced signed stress $`M=L_{\rm eff}-L_{\rm cab}`$ is positive semidefinite, with no half-turn requirement on the effective conductances or the stress before reduction. Its full signed energy is consequently nonnegative by Dirichlet extension.

## Coordinates and four weights per pair

The only possible diameter cables are the three antipodal pairs. Take their indices as groups $`i=0,1,2`$. Write $`s_i>0`$ for the magnitudes of a dependency on the first three positions, with alternating signs:
```math
                      s_0p_0-s_1p_1+s_2p_2=0 .
```
They exist by the positively oriented pairwise determinants in a half-circle. The $`s_i`$ satisfy the triangle inequalities by the common norm of the $`p_i`$. On all six cyclicly ordered terminals, give the signs $`\sigma=(+,-,+,-,+,-)`$, and repeat $`s_i`$ on its opposite terminal.

For scalar terminal data $`u`$, let $`e_i`$ be the mean on group $`i`$, and $`h=\tfrac12\sum_{v}\sigma_v s_{\mathop{\mathrm{group}}(v)}u_v`$. These four quantities determine $`u`$ up to the two coordinate modes annihilated by $`M`$. There are edge coefficients $`a_{ij}\ge0`$ for a triangle on the groups, a vector $`b`$ with sum zero, and a scalar $`c`$, such that
```math
 u^{\mathsf T} M u=4\bigl(e^{\mathsf T}L_a e+2h\,b^{\mathsf T} e+c h^2\bigr).
```
Indeed, on even data the cable energy is zero, and $`a_{ij}`$ is the average of the four effective weights across groups $`i,j`$. The mixed coefficients sum to zero because $`M`$ annihilates constants. The group graph with weights $`a_{ij}`$ is connected, since the effective graph is connected. Expanding this expression, the effective weight between a terminal of sign $`\sigma`$ in group $`i`$ and one of sign $`\tau`$ in group $`j\ne i`$ is
```math
       a_{ij}-\sigma s_i b_j-\tau s_j b_i-\sigma\tau s_i s_j c .       \tag{1}
```
There is no cable between those groups. Averaging the two weights with one sign fixed gives the useful bounds $`|s_i b_j|\le a_{ij}`$ and $`|s_j b_i|\le a_{ij}`$.

## Two minors and the Schur complement

Cyclically choose the start so the middle group $`j`$ among the first three has a largest $`s_j`$. Call the two extreme groups $`i,k`$, and write
```math
 A=a_{ij},\quad B=a_{jk},\quad E=a_{ik},\qquad
 x=b_i,\quad y=b_j,\quad z=b_k,\qquad X=Az-Bx,\quad T=A+B,\quad
 \Delta=AB+AE+BE .
```
Here $`T,\Delta>0`$ by connectivity. Use the circular minor for the crossing chords $`04,15`$ in the new cyclic labeling, comparing products to the noncrossing chords $`01,45`$. Substituting (1), this says
```math
 (A-s_i y-s_j(x+s_i c))(B+s_k y+s_j(z-s_k c))
 \ \le
 \ (A-s_i y+s_j(x+s_i c))(B+s_k y-s_j(z-s_k c)).
```
After cancellation this is $`X-y(s_i z+s_k x)\le c(A s_k+B s_i)`$. The half-turn of the same minor changes the signs of $`x,y,z`$, without assuming the weights are invariant. Together the two minors give
```math
             |X|-y(s_i z+s_k x)\le c(A s_k+B s_i).             \tag{2}
```

The desired Schur inequality is $`c\ge Q:=b^{\mathsf T}L_a^\dagger b`$, where the inverse is taken modulo constants. Since $`x+y+z=0`$, solving the two grounded triangle equations gives
```math
 Q=\frac{A z^2+B x^2+E y^2}{\Delta}
   =\frac{y^2+X^2/\Delta}{T}.
```
Using $`x=-(A y+X)/T,\ z=(-B y+X)/T`$ gives the identity
```math
 Q(A s_k+B s_i)+y(s_i z+s_k x)=\frac{X C}{T},\qquad
 C=\frac{(A s_k+B s_i)X}{\Delta}+(s_i-s_k)y .
```
We claim $`|C|\le T`$. Interchanging the extreme labels changes only the sign of $`C`$, so assume $`s_i\le s_k`$ and put $`\delta=s_k-s_i`$. Direct expansion gives
```math
 \frac{C}{T}=
 \frac{(E\delta-Bs_i)x+(A s_k+E\delta)z}{\Delta}.
```
If $`E\delta\ge Bs_i`$, use $`|x|\le A/s_j,\ |z|\le B/s_j`$ from (1). The numerator is bounded in absolute value by $`\delta\Delta/s_j\le\Delta`$, since $`\delta\le s_j`$. If $`E\delta<Bs_i`$, use $`|x|\le E/s_k,\ |z|\le B/s_j`$, and $`s_j\ge s_k`$. The absolute numerator is at most
```math
 (Bs_i-E\delta)E/s_k+(A s_k+E\delta)B/s_k
       =AB+BE-E^2\delta/s_k\le\Delta .
```
This proves the claim. Hence $`Q(A s_k+B s_i)+y(s_i z+s_k x)\le |X|`$. Combining with (2) and dividing by $`A s_k+B s_i>0`$ gives $`Q\le c`$. Completing the square in $`e`$ yields $`M\succeq0`$.

## What this does not yet lift

For an optimizer whose six stationary anchors are antipodal, every nonnegative equilibrium either uses all six or uses at most four (the cables are a matching). Thus **all** of its stress quadratic forms are nonnegative, so the mixed Farkas second-order acceleration step applies without any conductance symmetry assumption. If the Schur inequality for a null stress using all six is strict, its reduced kernel is precisely the affine coordinate span, and the earlier lift pins all the anchors after subtracting a rigid velocity. Equality remains a real possibility: the symmetric six-spoke example in the preceding checkpoint has equality. The argument above does not classify the equality-case support or integrate all its null modes. It also does not assume or prove that the three diameters of a general six-anchor optimizer are centered at a common point.
