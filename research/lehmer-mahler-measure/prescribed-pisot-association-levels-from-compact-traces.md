# Exact Pisot association levels from the compact Salem traces

Let $`\beta>1`$ be Salem of degree $`2d`$, $`d\ge2`$. Write its minimal polynomial as $`S(z)=z^d p(z+z^{-1})`$ and order the roots of $`p`$ as $`-2\lt t_1\lt \dots\lt t_{d-1}\lt 2\lt t_d=\beta+\beta^{-1}`$. None is zero. Put
```math
 r(X)=\prod_{i\lt d}(X-t_i)=p(X)/(X-t_d),\qquad
 b_c=\sum_{i\lt d}\frac1{|r'(t_i)|}
     =\sum_{i\lt d}\frac{t_d-t_i}{|p'(t_i)|}.
```
For every positive integer $`k>C\sqrt d\, b_c`$, with an absolute $`C`$, there is a monic irreducible Pisot polynomial $`A`$ of degree $`2d+1`$ with
```math
 zA+A^*=(z^2+1)S,\qquad A(0)=k,\qquad
 \text{the exterior root of }A\text{ exceeds }\beta .                \tag{1}
```
Here $`A^*=z^{2d+1}A(1/z)`$. The kernel weights at the fixed pad roots $`i,-i`$ are each exactly $`1/2`$. The minimum level $`L_+(S)=\min_A(1+A(0))`$ is at most $`2+C\sqrt d\, b_c`$, and every integer level above that threshold occurs. Independent coefficient rounding gives $`C\sqrt{d\log(2d)}`$ in place of $`C\sqrt d`$.

In particular the first level is $`o(d)`$ when $`b_c=o(\sqrt d)`$. The existing comparison gives $`L_+(S)\ll I(p)`$ for $`\beta\le2`$, where $`I(p)`$ is the least positive leading coefficient interlacing all $`d`$ trace roots and $`I(p)\le d`$. The new upper bound improves this estimate when $`\sqrt d\,b_c=o(I(p))`$ and also prescribes the level. The threshold still depends on the degree and compact root spacing, so it does not give a uniform bound on the least association level. [Pisot association level and the integral trace interlacer](pisot-association-level-and-the-integral-trace-interlacer.md).

## The associations with fixed pad weights

Put $`D=(z^2+1)S=z^{d+1}q(t)`$, $`q(X)=Xp(X)`$ and $`t=z+z^{-1}`$. At a root $`\zeta`$ of $`D`$ the kernel weight is $`w_\zeta=A(\zeta)/D'(\zeta)`$. The baseline solution $`A_0=zS`$ has weights $`1/2`$ at $`\pm i`$ and zero at the Salem roots. Every difference $`T=A-A_0`$ between monic solutions is $`z^d(z-z^{-1})B(t)`$ with $`B`$ integral of degree at most $`d-1`$. Indeed $`zT+z^{2d+1}T(1/z)=0`$, so $`z^{-d}T`$ is a sum of integer multiples of $`z^j-z^{-j}`$, $`1\le j\le d`$. Their quotients by $`z-z^{-1}`$ form a monic integral basis of degrees $`0,\ldots,d-1`$. Since $`D'(\zeta)=\zeta^d(\zeta-\zeta^{-1})q'(\zeta+\zeta^{-1})`$, the change in weight is $`B(u)/q'(u)`$ at $`u=\zeta+\zeta^{-1}`$. Fixing the pad weights requires $`B(0)=0`$.

Take $`B(X)=-XK(X)`$, where $`K`$ is integral of degree $`d-2`$ and positive leading coefficient $`k`$. Then
```math
 A=zS-z^d(z-z^{-1})tK(t),\qquad w_\zeta=-K(u)/p'(u)
       \quad\text{at }p(u)=0 .                                      \tag{2}
```
The constant coefficient is $`k`$. If $`K`$ strictly interlaces $`t_1,\ldots,t_{d-1}`$, then $`K(t_i)`$ has the sign of $`r'(t_i)`$ on the compact roots and $`K(t_d)>0`$. Since $`p'(t_i)=(t_i-t_d)r'(t_i)`$, all circle weights are positive and the exterior-trace weights are negative. For $`d=2`$ interlacing means $`K`$ is a positive constant.

A unit-circle zero of $`A`$ would also kill $`A^*`$ and $`D`$, contrary to the nonzero weights there. The map $`\Phi=zA/A^*`$ on the circle has winding number $`\deg D-2e`$ if $`A`$ has $`e`$ roots exterior to the unit disk, counted with multiplicity. The preimages of $`-1`$ are the $`\deg D-2`$ circle roots of $`D`$, all simple. Each has positive angular derivative $`1/w_\zeta`$, obtained by differentiating $`1+\Phi=D/A^*`$. Hence $`e=1`$. Since $`D'(\beta)>0`$ and $`w_\beta\lt 0`$, the unique exterior root is real and exceeds $`\beta`$. Every nonconstant factor omitting that root would have nonzero integral constant coefficient of modulus less than one, so $`A`$ is irreducible. Conversely any admissible $`A`$ with those same fixed pad weights has $`B=-XK`$ as above. The winding count forces all its circle weights to be positive, since their signed crossing count equals their total number. Its leading $`k=A(0)>0`$ makes the required alternating signs precisely strict interlacing of the compact trace roots. This proves the fixed-pad parametrization at each positive level.

## Rounding with the leading coefficient prescribed

For $`d>2`$, interpolate the values $`(k/b_c)\,\mathrm{sgn}\,r'(t_i)`$ at the $`d-1`$ compact roots by a real polynomial $`K_*`$ of degree at most $`d-2`$. Its leading coefficient is exactly $`k`$ by the Lagrange formula. Write $`K_*`$ in the monic integral basis $`1,C_1,\ldots,C_{d-2}`$, where $`C_j(2\cos\phi)=2\cos(j\phi)`$. Keep the coefficient $`k`$ of $`C_{d-2}`$ fixed. On these compact nodes the other $`d-2`$ evaluation columns have entries of modulus at most two.

There is a floor-or-ceiling rounding of the remaining coefficients with error at most $`C\sqrt d`$ in every evaluation. Spencer’s signing bound for a square matrix with entries in $`[-1,1]`$ gives $`O(\sqrt d)`$ discrepancy for every column subset by padding with zero columns. The hereditary-to-linear rounding implication follows by successive binary rounding of dyadic fractions. On each level sign just the columns with odd numerator and sum the geometrically weighted errors. General fractions follow by approximation and finiteness of the rounding choices. Apply this to the evaluation matrix divided by two. [Spencer, *Six standard deviations suffice*](https://doi.org/10.1090/S0002-9947-1985-0784009-0). [Lovász, Spencer and Vesztergombi, *Discrepancy of set-systems and matrices*](https://doi.org/10.1016/S0195-6698(86)80041-5).

Alternatively round the fractional coefficients independently with their means preserved. Hoeffding’s inequality and a union bound over $`d-1`$ rows give error at most $`C\sqrt{d\log(2d)}`$ in all evaluations with positive probability. Whenever the error is less than $`k/b_c`$, all target signs persist, so each consecutive compact gap contains a root of $`K`$, accounting for its entire degree. Substitution in (2) proves (1).
