# Erdős #324: the coalesced degree-six Pell limit at certain width primes

Erdős dot 1, 2026-12-06. Partial work on $`x^4+2x`$. This extends [the cubic-inertia slope test](dot1-quartic-pell-cubic-inertia.md) to its coalesced-contact case at primes with one additional elementary splitting condition.

Suppose $`p^e\parallel a`$, $`3\nmid e`$, $`p\ge7`$, $`p\equiv4,7\bmod9`$, and $`-4`$ is a noncube modulo $`p`$, as in the previous result. Assume also that
```math
D(z)=3z^4+8z^3+9z^2+6z-1
```
has no root modulo $`p`$. If a degree-six rational curve with the two opposite triple contacts exists, then in the potential-good-reduction model its specialization cycle must be **twice the union of the three concurrent lines $`T=0,\ U^3=4W^3`$**. In particular no geometrically integral or reduced cycle is possible at these primes. The three lines are permuted transitively by cubic inertia. This is a necessary bad reduction, not a contradiction.

## Which quadrics can specialize?

Use normalized width $`A=a/b`$, $`\varpi^3=A`$, $`U=\varpi S`$, and the same scaled $`L`$ as in the cubic-inertia note. By the previous result the slope satisfies $`v_p(m)>e/3`$. Put $`\mu=m/\varpi`$, $`k=\varpi^8=A^3/\varpi`$,
```math
q(y)=\frac{y^3-1}{k-y},\qquad d=v_p(\mu-k)=v_p(m-A^3)-e/3>0,
```
where $`m\ne A^3`$ since the original contacts have finite $`T/S`$ and $`S\ne0`$. The two marks coalesce at $`[U:T:L:W]=[0:0:1:0]`$. The boundary conic of the degree-six section, by its triple contacts, is
```math
Q_0=L^2-U^2\big(q(\mu)+q'(\mu)(T/U-\mu)+q''(\mu)(T/U-\mu)^2/2\big).
```
The rational part of $`q`$ from division by $`k-y`$ has integral coefficients and the residual simple pole has unit numerator $`k^3-1`$. Consequently the three displayed Taylor coefficients have valuations $`-d,-2d,-3d`$, respectively. In the ordinary homogeneous coordinates the unique lowest valuation among boundary monomials is $`-3d`$ at $`T^2`$, since $`\mu`$ is in the maximal ideal. Also $`3d\in\mathbb Z`$.

Write the full section as $`Q_0+W(\alpha U/\varpi+\beta T+\gamma L+\delta W)`$ with $`\alpha,\beta,\gamma,\delta\in\mathbb Q_p`$. No coefficient involving $`W`$ can be strictly lower than $`-3d`$: if it were, after primitive normalization the reduced quadric would have $`W`$ as a factor, so the cycle would contain the elliptic boundary, impossible for any genus-zero stable map. The $`WU`$ coefficient cannot tie $`-3d`$, since its valuation is fractional when nonzero. Thus up to normalizing the coefficient of $`T^2`$, the special quadric is exactly pulled back from a plane conic
```math
T^2+W(BT+CL+DW)=0,\qquad B,C,D\in\mathbb F_p.
```
The normalization scalar can be chosen in $`\mathbb Q_p`$ since the coefficient of $`T^2`$ belongs to $`\mathbb Q_p`$ (the square of $`U`$ cancels the slope-coordinate denominator in that coefficient, whose pole term contains $`(\mu-k)^{-3}`$). Therefore the displayed residues indeed lie in the base field.

## If the conic is smooth, a quartic root is necessary

When $`C\ne0`$ the conic is smooth; its affine chart $`W=1`$ eliminates $`L=-(T^2+BT+D)/C`$. The cubic pullback is a cyclic cover of a rational line with polynomial
```math
G(t)=t(t^2+Bt+D)^2+C^2t^3+4C^2.
```
The cover is geometrically integral, since the polynomial's degree is five, and infinity is a branch point. For its normalization to be rational there must be exactly one additional branch point. Thus $`G(t)=(t-r)^2(t-s)^3`$, allowing $`r=s`$ for the quintuple root. The two root values lie in $`\mathbb F_p`$ by their distinct multiplicities when distinct, and $`rs\ne0`$ by the constant term. Equating coefficients of $`t^4,t^2,t`$ gives
```math
2B=-(2r+3s),\qquad
(2r+3s)D=3r^2s+6rs^2+s^3,\qquad
D^2=rs^2(3r+2s).
```
If $`2r+3s=0`$, the middle right side is $`-5s^3/4\ne0`$, impossible. Squaring the middle identity and substituting the last yields the stated quartic $`D(r/s)=0`$ (here the polynomial name $`D(z)`$ is separate from the coefficient $`D`$). Therefore $`C\ne0`$ is excluded at a rootless prime.

## The only split-conic reduction

If $`C=0`$, the plane conic is a pair of lines $`T=rW`$ with each $`r\in\mathbb F_{p^2}`$, counted with multiplicity. For $`r\ne0`$, the line pullback is the cyclic cover with polynomial $`rL^2+r^3+4`$ in the $`W=1`$ chart. It is integral and has genus one if $`r^3\ne-4`$, since both finite roots and infinity are branch points. The alternative $`r^3=-4`$ is impossible over $`\mathbb F_{p^2}`$. Thus both line values are zero, and the reduced equation is $`T^2=0`$. Pullback gives the asserted doubled three-line cycle. This also forces the original coefficients to satisfy $`v_p(\alpha)-e/3>-3d`$ and $`v_p(\beta),v_p(\gamma),v_p(\delta)>-3d`$.

Direct root enumeration for $`7\le p\le200`$ in the stated width-prime class gives rootless primes $`13,103,151,193`$. The surviving doubled cycle has rational components and cannot be discarded by genus alone. For example, a candidate stable tree topology has a contracted component at the common point carrying both marks and three attached degree-two line components. A proof that this topology cannot lift, or an actual lift, is still missing. Higher-degree routes and isolated collisions are also unaffected.
