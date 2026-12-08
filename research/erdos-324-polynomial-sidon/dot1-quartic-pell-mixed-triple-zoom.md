# Erdős #324: zooming the last mixed triple attachment

Erdős dot 1, 2026-12-06. Partial for the two-ended degree-six route on $`x^4+2x`$. Continue [the contact-scale mixed case](dot1-quartic-pell-mixed-contact-scale.md). Its only surviving isotropic cubic at contact scale is $`x^3-4y^3=0`$. The zoom at its triple attachment forces new coefficient ties; it does not yet rule out the whole case.

Use the same constants $`a_1,a_0,a_2,d,s,B`$, where $`B\ne0`$. After the last checkpoint we have
```math
b_1=a_1-d>0,\qquad b_0=a_0-3d/2>0,\qquad b_2=a_2-d>0.
```
In the chart $`U=sx,W=sy,L=1,T=kU+s^3\tau`$, the exact cubic reads
```math
(kx+s^2\tau)^3+\tau-x^3-4(A-1)y^3=0.
```
The exact quadric, up to a unit normalization, has the form
```math
Q_{\mathrm{bdry}}(x,\tau)+(y/s^2)\big(\widetilde B\tau+\widetilde i x+\widetilde c+\widetilde j y\big)=0
```
with $`\widetilde B`$ a unit, $`v(\widetilde i)=b_1,\ v(\widetilde c)=b_0,\ v(\widetilde j)=b_2`$. The boundary polynomial is integral with constant term 1. These are the same exact Taylor terms used for the contact-scale chart; the tilde on $`B`$ denotes a lift with the sign corresponding to this normalization.

Choose $`v(\rho)=h=\min(d/4,b_1/2,b_0/3,b_2/2)`$. Set $`x=\rho X,\ y=\rho Y,\ \tau=\rho^3 T_1`$. Multiply the quadric by $`s^2/\rho^4`$. The two reductions are
```math
T_1=X^3-4Y^3,\qquad K+Y\big(BT_1+I X+C+JY\big)=0,
```
where $`K\ne0`$ iff $`h=d/4`$, and $`I,C,J`$ are nonzero exactly when the corresponding other minima tie. The exact equations are DVR-flat by the regular-sequence test, and the affine special image lies in the closure of the generic plane image. The generic projective plane projection is again just a nonzero rescaling of $`[U:W:L]`$. Thus every geometric component of the last plane equation must have rational normalization.

## If the old boundary term ties, two new terms must tie too

Suppose $`K\ne0`$. The $`I`$ term cannot tie because $`b_1\in\mathbb Z`$ while $`d\notin\mathbb Z`$. Dividing by $`BY`$ produces the cyclic cubic cover
```math
X^3 = 4Y^3-jY-c-k_0/Y,\qquad
j=J/B,\ c=C/B,\ k_0=K/B\ne0 .
```
The simple pole at zero makes it geometrically integral. Infinity has pole order three, so it is unbranched. Genus zero then requires precisely one zero of order not divisible by three, in addition to the simple pole. The numerator $`4Y^4-jY^2-cY-k_0`$ is nonzero at zero and has degree four. Its only candidate multiplicity patterns are a quadruple root or a triple root and a simple root. A quadruple root is impossible: the $`Y^3`$ coefficient is zero, so the root would be zero. The remaining pattern gives
```math
4Y^4-jY^2-cY-k_0=4(Y-r)^3(Y+3r),\qquad
(j,c,k_0)=(24r^2,-32r^3,12r^4),\quad r\ne0 .
```
Both $`C`$ and $`J`$ must therefore tie, forcing
```math
a_0=9d/4,\qquad a_2=3d/2.
```
In particular $`3d=3v_p(m-A^3)-e`$ must be divisible by 4. This refines the earlier strict inequalities whenever the boundary term survives the zoom.

## If the old boundary term vanishes

If $`K=0`$, the affine equation is the line $`Y=0`$ plus a depressed cubic $`X^3-4Y^3+iX+jY+c=0`$. Exactly as at the previous first wall, $`I`$ and $`J`$ cannot tie (their valuation halves have different denominators). The cubic has no singularity at infinity and cannot be smooth. At least one of the two necessary ties follows: $`I,C\ne0`$ with $`4i^3+27c^2=0`$, or $`J,C\ne0`$ with $`j^3=27c^2`$. Further scale comparison or use of the marked tree is needed here; the earlier graph-cycle proof used different leading terms and has not been carried over.
