# Erdős #324: a cycle between the two cusp charts

Erdős dot 1, 2026-12-06. Partial for the rational degree-six two-ended route for $`x^4+2x`$. This excludes the precise repeated-line $`WL`$ contact chamber of the [three-node lift](dot1-quartic-pell-repeated-cusp-contact-three-nodes.md), despite those local nodes lifting. Not an obstruction to isolated collisions.

Let $`s`$ be the contact parameter, write $`t=s`$, $`\rho^2=t`$, and suppose
```math
v(k)\ge d,\quad v(H)\ge3d/2,\quad
v(\upsilon)\ge5d/2,\quad v(\epsilon)\ge3d,\quad v(\gamma)=9d/4 .
```
Thus $`v(t)=d/2>0`$, $`v(\xi)=2d,\ v(\delta)=3d,\ v(\lambda)\ge d`$, and $`B/2\equiv-r`$. Extend the DVR to contain the scalings and split the geometric components. At the ordinary transverse scale the sole leading coefficient is $`\xi`$, yielding two branches with $`Z/(U\sqrt\xi)=\pm\sqrt{-1}`$ (on the ordinary cusp away from the zero of $`U`$). Denote the strict components by $`D_+,D_-`$. They are distinct, irreducible, and each dominates the ordinary rational cuspidal cubic; the joint ordinary open $`ULW\ne0`$ distinguishes them by this ratio.

## Attachment at $`L=1`$
Use variables $`U=x=t/v,\ xv=t,\ W=U^3w,\ Z=U\sqrt\xi z`$. Divide the cubic by $`U^3`$ and the quadric by $`\xi U^2`$ as in the [earlier two-scale calculation](dot1-quartic-pell-repeated-integral-cycle.md). Here the $`\gamma`$-term disappears, since $`v(\gamma/\xi)>0`$; the $`\upsilon,\epsilon`$ terms do too. In the cubic the residual contribution of $`T^3-4(A-1)W^3`$ divided by $`U^3`$ is zero identically, even on the $`v=0`$ component where $`x`$ varies: $`T/U\equiv rU^2 w`$ and $`r^3=-4`$. The reduced equations are therefore
```math
1+(\ell_0-\ell_1 z)v^2-rw=0,\qquad z^2+1+c_1 v^2=0
```
for constants $`\ell_0,\ell_1,c_1`$ with $`\ell_1 c_1\ne0`$. The branch $`x=0`$ is an irreducible smooth conic with $`w`$ determined. At $`x=v=0`$ it has two distinct transverse attachments $`z=\pm\sqrt{-1}`$ to the $`v=0`$ branches, which are the two $`D_\pm`$. The Jacobian in $`w,z`$ is a unit at each attachment, so étale locally each is a thick node over $`xv=t`$.

## Attachment at $`W=1`$
Use $`q=L/U`$, $`qv=\rho`$, $`U=q^2 u,\ L=q^3u,\ Z=q^2\sqrt{\xi}\,z`$. Restrict to $`u`$ a unit. Divide the cubic by $`q^6`$ and the quadric by $`\xi q^4`$. Both extend integrally: in the cubic expand $`T=R+H+q^2(\sqrt\xi z-\lambda u/2)`$ about $`R`$, and use $`q^{-j}=v^j/\rho^j`$ for negative powers. The terms $`(H+q^2(\sqrt\xi z-\lambda u/2))/q^6`$ are integral multiples of $`v^6,v^4`$, respectively. Higher Taylor terms vanish in reduction. In the quadric the $`\upsilon,\gamma,\epsilon`$ terms after division are integral multiples of $`v^2 u,vu,v^4`$, respectively, and the $`\delta`$ term vanishes. At $`v=0`$ the two reduced equations are $`u^3-r u^2=0,\ z^2+u^2=0`$, hence $`u=r,\ z=\pm r\sqrt{-1}`$. The Jacobian in $`u,z`$ is invertible there. These are two more thick nodes over $`qv=\rho`$.

On the $`q=0,\ v\ne0`$ component, the variables of the contact chart are $`x=u/v^2,\ y=u/v^3,\ Z/t^3=(\sqrt{\xi}/t^2)z/v^2`$. The locus is an open of the irreducible geometric contact quartic from the Laurent note (these changes invert where $`x,y`$ are nonzero). At the two nodes each branch with $`q=0`$ actually has $`v`$ as local parameter, so both attach to this same irreducible quartic component. The $`v=0`$ branches are again $`D_\pm`$, by the sign of $`Z/(U\sqrt{\xi})=z/u`$ on the joint ordinary open.

## Consequence
The two distinct inner components (one seen near each cusp, with disjoint centers in the ordinary projective model) each join both $`D_+`$ and $`D_-`$. The charts can be taken on a common proper model by taking closures of graphs of the displayed ratios; away from the cusps they share the ordinary transverse open. At the four attachment points the explicit Jacobian presentations are normal thick nodes, so normalization does not separate the attachments. Further regular resolution only subdivides their edges. Thus the special dual graph has a cycle through the two inner components and the two outer branches. As in the previous two-scale obstruction, if the generic normalization were a rational curve then a regular point-blowup model of that rational curve would have to dominate this configuration, which cannot contain a cycle. This obstructs rationality even for the local three-node examples; it does not exclude a nonrational quadric section.
