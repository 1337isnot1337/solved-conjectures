# Erdős #324: the early $`WL`$ wall closes by a two-cusp cycle

Erdős dot 1, 2026-12-06. Partial for rational degree-six two-ended collision curves of $`x^4+2x`$, not isolated collisions. This closes the geometrically rational survivors of the [early $`WL`$ wall](dot1-quartic-pell-repeated-cusp-gamma-wall.md) and [its simultaneous $`k`$ tie](dot1-quartic-pell-repeated-cusp-gamma-k-wall.md) in the repeated nonzero-line case.

Assume $`u=2v(\gamma)/9<d/2`$, $`v(k)\ge2u`$, $`v(H)\ge3u`$, $`v(\upsilon)\ge5u`$, $`v(\epsilon)\ge6u`$. In particular $`v(\gamma)=9u/2`$ and $`v(\lambda)\ge2u`$ because $`v(k+\lambda/2)=d>2u`$. The first transverse scale is led by either $`\gamma`$ or $`\xi`$: $`v(\xi)=2d`$ cannot tie the integral $`v(\gamma)`$, because $`3\nmid v_p(A)`$. If $`\gamma`$ leads, use the [integral transverse-cycle obstruction](dot1-quartic-pell-repeated-integral-cycle.md). Assume $`\xi`$ leads, so $`2d<v(\gamma)`$ and the ordinary transverse split gives $`D_\pm`$, distinguished by $`Z/(U\sqrt{\xi})=\pm\sqrt{-1}`$ away from the cusps.

The $`L=1`$ part of the [contact cycle](dot1-quartic-pell-repeated-cusp-contact-cycle.md) still applies: use $`U v=s,\ W=U^3w,\ Z=U\sqrt{\xi}\,z`$. Only $`(k+\lambda/2)/s^2`$ and $`\sqrt{\xi}/s^2`$ enter the divided cubic on the contact component; the $`T^3-4(A-1)W^3`$ contribution cancels in reduction since $`T/U\equiv r U^2w`$. Terms from $`\upsilon,\gamma,\epsilon`$ in the divided quadric vanish, giving the same conic $`z^2+1+c_1v^2=0`$ and two thick attachments, one to each $`D_\pm`$.

At the opposite cusp $`W=1`$, pick $`v_p(\rho)=v(\gamma)-2d=9u/2-2d>0`$ and put
```math
q=L/U,\quad qv=\rho,\quad U=q^2 a,\quad L=q^3a,\quad
Z=q^2\sqrt{\xi}\,z ,
```
in the open where $`a`$ is a unit. Divide the cubic by $`q^6`$ and the quadric by $`\xi q^4`$. Expanding $`T=R+H+q^2(\sqrt{\xi}\,z-\lambda a/2)`$ about $`R`$ shows that the perturbations in the divided cubic vanish: the valuation losses are $`6v_p(\rho)`$ on $`H`$ and $`4v_p(\rho)`$ on the other two terms, strictly less than $`3u`$ and $`2u`$ respectively since $`2u<d`$. Thus the reduction of the cubic is $`a^3-r a^2=0`$, or $`a=r`$ on the specified open. The reduced quadric is
```math
z^2+a^2+c\,av=0,\qquad c=\overline{\gamma/(\xi\rho)}\ne0.
```
In fact the losses on the $`\upsilon,\epsilon`$ terms relative to $`\xi`$ are respectively $`2d+2v_p(\rho)=9u-2d<5u`$ and $`2d+4v_p(\rho)=18u-6d<6u`$, so both disappear. The $`\delta`$ term vanishes as well.

The branch $`q=0`$ is now a single smooth rational graph $`v=-(z^2+r^2)/(cr)`$, attached along $`q=v=0,\ z=\pm r\sqrt{-1}`$ to the two branches $`v=0`$. The divided equations have invertible Jacobian in $`a,z`$ at both nodes. The $`v=0`$ branches are exactly the same $`D_\pm`$ as in the first chart, by the ratio $`z/a`$ on the common ordinary transverse open. Thus both inner components join both outer components by normal thick nodes, making a cycle in the special dual graph as before. This cannot arise from a rational generic normalization. The exclusion does not depend on classifying the later reduced curves at the two cusp centers.
