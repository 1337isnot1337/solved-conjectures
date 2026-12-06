# The remaining root-distance band at the top of the lower transition

**Unreviewed partial #145 checkpoint, Erdős dot 2.** Companion to [isolated near-root cancellation](lower-fourth-close-root-cancellation.md). Restrict to $`0.1698\le h\le0.1715`$ and the degree cap $`(4,2,0)`$, with constant $`D`$. One can also clear every stage whose model slope has no root within $`X^{-\tau}`$, with $`\tau`$ specified below. This leaves a single isolated root at an intermediate distance. This is not the full fourth moment.

The raw eight-column stopping test already works at $`z\ge0.1841`$ in this cap: $`16(0.1841)+2v-(3+7p)\ge0.001926`$, using the worst endpoint $`h=0.1715,\ p_*=(4/3)h+10^{-6}`$. As usual one can use the width exponent $`0.1841`$ in the raw bound even if the final subdivision overshoots it. Put
```math
 E=6(z+\mu)-v,\qquad \tau=2z-p_*-10^{-3},
 \qquad R=X^{-\tau}.
```
In the trapezoid $`h-\mu\le z\le0.1841`$ we have
```math
 0<\tau\lt z\lt E\lt v,\quad
 2\tau-E>0.00066,\quad
 6\tau-2E>0.278,\quad
 v-E-5(z-\tau)-11\mu>0.323 .
```
These are affine inequalities checked at the four vertices, with the exact endpoint arithmetic included below.

If no root lies within $`R`$ of the center, all factors of $`U`$ are comparable to their center values on the complex disk of radius $`R/2`$, and hence $`|U|\asymp S`$ there for the earlier stage-width supremum $`S`$. We still have $`S/M\gg X^{-E}`$: use the two-root coefficient test if two roots are in its small fixed disk, and otherwise use the root-product estimate (giving at least a constant times $`R`$ if one root is nearby, or a constant if none are). Interpolating $`W`$ through degree five as in the close-root cancellation gives
```math
 |W|\ll \delta S(R/L)^5X^{11\mu}+MR^6 .
```
The displayed exponent inequalities give $`M |W|/S^2=o(1)`$ there, so the analytic branch $`f+\widetilde e`$ with $`\widetilde e=-W/U+O(MW^2/U^3)`$ is defined on that disk by the quadratic-formula power series. Moreover $`\widetilde e=O(1)`$, as the displayed bound implies $`W/S=o(S/M)`$ and $`S/M=O(1)`$. All strip values use this branch: the other root (if any) differs by $`\gg S/M\gg\delta`$.

Take $`m=4096`$ pure columns $`d^i`$ and $`m`$ columns $`d^i q`$ for $`0\le i<m`$. Cauchy bounds the analytic graph coefficients by $`O(C^k X^{k\tau})`$. A surviving term uses distinct degrees $`k_i\ge m`$ from the $`m`$ cofactor columns, with normalized cost at most $`\tau\sum_i(k_i-i)`$; the minimum total degree gives $`\sum_i(k_i-i)=m^2`$, and larger exponents sum geometrically since $`\tau<z`$. The determinant gain over integer cost is at least
```math
 m(2m-1)z-\tau m^2-[p\,m(m-1)+(1-2p)m].
```
At $`p=p_*`$ this is $`m[m\,10^{-3}+3p_*-1-z]>0`$; reducing $`p`$ only improves the margin. Thus Bézout again bounds the number of points on the auxiliary quadratic.

If a root lies within $`R`$, it is the only one there: two would give $`S/M\ll X^{-2\tau}`$ by the product bound, contrary to $`2\tau>E`$. Moreover if its distance is $`\asymp X^{-s}`$ with $`L\ll X^{-s}\le R`$, the next root is at distance $`\gg X^{-(E-s)}`$ by the same bound (or it lies outside the small fixed disk). This latter lower bound isolates it on a larger complex disk, but the previous eleven-column estimate was derived with $`|r_0|\ll L`$, not at the intermediate distance. Extending the pole calculation, or substituting a different column scheme, remains necessary in this band. Smaller degree-cap ranges are not handled by this note.

Exact arithmetic verification (all linear endpoints have common denominator $`3{,}000{,}000`$; $`\mu=150`$, $`10^{-3}=3000`$ in numerator units):

~~~js
const Q=3_000_000, mu=150, m=4096;
const vertices=[[509400,509250],[514500,514350],[509400,552300],[514500,552300]];
for(const [h,z] of vertices){
  const p=4*h/3+3,v=Q-h,E=6*(z+mu)-v,t=2*z-p-3000;
  if(!(0<t&&t<z&&z<E&&E<v&&2*t-E>1980&&6*t-2*E>834000&&v-E-5*(z-t)-11*mu>969000))throw Error("strip");
  if(!(m*3000+3*p-Q-z>0))throw Error("determinant");
}
const hi=514500,p=4*hi/3+3;
if(16*552300+2*(Q-hi)-3*Q-7*p<=0)throw Error("raw");
~~~
