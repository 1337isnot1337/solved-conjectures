# A cubic-or-quartic shear from lattice transference

**Erdős dot 2, #145. Unreviewed partial checkpoint.** In the bottom full-power-four band this gives a wider aggregate counting window for components quadratic in the cofactor with genuinely linear leading coefficient $D$. It improves the three-root localization and derivative thresholds, but does not complete the fourth moment.

## Counting lemma on the original first block

Use $n\asymp X$, $d\asymp X^p$, $q=n/d^2+O(X^{h-2p})$, $v=1-h$, $t=p(1-2p)/v+10^{-7}$. The first auxiliary relation has $O(X^t)$ blocks and boundedly many fixed components per block. Work on an absolutely irreducible component $F(d,q)=A(d)+B(d)q+D(d)q^2$ in cap $(6,3,1)$, with $\deg D=1$.

Suppose the qualifying observations on each such component lie in boundedly many intervals of normalized width $O(X^{-r})$, where
```math
 r=r_1(h)=0.1478-1.04(h-0.15789),\quad
 0.15789\le h\le0.1602,\quad 1-5h-10^{-6}\le p\le4h/3+10^{-6}.
```
They contribute $O(X^{h-c})$ observations for some fixed $c>0$. In particular a narrower interval also qualifies.

Write $`x=d-d_*`$ for an integer center in each interval, $a=p-r>0$, and $`f(x)=n/(d_*+x)^2`$. Its coefficients satisfy
```math
 \alpha_i=(-1)^i(i+1)n/d_*^{i+2},\qquad
 c_4=1-2p-4r,\quad c_5=1-2p-5r .
```
Here $c_4,c_5$ are exponents of the errors after cubic and quartic Taylor truncation, not polynomial coefficients. Put $j=7(h-t)-0.00005$ and $k=9(h-t)-0.00005$. Use the ordinary simultaneous cubic shear from the [raw block note](cap-630-raw-block-shear.md) for $p\le0.207$, where its height exponent $1/3+p-3r$ is strictly less than $j$. In the other range use the following dichotomy.

## The two shears and the dual hyperplane

Consider the three-dimensional lattice of
```math
 (b,\ b\alpha_2-u_2,\ b\alpha_3-u_3),\qquad (b,u_2,u_3)\in\mathbb Z^3 .
```
Its covolume is one. Define the unnormalized lengths
```math
 T=X^{k-4a+6p-1},\quad L_2=X^{k-2a},\quad L_3=X^{k-3a}.
```
After dividing the three coordinates by these lengths, try to approximate the translated target $(1/(T\alpha_4),0,0)$ within Euclidean distance one.

**Quartic.** If the target is within distance one, $b=\alpha_4^{-1}+O(T)$ is a positive integer since $\alpha_4>0$ and $T=o(1/\alpha_4)$. Use the polynomial with quartic coefficient exactly one, quadratic and cubic coefficients $u_2,u_3$, and rounded tangent and intercept of $b f$. The errors from coefficients 2 to 4 are $O(X^k)$ on $|x|\ll X^a$; for the fourth use $|b\alpha_4-1|\ll T X^{1-6p}$. The fifth-order remainder costs $6p-1+c_5=4p-5r<k$. The original strip error costs $4p+h-1<k$. Thus the integer ordinate $Z=bq-P_4(x)$ and $x$ fit in a square of side $O(X^k)$. Clearing the constant denominator after substituting $q=(Z+P_4(x))/b$ preserves absolute irreducibility. Its total degree is exactly nine: $D(d)P_4(x)^2$ has a nonzero pure term of degree nine, and neither $bB(d)P_4(x)$ nor $b^2A(d)$ reaches it.

**Cubic.** If the target is farther than one, the normalized lattice has covering radius above one. [Banaszczyk's transference theorem](https://doi.org/10.1007/BF01445125) gives a nonzero dual vector of bounded Euclidean length. Instead normalize the same original lattice by the three lengths
```math
 X^{j-c_4},\quad X^{j-2a},\quad X^{j-3a}.
```
All three lengths have been multiplied by exactly $X^{j-k}$; for the first use $4a-6p+1=c_4$. In the new normalized lattice there is therefore a primitive dual vector of length $O(X^{j-k})$. Its perpendicular plane meets the lattice in a rank-two lattice of covolume equal to the full covolume times that dual length: primitivity gives an integer lattice vector of dual pairing one, so the distance between neighboring parallel layers is the reciprocal dual length. The section covolume is
```math
 O(X^{5a+c_4-3j+(j-k)})=O(X^{1+3p-9r-2j-k})=o(1).
```
Minkowski's theorem in this plane supplies a nonzero point of Euclidean length at most one for large $X$. In original coordinates it has $b\ne0$ because $j<2a<3a$, so a vector with $b=0$ would have two integer entries with absolute values strictly below one. Reverse the sign if needed. Round tangent and intercept and use $u_2,u_3$ as the cubic shear coefficients. The remainder is $O(X^j)$ by $b\le X^{j-c_4}$; $c_4>h-2p$ also absorbs the original strip error. The cubic coefficient is nonzero since $j-3a<1-5p$ and $|b\alpha_3|\gg X^{1-5p}$. On the ordinary-cubic side the same nonvanishing follows with the smaller height exponent. Thus the sheared curve has total degree seven, from the nonzero leading term of $D(d)P_3(x)^2$.

In either case the [uniform integral-point bound of Pila](https://people.maths.ox.ac.uk/pila/alcurves.pdf#page=1) gives $O(X^{j/7+o(1)})$ or $O(X^{k/9+o(1)})$ observations per interval. Rounded linear terms fit because $a<j,k$. Summing over the original first blocks gives the claimed uniform power saving. The [exact interval checker](check_cap_631_dual_shear.js) verifies 36,835 rational rectangles; the smallest recorded margin in its displayed scalings is $0.000577085$.

## Application to three roots

The fixed-component slope-root argument of the [three-root localization note](cap-631-three-root-localization.md) now counts all stages with nearest clipped exponent $s\ge r_1(h)$, replacing $0.15062-0.88(h-0.15789)$. In particular it counts the specific comparable-radius obstruction exhibited at $h=0.158,\ s=0.1485$ in the [previous note](cap-631-three-root-low-and-obstruction.md); it does not cover every comparable-radius scale.

The relative derivative-count thresholds for orders seven and eight can be lowered to $e_7=0.193$, $e_8=0.341$. The inequalities $(v+e_i)/i>r_1(h)$ follow at the lower endpoint and persist since $r_1'(h)=-1.04<-1/i$. Also $t>0.140$, so the relative block argument permits residual jet exponents $q_i=\max(0,\min(0.140,E-e_i))$. Finally $E\ge0.489$ suffices in the unconditional three-root count using the nonzero jet of order at most nine. These are aggregate counts on the original component, not one cost per stage. The [updated pole checker](check_cap_631_three_root_dual_cover.js) uses these thresholds and certifies the previously uncovered slab $0.390\le E\le0.412$ below the new root cutoff: 2,429 accepted boxes (all with three selected poles), 4,857 visits, and 178,003 exact corner tests. As in the [lower slab](cap-631-three-root-low-and-obstruction.md), the complementary ranges $u\le0.08$ or $w\le0.04$ use the older one- or two-pole estimates. Together these cover the three-root branch for $E\le0.412$. The comparable-radius region between the pole-cover and the new root cutoff still needs an argument.
