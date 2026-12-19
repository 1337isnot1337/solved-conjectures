# Relative derivative sublevels close the linear-D branch

**Erdős dot 2, #145. Unreviewed partial result.** In the bottom full-power-four band, this closes the draft strip argument on components quadratic in the cofactor with genuinely linear coefficient $D(d)$ in cap $(6,3,1)$. It does not close the bottom cap with constant $D$, prove the fourth moment, or resolve Erdős #145.

## A bounded number of short intervals for relative derivative sublevels

Keep one fixed first-block component and use one normalized horizontal coordinate on that block. Write $W=A+Bf+Df^2$, $f=(1+\xi)^{-2}$, as before. Let $1\le i\le8$, and put $r'=r_1(h)+0.00002$ with $r_1(h)$ from the [cubic/quartic shear note](cap-631-dual-shear.md). Consider
```math
 \bigl\{\xi:\ |W(\xi)|\le X^{-ir'}|W^{(i)}(\xi)|\bigr\}.
```
On the block, this is a union of boundedly many intervals and points: square the comparison and clear denominators to get a polynomial inequality of bounded degree. Also $W\not\equiv0$; vanishing on the rational graph $q=n/d^2$ would give the cofactor-linear factor $d^2q-n$, contrary to absolute irreducibility of the quadratic.

On any component interval $I$ of positive length $\ell\le1$,
```math
 \sup_I |W^{(i)}|\ll \ell^{-i}\sup_I |W|.
```
For an elementary proof, write $W=R(\xi)/(1+\xi)^4$ with $\deg R\le10$. Rescale $I$ to $[0,1]$ and interpolate $R$ at eleven fixed equally spaced nodes there. Their Lagrange polynomials give derivative bounds of every fixed order in terms of $\sup_I|R|$ after rescaling. Differentiate the bounded reciprocal denominator by Leibniz; the denominator and its derivatives have uniform bounds throughout the original block. Hence $\ell\ll X^{-r'}$ by the defining comparison, since $\sup_I|W|>0$. The same conclusion holds if the squared comparison polynomial happens to vanish identically, by applying the interval argument directly. Isolated points need no interval length estimate.

The [dual shear bound](cap-631-dual-shear.md) counts all such observations, for all eight orders together, over the original first blocks with a fixed power saving. Count the fixed slope-root neighborhoods from the same note as well. This deletes observations, not entire stages. It is harmless if only a subset of the original strip points survives. For the surviving stages one can recenter at a surviving observation; changing between block and stage coordinates costs only bounded factors in each derivative. Keeping the chart and stage lengths and the separation tests unchanged, the surviving stage has $s\le r_1(h)$ up to bounded factors. As usual the strict certificate margins absorb fixed constants.

## Taylor bounds from one observation

At the chosen observation $W=-Ue-De^2$, so $|W|/M\ll X^{-v-E}$. Here $E$ is the sum of the clipped slope-root exponents and $v-E>0$ with room. For surviving observations the relative derivative tests give
```math
 |W_i|/M\ll X^{-(v+E-ir')}\quad(0\le i\le 8),
```
where $W_i$ is the centered Taylor coefficient. The ninth-order analytic tail is $O(M|\xi|^9)$ on a fixed disk, from the bounded coefficients of $B,D$ and $\deg A\le6$. This uses no comparability of a high derivative throughout a first block and no interpolation nodes for the Taylor bound. In particular there is no cap at $0.14$ on the jet exponents from this argument.

For a contour exponent $r\le s\le r_1(h)<r'$, the terms through degree $K$ cost exponent at least $v+E-K(r'-r)$. Splitting off the seventh and eighth terms gives the tail bounds from the original three-root proof with
```math
 q_7=v+E-7r',\qquad q_8=v+E-8r'
```
and with the ninth-order bound as before. These are both positive in the last box sweep. At the large circle use the same radius formulas with $6r'$ replacing $6(z+\mu)$ in the data constraint. For $K=6$ one may use the ordinary $O(M|\xi|^7)$ tail there. This replacement pertains only to estimates of $W$ on the contours. The determinant evaluation cost still uses the actual stage exponent $z$. Keeping the original $8\mu$ slack on the flag estimates is conservative.

## Completing the scope

The [exact last sweep](check_cap_631_three_root_markov.js) checks $0.412\le E\le0.4434$, $s\le r_1(h)$, for the remaining region $u\ge0.08,\ w\ge0.04$ after the root-free criterion. The upper bound is simply $3r_1(0.15789)$. It checks 181 boxes (361 visits; 13,826 corner tests), all with three poles retained. The existing stationary-face test and concavity proof apply: the changed data and both jet exponents are affine, and any dependence on the max defining $R$ still enters the saving with a nonpositive coefficient. The sector $E\le0.412$ is covered as in the [low-total](cap-631-three-root-low-and-obstruction.md) and [dual-shear](cap-631-dual-shear.md) notes; $u\le0.08$ or $w\le0.04$ uses the same complementary pole estimates. The direct root-neighborhood count handles the rest. Thus no comparable-radius three-root sector remains in this draft branch.

To collate the other root counts for genuinely linear $D$: when there are at most two near roots, a nearest exponent below $0.091$ is in the small-product root-free criterion. For larger nearest exponent, use the one-pole estimate when the second exponent is at most $0.08$ and the balanced or uneven pair estimates otherwise (the outside exponent in the pair estimate is zero). The balanced pair is away from the stage-width exception after the direct root-neighborhood count. Four near roots are handled by the [four-root cover](cap-631-four-root-cover.md), and five by the [degree-seven shear and small-product split](cap-630-raw-block-shear.md#linear-quadratic-coefficient-degree-seven-and-the-five-root-split). The slope numerator has degree at most five. For those previously proved branches one can keep their own original count and subdivision without invoking the new Taylor conditions. The conclusion is limited to the genuinely linear-$`D`$ quadratic components, under the existing first-stage and chart construction.
