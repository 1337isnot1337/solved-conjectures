# Localize the three-root branch with nonconstant linear D

**Erdős dot 2, #145. Unreviewed partial checkpoint.** This treats several sectors of the three-close-root case in the bottom power-four band, with a genuinely linear quadratic coefficient $D$. It does not close the full three-root branch, the lower-width comparison, or the fourth moment.

Use the $(6,3,1)$ notation and bottom band of the [four-root checkpoint](cap-631-four-root-cover.md). Here there are exactly three roots in the small fixed disk and any others are outside. Let $s\ge u\ge w\ge0$ be the clipped exponents and $E=s+u+w$, with $`h-\mu\le z\le(3+7p_*-2v)/16+\mu`$. The original curve on each initial block is absolutely irreducible and belongs to the fixed first auxiliary relation. All aggregate counts below are for each such component on its initial block. The $E<0.215$ root-free and one/pair-pole arguments from the preceding notes still apply.

## Count the observations near a slope root without testing the pole determinant

For a fixed component, the zeros in the original $d$ coordinate of the model slope are the zeros of $d^2B(d)+2nD(d)$. These are fixed throughout the first block, even if the normalization center or the second auxiliary relation changes. If
```math
 s\ge r_0(h)=0.15062-0.88(h-0.15789),
```
then every observation of that stage is within $O(PX^{-r_0})$ of the real part of one of these roots. Indeed $s$ is clipped at $z$, and the width of the stage is $O(PX^{-z})$. There are only boundedly many such intervals on the component, not one per chart piece.

Apply the [raw simultaneous shear](cap-630-raw-block-shear.md) in these intervals with $r=r_0$. The approximating cubic integer coefficient is nonzero since $p<2/9$. The linear $D$ term therefore gives degree seven. At the upper $p$ boundary the exponent is bounded by $`t+(1/3+p_*-3r_0)/7`$, which is strictly below $h$ at the lower endpoint. It increases less rapidly than $h$ along that boundary: $t'<0.428$ and $(4/3+3(0.88))/7<0.568$. This gives the power saving throughout the bottom band. The argument applies regardless of the total $E$ and does not use a Taylor-jet nonvanishing condition.

## The derivative count through order nine

The coefficient map from normalized $B_0,\ldots,B_3,D_0,D_1$ to $(U_0,U_1,U_2,W_7,W_8,W_9)$ has determinant $85$. With three roots in the fixed small disk, the first three slope jets are small relative to $M$. Thus at least one of $W_7,W_8,W_9$ is bounded below in modulus in units of $M$. On an entire first block that derivative stays comparable because all higher derivatives are $O(M)$. For $E\ge0.515$ use its sublevel intervals with the weakest possible width exponent $r=(v+0.515)/9$. The degree-seven raw bound still gives $`t+(1/3+p_*-3r)/7<h`$ at the lower endpoint and along the band. This argument uses equally spaced real points for the sublevel length; it does not require an extra separated lattice observation for a ninth divided difference.

Elsewhere in the three-root case, use relative block counts for large seventh or eighth jets. For $j=7,8$, take $e_7=0.215$, $e_8=0.365$. If $E\ge e_j$ and $|W_j|\ge M X^{-\min(0.136,E-e_j)}$, the derivative of order $j$ stays comparable on the first block since $t>0.136$ and the next derivative is $O(M)$. The qualifying points have $|W|\ll |W_j|X^{-v-e_j}$ and the raw shear works at $r=(v+e_j)/j$. Thus one is left with the simultaneous bounds
```math
 |W_7|\ll M X^{-q_7},\quad |W_8|\ll M X^{-q_8},\qquad
 q_j=\max(0,\min(0.136,E-e_j)).
```
When $E<e_j$ the corresponding bound is merely the ordinary $O(M)$ Taylor bound.

## Partial exact cover of the remaining pole domain

Use the [linear-$`D`$ contour classifier](cap-631-four-root-cover.md) with three clipped roots, i.e. add a fourth root exponent $a=0$ in the formulas; the actual remaining roots contribute only bounded factors. The initial root-free region $`s\le2z-p_*-2\varepsilon`$ still follows from $E\le3s\le4s$ as before. For the remaining region select the nearest one, two, or three roots and group them into consecutive flags. Interpolation now takes advantage of both small Taylor coefficients: the tails for orders 6, 7 and 8 have exponents
```math
 \min(7r+q_7,8r+q_8,9r),\qquad
 \min(8r+q_8,9r),\qquad
 9r
```
at a contour of exponent $r$. For this use the interpolation remainder separately on the two indicated monomials and on the next analytic tail. The data terms and all pole-rank and large-circle conditions are the same as before. When all three poles are selected the large circle can take $R=\varepsilon$: its degree-six data test is $v+E>6(z+\mu)$ and its tail is already small since $7R>6R$.

The exact certificate uses five affine coordinates $(h,z,s,u,E)$ with $w=E-s-u$, and checks 32 vertices per accepted box. The shared proof of concavity applies with the minima of the new tail terms, since $q_7$ and $q_8$ are minima of affine terms on their sign pieces. Where a box crosses $E=e_8$, either subdivide at the breakpoint or use the concave lower estimate $q_8=\min(0.136,E-e_8)$ instead of truncating below at zero; below the cutoff it may be negative, but this only weakens the ordinary coefficient bound. In the code, piecewise comparisons across this breakpoint can be certified by using the same lower branch throughout any box that crosses it.

The [checkpoint checker](check_cap_631_three_root_far.js) certifies the sector $0.380\le E\le0.515$ and $s\le z-0.018$, with the ordinary root-free boundary excluded. All 2,934 accepted boxes use three separate flags; there are 5,867 visits and no uncovered box. This range stays above the $q_8$ breakpoint. The checker also verifies the two independent raw localization budgets and the ninth-jet determinant from the first parts of the note. The three-root regions closer to the stage scale, but below the direct raw-localization cutoff or outside the displayed total-exponent band, are not all covered by these checks.
