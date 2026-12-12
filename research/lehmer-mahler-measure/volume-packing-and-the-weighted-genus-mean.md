# Disjoint tube volume and the weighted genus mean

Let $`F`$ be the trace field of a Salem number of measure at most $`B`$, let $`d=[F:\mathbb Q]`$ be even, and use the quaternion construction split at every finite place. Put $`D=|\mathop{\mathrm{disc}}F|`$ and assume $`d\to\infty`$ and $`D^{1/d}\to\infty`$. Give every marked record $`(a,i)`$ an admissible radius $`s_{a,i}\ge0`$ in the five-dimensional hyperbolic quotient. Open tubes about distinct lifts are disjoint, coincident geometric axes have the same radius, and omitted axes have radius zero. The binary class $`a`$ has uniform law on a group of size $`h`$. The quaternion probability is $`\pi_i=1/(m_H w_i)`$, with $`w_i`$ the order of the rotation group. Write $`\bar A_a=\sum_i\pi_i A_5(s_{a,i})`$ for the mean physical tube factor in a binary class.

## A bound from the total physical volume

The tube volume in the oriented stabilizer quotient is $`L |S^3|\sinh^4(s_{a,i})/(4w_i)`$, where $`L`$ is the primitive period. The oriented labels inject into oriented geometric axes, and forgetting orientation has weighted covering degree at most two. Summing over all labels therefore costs at most an absolute multiple of the total physical volume $`V`$. We have $`V\le C_B^dD^{15/2}`$, $`m_H\ge C^{-d}D^3`$, and $`L^{-1}\le C_B^d`$. Consequently
```math
 \begin{aligned}
  \sum_a\sum_i\pi_i\sinh^4(s_{a,i}) &\le C_B^d D^{9/2},
  \\ \sum_a\bar A_a^2 &\le C_B^d D^{9/2},\qquad
  \max_a\bar A_a\le C_B^dD^{9/4}.
 \end{aligned}                                                       \tag{VP1}
```
The second line uses $`A_5(s)\le\pi^2\sinh^2(s)`$ and Cauchy–Schwarz in $`i`$. In particular, for each fixed $`0<\eta<1/8`$,
```math
 \sum_a\Pr_i\{s_{a,i}>(5/4-\eta)\log D\}
                 \le D^{-1/2+4\eta+o_B(1)}.                         \tag{VP2}
```
The left side sums over binary classes without a factor $`1/h`$. These bounds allow arbitrary asymmetry across inverse binary classes. [Oriented record multiplicities JP3–JP4](joint-binary-quaternion-packet.md). [Cyclic tube volume and physical tube factor](all-period-preserving-lifts-in-the-congruence-tower.md#weights-and-separately-chosen-radii). [Volume and quaternion mass estimates CP7](common-perpendiculars-and-normal-directions.md).

## Which binary coordinates can carry the weighted mean?

Let $`T`$ denote the physical quaternion genus-mean synthesis, $`J`$ the averaging map in $`i`$, and $`A=hLT^*T`$. Let $`H_2`$ be the subgroup of binary classes translating the first-frequency rows. For $`U\ge1`$ let $`\mathcal C_U`$ be the union of the $`H_2`$-cosets of all input coordinates appearing in the pure arithmetic rows of effective ideal norm at most $`U`$. The denominator ideal is the one for the given compact shell. At fixed denominator ideal and effective ideal $`\mathfrak n`$, taking ratios of admissible pairs in the ideal formula shows that every label is in one of at most $`\tau_F(\mathfrak n)`$ such cosets. The number of denominator ideals is $`\exp(o_B(d))`$. Summing over $`N\mathfrak n\le U`$ gives, for each fixed $`\epsilon>0`$,
```math
    |\mathcal C_U/H_2|\le \exp(o_{B,\epsilon}(d))\,U^{1+\epsilon}.
```
Let $`Q`$ be the coordinate projection away from $`\mathcal C_U`$. This kills every retained row. For the remaining pure rows the row and column sum bounds preceding (8) give squared synthesis norm at most $`D^{-2+o_B(1)}U^{-1+\epsilon}`$ in units of $`A`$. Indeed the fixed-ideal bound sums with $`\sum_{N\mathfrak n>U}\tau_F(\mathfrak n)^2/(N\mathfrak n)^2\le U^{-1+\epsilon}\zeta_F(1+\epsilon)^4`$ for $`0<\epsilon<1`$. The full pure Gram differs from $`A`$ by at most $`D^{-5/2+o_B(1)}`$ in operator norm. [Fixed-ideal bounds, approximation and coset count (7)–(9)](sharp-period-scale-from-the-dyadic-weil-action.md).

Write $`D_{\rm out}`$ for the diagonal tube weights restricted to $`a\notin\mathcal C_U`$, with zero elsewhere. Since $`JD_{\rm out}J^*`$ is diagonal with entries $`\bar A_a`$ on these classes, the bound for $`QAQ`$ and (VP1) give
```math
 hL\|TJ D_{\rm out}^{1/2}\|^2
 \le D^{9/4+o_B(1)}
    \big(D^{-2+o_B(1)}U^{-1+\epsilon}+D^{-5/2+o_B(1)}\big).          \tag{VP3}
```
At $`U=D^{1/4+\gamma}`$ for fixed $`0<\gamma<1/2`$, this is at most $`D^{-\min(\gamma,1/4)+o_B(1)}`$ and only $`D^{1/4+\gamma+o_B(1)}`$ cosets are retained. These exponents follow by taking a limit superior for each fixed $`\epsilon>0`$ and then letting $`\epsilon`$ decrease to zero. Each coset may have $`|H_2|`$ binary classes. [Conditional means and weighting IR3](paired-tube-radii-and-the-weighted-unit-spectrum.md).

## Joint period energy with arbitrary admissible radii

Fix $`0<\eta<1/8`$, take $`U=D^{1/4+\eta}`$, and put $`\Delta_{a,i}=(s_{a,i}-s_{a^{-1},i})_+`$. Consider the union of the following two sets.
```math
 \begin{aligned}
 &\{(a,i):s_{a,i}>(5/4-\eta)\log D\},
 \\ &\{(a,i):a\in\mathcal C_U,\quad
       s_{a,i}>(1-\eta)\log D,\quad
       \Delta_{a,i}>(1/2-\eta)\log D\}.
 \end{aligned}                                                       \tag{VP4}
```
On the complement the full normalized squared joint period norm is at most $`D^{-\eta+o_B(1)}`$. Keep the original weight there and set all other weights to zero. The centered synthesis $`\mathcal T P_{\rm c}`$ has normalized squared norm at most $`D^{-5/2+o_B(1)}`$, and every retained weight is at most $`C D^{5/2-2\eta}`$. For the mean synthesis partition the complement into disjoint parts by first taking labels outside $`\mathcal C_U`$, then those with radius at most $`(1-\eta)\log D`$, then those remaining. The first part satisfies (VP3) by positivity. The second has weight at most $`CD^{2-2\eta}`$ and the unweighted mean has normalized squared norm at most $`D^{-2+o_B(1)}`$. On the last part use $`A_5(s_{a,i})\le C D^{1/2-\eta}\exp(s_{a,i}+s_{a^{-1},i})`$. Its conditional mean is at most $`D^{2-\eta+o_B(1)}`$ by the inverse-class moment. The output mean covariances add on disjoint record sets. The triangle inequality combines mean and centered synthesis on the complement. [Centered and inverse-class bounds (11)–(13)](sharp-period-scale-from-the-dyadic-weil-action.md#where-a-tube-weighted-period-of-exponential-size-would-have-to-occur).

All bounds on squared synthesis norms here also hold at the stated discriminant exponents after applying the inverse square root of the positive scalar Rallis operator to the output. Its squared operator norm on the period range is at most $`4^d\exp(o_B(d))=D^{o_B(1)}`$. If the full ordinary or inverse-weighted squared norm, in the same normalization, reaches $`c^d`$ for some fixed $`c>0`$, (VP4) therefore carries a fraction tending to one of its top output Rayleigh quotient. The volume bound limits the first set by (VP2). Determining the energy on this union still requires a joint estimate on geodesic radii and period coefficients. [Uniform scalar frame RF2](the-flat-binary-frame-at-all-ramified-dyadic-places.md).

## The cost of an individual binary label

Write $`m(a)`$ for the smallest effective ideal norm at which the $`H_2`$-coset of $`a`$ occurs in a pure row, and set $`m(a)=\infty`$ if it never occurs. The second set in (VP4) can be replaced by the smaller set given by all four conditions
```math
 \begin{aligned}
 m(a)&\le D^{1/4+\eta},&
 \bar A_a&> D^{2-\eta}m(a),
 \\ s_{a,i}&>(1-\eta)\log D+\tfrac12\log m(a),&
 \Delta_{a,i}&>(1/2-\eta)\log D+\log m(a).
 \end{aligned}                                                       \tag{VP5}
```
The same $`D^{-\eta+o_B(1)}`$ bound holds on the complement of this new union. For any $`1\le V\le D^{1/4+\eta}`$, the unweighted genus-mean Gram restricted to $`m(a)\ge V`$ has norm at most $`D^{-2+o_B(1)}/V`$. For $`V>1`$ apply the high-row argument above to rows of norm at least $`V`$ and absorb the $`D^{-5/2+o_B(1)}`$ error using $`V\le D^{1/2}`$. For $`V=1`$ use the full Gram estimate. The discriminant exponent error is uniform over this range since $`V^\epsilon\le D^\epsilon`$ for every fixed $`\epsilon>0`$.

Group retained classes by dyadic intervals $`V\le m(a)<2V`$. On one interval the labels failing the average condition have conditional means at most $`2V D^{2-\eta}`$. The weights failing the radius condition are each at most $`C V D^{2-2\eta}`$. Those failing the imbalance condition are at most $`C V D^{1/2-\eta}\exp(s_{a,i}+s_{a^{-1},i})`$, so their conditional mean is at most $`V D^{2-\eta+o_B(1)}`$ by IR1. In each case $`V`$ cancels the $`1/V`$ in the restricted Gram. Summing over $`O(\log D)`$ intervals and using the same centered estimate proves (VP5).

For $`0\le\delta\le1/4+\eta`$, the surviving portion of the second set with $`m(a)\ge D^\delta`$ thus uses at most
```math
                 D^{1/2+2\eta-2\delta+o_B(1)}                       \tag{VP6}
```
**individual binary classes**, including the multiplicity within each $`H_2`$-coset. Each surviving class spends at least $`D^{4-2\eta+2\delta}`$ of the squared-mean budget in (VP1). Classes with $`a=a^{-1}`$ cannot satisfy (VP5). At $`\delta=1/4`$ the bound becomes $`D^{2\eta+o_B(1)}`$. The first set in (VP4) still satisfies the summed probability bound in (VP2).
