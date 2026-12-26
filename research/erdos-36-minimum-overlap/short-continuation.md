# Continuing a short exchange past the solid ends in Erdős #36

**Partial results. Independent mathematical review pending.** Orient a balanced word with red on the left and blue on the right. Positive shifts count red followed by blue. This note separates the two tasks of lowering the positive peak and removing the remaining negative ties.

* When the longer solid end run is at most twice the shorter, it suffices to lower the positive peak by arbitrarily small exchanges on a fixed grid at distances **strictly below** the shorter end length. Negative maximizing intervals can be arbitrarily long. The conclusion gives nonnegative ordinary exchanges on the original word, possibly at much larger distances.
* A condition on the first blue and the last red allows even a **fixed** initial exchange, with the short-distance weights retained. The [unit-distance test](unit-cell-range.md#the-test) on positive interiors alone then suffices. Some examples have a positive unit slope inside a positive run.
* Under a concavity condition we determine the exact short range for each side and for the full peak. The positive threshold can depend on where the slope changes inside a run. It can also depend on the opposite counts **beyond** the run. When the positive threshold is below the shorter end length, the first result above removes the restriction on negative ties.

The [reverse transfer](reverse-end-transfer.md) treated isolated and adjacent positive maxima and some triples. The [first-blue and last-red argument](outer-blue-red.md) required a particular small direction. Here a short mixture is held fixed while we recompute slopes at the resulting fractional profile. The later columns all act on the original binary word. No rank assumption is needed for the two ordinary constructions above.

## Statement on a fixed grid

If necessary reverse the word and swap colors simultaneously so that the longer solid end is on the left. This preserves all signed overlaps and the exchange rule. Index the $`L=2n`$ cells by $`0,\ldots,e=L-1`$. Write $`a,b`$ for red and blue, with $`n`$ of each and zero extensions. Put
```math
 [x,y]_k=\sum_i x_i y_{i+k},\qquad C(k)=[a,b]_k,\qquad m=\max_k C(k),
```
```math
 q=\min\{i:b_i=1\},\qquad h=\min\{i:a_{e-i}=1\},\qquad
 q\ge h\ge1,\qquad D=e-q-h.
```
The ordinary column $`V_s`$ adds $`a_t-a_i`$ at $`i`$ for each on-board neighbor $`t=i\pm s`$. Each column preserves mass. A real exchange uses the same rule on unit steps. The target is a profile in the unit box of the same mass with maximum over **all real lags** strictly below $`m`$. This excludes finite attainment by the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Continuation theorem.** Begin with
```math
 a^0=a+\sum_{p=1}^h w_p V_p,\qquad
 w_p\ge0,\qquad 2\sum_p w_p\lt1 .
 \tag{1}
```
Require the overlap of $`a^0`$ to be strictly below $`m`$ at every grid lag $`k\ge-h`$. The negative lags here are already slack in the original word. Indeed $`C(j)>C(-j)`$ through $`1\le j\le q`$ by [prefix cancellation](outer-blue-red.md#statement). Write $`S`$ for the real span of the distance columns.

There is a balanced profile with lower peak. For **ordinary exchanges**, any of the following suffices.

1. **Direct.** $`D>0`$ and $`C(D)=0`$. One can keep all the initial weights and add nonnegative weights. If the initial profile has no remaining equalities, it already works.
2. **Span.** All $`w_p\lt1/n`$ and $`\mathbf e_q-\mathbf e_{e-h}\in S`$, with $`\mathbf e_i`$ denoting a cell basis vector.
3. **Reversal.** All $`w_p\lt1/n`$, $`w_h=0`$ and $`q,h`$ are even. Require either $`q\le2h`$ or a red run immediately inside the right blue run of length at least $`(\lfloor q/h\rfloor-1)h`$.

All statements are on the chosen grid. In particular if arbitrarily small mixtures on one fixed grid at distances below $`h`$ lower the nonnegative peak, one can first double the grid to make the lengths even. Take the weights small enough on that grid to retain the negative slack and meet the weight bounds. Repeating each cell and scaling all distances by the same factor preserves the normalized overlap by change of variable.

## Proof

Use $`F(t)=C(-t)`$ for $`t\ge0`$, interpolating, and set $`F(-t)=F(t)+t`$ for $`t>0`$. We have $`F\le m`$ on $`[-h,\infty)`$. For a short mixture with weights $`w_p`$ let
```math
 K=\Big(1-2\sum_p w_p\Big)\delta_0+
 \sum_p w_p(\delta_p+\delta_{-p}).
```
By [the short convolution identity](opposite-end-exchanges.md#two-convolution-identities) its overlap at $`-j`$ is $`(K*K*F)(j)`$ for $`j\ge0`$. This uses red continued by one on the left and zero on the right. Thus for $`j>h`$ it cannot exceed $`m`$. With all weights positive through distance $`H\le h`$ and zero beyond, equality there requires
```math
 F=m\quad\text{on }[j-2H,j+2H].
 \tag{2}
```
The interval cannot meet zero. Each negative contact magnitude exceeds $`q`$ and is at most $`D`$, since the first blue and last red have separation $`D`$.

### Adding the transfer

For the profile, direct and span conclusions, make the weights strictly positive through $`H=h`$ by arbitrarily small additions. In the reversal version do this through $`H=h-1`$. Retain all required strict inequalities. If no negative ties remain, stop. Otherwise let $`R(j)`$ be the radius of the original constant interval about $`j`$ in (2), measured in grid steps.

Use
```math
 T=\mathbf e_q-\mathbf e_{e-h}
 \tag{3}
```
in the first three versions. In the direct case $`T=V_D`$, since at this separation there is just one blue followed by red and no red followed by blue. The positive central mass in $`K`$ leaves room for this inward transfer.

In the reversal version use exactly [the signed ordinary transfer (4)–(5)](reverse-end-transfer.md#signed-ordinary-columns-for-the-transfer). For clarity its entries are as follows.

* Put $`d=h\lfloor q/h\rfloor-1`$. If all right depths $`h,\ldots,d`$ are red, including the empty condition, add two at left depth $`d`$ and subtract two at right depth $`h-1`$.
* Otherwise $`q=2h`$. Add one at each left depth $`h,\ldots,2h-1`$. For each right depth $`v`$ in that range, subtract one at $`v`$ if it is blue and at $`2h-1-v`$ if red. Thus depth $`h-1`$ and at least one depth $`v\ge h`$ are used on the right.

Take $`\eta>0`$ small. In the reversal version **also** set $`w_h=\eta`$. From now on $`K`$ includes this added weight. Our intermediate profile is
```math
 a'=a+\sum_{p=1}^h w_pV_p+\eta T .
 \tag{4}
```
It is feasible. Indeed in the first reversal case both cells have moved inward under distances below $`h`$ since $`q-d\le h-1`$. In the second case every affected cell has an opposite-color neighbor within distance $`h`$. The weight $`\eta`$ at $`h`$ covers the unit reversal at any cell first reached at that distance. The already strict inequalities persist for small $`\eta`$.

For ease of notation use two rows. The increase on the left of $`T`$ is recorded by nonnegative $`\tau_i`$ at the indicated left depths, and the decrease on the right by nonnegative $`\tau_i`$ at the indicated right depths. Set all other $`\tau_i`$ in each row to zero.
```math
 \begin{array}{c|ccc}
 & f(v)&c_i&\ell
 \\ \hline
 \text{left}& a_v& b_i&q
 \\ \text{right}& b_{e-v}&a_{e-i}&h
 \end{array}
 \qquad M(v)=\sum_{\mathrm{rows}}\sum_i\tau_i f(v+i) .
```
At a remaining equality from (2), the two ends of $`T`$ cannot interact at distance $`j`$. Within one end the separations are at most $`q`$. Between ends they are at least $`D`$ for (3) and at least $`D-h+2`$ for reversal, whereas $`j\le D-2H`$. Thus $`[T,T]_j=0`$. The outer translates by $`j`$ are off the board. The inner ones and their neighborhoods through distance $`h`$ are on it by (2).

The exact contribution of adding $`\eta T`$ to the short mixture in (4) is therefore $`-\eta(K*M)(j)`$. Indeed the inner translated colors in the short mixture are $`K*f`$ in each row. In reversal, adding the weight at $`h`$ before computing this contribution could only preserve or lower the original equality by the convolution formula. All coefficients of $`K`$ through $`h`$ are now positive. Hence every remaining equality satisfies
```math
 R(j)\ge 2h,\qquad M=0\text{ on }[j-h,j+h].
 \tag{5}
```

### Slopes at the changed profile

At $`a'`$ test the original columns $`V_s`$ in order for $`s=h+1,h+2,\ldots`$. Keep just the ties on which all slopes so far have vanished. We prove inductively that before testing $`s`$ they satisfy
```math
 R(j)\ge s+h-1,\qquad M=0\text{ on }[j-s+1,j+s-1].
 \tag{6}
```
This starts with (5). Each row has a center offset $`\beta`$ as in [the reverse transfer proof, (7)](reverse-end-transfer.md#negative-contacts). We have $`h-1\le\beta\le\ell`$, and the vanishing of $`M`$ in (6) gives
```math
 f(j+v)=0\qquad(\beta-s+1\le v\le\beta+s-1).
 \tag{7}
```
For (3) use $`\beta=\ell`$. For the two-unit reversal use the respective depths $`d,h-1`$. For the several-pair reversal take $`\beta=h`$ in both rows. On the right the two intervals of zeros around offsets $`h-1`$ and $`v\in[h,2h-1]`$ cover the required interval. In particular if $`\beta=h-1`$ then $`\tau_\beta=2`$ and $`w_h=\eta`$.

Write $`\Delta_s F(j)=F(j-s)+F(j+s)-2F(j)`$. With $`b'`$ the board complement of $`a'`$, the exact slope at $`-j`$ is
```math
 \begin{aligned}
 [V_s,b']_{-j}-[a',V_s]_{-j}
 &=2(K*\Delta_s F)(j)-\eta\big(M(j-s)+M(j+s)\big)
 \\ &\quad +\sum_{\mathrm{rows}}\sum_{i=0}^{s-1}c_i
 \big((K*f)(j+i)-(K*f)(j-s+i)\big).
 \end{aligned}
 \tag{8}
```
For verification use [the ordered ordinary identities (7)–(8)](outer-blue-red.md#slopes-and-products). The original slope supplies the identity part of $`K`$. For each $`p\le h`$ subtract both ordered products with $`V_p`$ times $`w_p`$. Their count term adds $`2w_p\Delta_p\Delta_s F`$. As $`c_i=0`$ for $`i\lt h`$, the boundary sum occurs only in the order with the long distance on that end. This adds $`w_p\Delta_p f`$ at its two samples with the indicated signs. Finally the two products with $`T`$ use the inner translates where $`M(j)=0`$, giving the two neighbor sums in (8). All board conditions hold since (6) gives $`j-s-h\ge q`$ and $`j+s+h\le D+1`$.

The count term is nonpositive since $`F(j+v)=m`$ for $`|v|\le h`$. Its equality forces $`R(j)\ge s+h`$ by the samples with $`v=\pm h`$. The subtracted color samples in (8) have favorable sign. For an added sample with $`c_i=1`$ the offsets range from $`\ell-h`$ through $`s+h-1`$, and $`s\ge\ell+1`$. All are covered by (7) except possibly $`s+h-1`$ when $`\beta=h-1`$. This last offset occurs just once in the row, at $`i=s-1`$ with weight $`w_h=\eta`$. It is paid for by $`2\eta f(j+s+h-1)`$ in $`\eta M(j+s)`$. Therefore (8) is bounded above by
```math
 2(K*\Delta_s F)(j)-\eta M(j-s)-\tfrac12\eta M(j+s)\le0.
```
Equality extends both parts of (6). No tie of finite radius can survive indefinitely.

Suppose the last distance needed was $`h+t`$. Append
```math
 \sum_{i=1}^t u^{t+i} V_{h+i}
 \tag{9}
```
for sufficiently small $`u>0`$. All these slopes precede every product of two appended columns. Thus each remaining equality strictly falls and all slack persists. The box holds since no original color was fully removed in (4) and the appended columns point inward. Interpolation between knots controls every real lag.

In the direct case all coefficients are nonnegative. In the span and reversal versions use fixed signed representations of $`T`$. All coefficients $`x_s`$ of the change from $`a`$ remain below $`1/n`$ for small additions. Since $`\sum_s V_s=n(b-a)`$, the ordinary nonnegative coefficients $`1/n-x_s`$ give the exact complement, with the same peak. This finishes the theorem.

### A fixed exchange allowing positive unit slopes

For each original positive interior contact $`i`$, meaning that $`i-1,i,i+1`$ all maximize, suppose for a common $`\theta>1`$ that
```math
 T_{i-1}+\theta T_i+T_{i+1}\lt0,\qquad
 T_i=F(i-1)+F(i+1)-2F(i).
 \tag{10}
```
Here $`T_i`$ denotes the signed change in slope of $`F`$, separate from the transfer vector. These numbers are the internal jump correlations, by [the half-cell identities](half-cell-range.md#two-neighboring-jumps-at-a-real-lag) or by differencing the continued colors. Use [the unit-range construction](unit-cell-range.md#from-the-interior-inequalities-to-an-actual-exchange), which gives weight $`1/(\theta+2)`$ at one and a sufficiently small positive weight at one half. It lowers the nonnegative peak strictly and gives strict slack on the negative side through $`h`$. For magnitudes from one through $`h`$ this also follows from the positive central mass and $`F(j)\lt m`$ there.

Thus when $`D>0`$ and $`C(D)=0`$, ordinary exchanges on the half-cell grid lower the **full** peak without a limit on the negative run lengths. The direct condition survives subdivision. In fact $`C(D)=0`$ forces the cells at left depths $`q,\ldots,q+h`$ blue and at right depths $`h,\ldots,h+q`$ red, by [the extreme-pair argument](outer-blue-red.md#statement). Hence $`C(D+1)=0`$ too, and the new extreme separation after subdivision by $`Q`$ is $`QD+Q-1`$. Previously the unit-range argument alone required a negative width strictly below four times the available range.

## Sharp ranges from changes in the opposite slope

Return to original units. A positive maximizing interval $`I=[l,u]`$ is a maximal component of the real set $`C=m`$ on that side. Allow singletons. Let $`\mathcal B`$ be the knots at which the piecewise linear $`F`$ changes slope. For $`x\in I`$ set
```math
 d(x)=\min(x-l,u-x),\qquad g(x)=\mathop{\mathrm{dist}}(x,\mathcal B),\qquad
 b_j=\max_{I,\ x\in I}\min\big(d(x),g(x)/j\big),\quad j=1,2 .
 \tag{11}
```
Use zero for an empty maximum. For each gap $`[a,b]`$ between successive changes meeting $`I`$, the contribution to $`b_j`$ is
```math
 \min\left(\frac{u-l}2,\frac{u-a}{j+1},\frac{b-l}{j+1},
                  \frac{b-a}{2j}\right).
 \tag{12}
```
Ignore infinite upper bounds. Indeed a candidate value $`y`$ requires $`\max(l+y,a+jy)\le x\le\min(u-y,b-jy)`$.

**Bend condition.** On each nonsingleton $`I`$ require $`T_i\le0`$ for all integer $`i\in I`$. Read left from $`l`$ and right from $`u`$, including the starting knots. Require the first nonzero $`T_i`$ in each search to be negative if one exists. In particular the condition holds if the opposite counts are maximal throughout that interval. It also holds when all its changes of slope are downward and both endpoints have a strict downward change. There is no condition at isolated contacts.

**Sharp short-range theorem.** For every $`0\lt r\le h`$ under the bend condition, the following strict cutoffs hold. First-order descent means a direction with strictly negative derivative at every corresponding maximizing lag. The mixtures for necessity may be finite nonnegative measures of real distances in $`(0,r]`$. Finite sums suffice for all positive conclusions. Let $`W`$ denote the maximum width of a negative maximizing interval, or zero if absent.

| Target | First-order descent | Strict peak decrease |
| --- | --- | --- |
| Nonnegative lags | $`r>b_1`$ | $`r>b_2`$ |
| Full real line | $`r>\max(b_1,W/2)`$ | $`r>\max(b_2,W/4)`$ |

Consequently **$`b_2\lt h`$ suffices for unrestricted ordinary descent** under the end lengths of the reversal version, with no condition on $`W`$. The conclusion also holds under the direct condition. For balanced profile improvement no extra end hypothesis is needed.

### Proof of the cutoffs

For necessity use [the same convolution formulas](opposite-end-exchanges.md#two-convolution-identities). With $`G=C`$ on nonnegative arguments and $`G(-x)=F(x)`$ for $`x>0`$, the overlap on the positive side after a short exchange is
```math
 K*G+(K*K-K)*F .
 \tag{13}
```
Here the weight at zero may even be negative. At a maximizing $`x`$ with $`d(x)\ge r`$ and $`g(x)\ge2r`$, $`G`$ is constant on the first sampling interval and $`F`$ is affine on the second. The peak value cannot change. For the first variation it suffices that $`g(x)\ge r`$, by replacing $`K`$ by $`(1-t)\delta_0+tK`$ and differentiating at zero. These obstructions do not need the bend condition. The negative-side obstructions follow in the same way from $`K*K*F`$ at the midpoint of a longest interval.

For sufficiency choose an even subdivision factor $`Q`$ so large that $`H=\lfloor Qr\rfloor`$ satisfies the required strict bounds in refined units. Scale all coordinates and counts accordingly. Use
```math
 a+\sum_{s=1}^H t^{H+s} V_s,\qquad 0\lt t\ll1.
 \tag{14}
```
For $`H\ge1`$ the slopes precede all products. The coefficients on the positive side, by (13), are $`\Delta_s(G+F)`$ at degree $`H+s`$ and the sum of $`\Delta_p\Delta_s F`$ for ordered pairs at degree $`2H+p+s`$.

At an isolated positive maximum the first slope is strictly negative by the [unit boundary identity](outer-blue-red.md#statement). At a refined contact $`x`$ of a nonsingleton interval, let $`v=\min(d(x),g(x))`$ in refined units. Both functions are affine on the window through $`v`$, with $`G`$ constant. If $`v\lt H`$ the first nonzero slope occurs at $`v+1`$ and is negative. Indeed $`G`$ falls on leaving the interval, and the first changes of $`F`$ visible in either direction bend downwards. The exterior searches in the condition cover a first bend at an endpoint or outside. This proves strict first-order descent when $`H>Qb_1`$.

Otherwise $`v\ge H`$. For finite descent $`H>Qb_2`$ gives $`g(x)\lt2H`$. All products with $`p+s\le g(x)`$ vanish by affinity. At $`p+s=g(x)+1`$ all samples except the two extremes are still on the affine piece. At least one extreme lies strictly below its extension and neither is above. Such a pair exists since $`H\le g(x)\lt2H`$. Every contribution at this degree is strictly negative.

On the negative side an original contact magnitude exceeds $`Qh`$. The two sorts of coefficients are $`2\Delta_s F`$ and $`\Delta_p\Delta_s F`$. The same ordering gives strict decrease when the first exit distance is at most $`H`$ or $`2H`$ respectively. Indeed through the step before that exit all counts are constant. The first sample beyond a run falls, and the other extreme cannot exceed the peak. The width bounds ensure the required exit. The inactive knots retain slack and interpolation proves the real-lag results. All weights in (14) tend to zero, proving the continuation claim by choosing $`b_2\lt r\lt h`$.

The [previous sharp short ranges](opposite-end-exchanges.md#proof-of-the-sharp-range-theorem) assumed that every positive maximizing lag also maximized on reflection for the full-peak assertion. The [reflected strip method](reflected-end-strips.md) used affine extensions on whole runs. Here (11) separates the distances to an exit and to a change of the opposite slope. For instance on `1100011010` the positive interval is $`[1,3]`$, with $`b_1=1`$ and $`b_2=2/3`$.

## Checks and limits

Run `python3 -I -O -B check_short_continuation.py` in this directory. The [checker](check_short_continuation.py) uses integer arithmetic and rational thresholds. Of 4,706 oriented balanced words of lengths four through sixteen, 797 have a positive interval of nonzero width and satisfy the bend condition. On each, direct maximization on twelfths agrees with (12). The meeting points for (11) can be taken on that grid by (12). In 150 cases $`b_2`$ has denominator three, and in 35 it is less than a quarter of the longest positive width.

For the 795 with $`b_2\lt h`$ the checker evaluates the positive peak directly one twelfth above the cutoff. It also checks strict slopes one twelfth above $`b_1`$ on all 747 with $`b_1\lt h`$. The 48 among the 795 that fail the first-order threshold exhibit the distinction between the two tests. On `1100011010` the same construction attains the original peak at range $`2/3`$ and strictly lowers it at $`3/4`$.

Six larger examples have every cell in a maximizing pair. The checker evaluates the initial profile, every slope on still active knots, the final nonnegative weights, balance, the box and the entire peak. The counts of ties below are on the specified refined grids. In (9) use $`u=1/(2^{16}B^2)`$ where $`B`$ is the denominator in (4).

**Eighth cells, with reversal.** Use (14) at $`t=1/16`$ through distance $`h-1`$ in refined units, and $`\eta=1/B`$ with $`B=16^{4h}`$.

* `11010000001100000111101111101010` has 29 negative ties after the short move and 16 after (4). Five more distances suffice. At $`-103`$ the first strict slope is $`-1/B`$ for distance ten. Starting at degree one with distance nine and degree two with distance ten would **increase** this overlap at degree two, with coefficient $`1-1/B`$. Formula (9) prevents this interference.
* `110010100010000011111101110010` has 21 negative ties and then 16. The last needed column is at distance 16 on the refined grid.
* `110000001100001111111101000110` has five consecutive positive maxima and seven consecutive negative ones. The positive cutoffs are $`3/2`$ and $`3/4`$, while $`h=1`$ in original units. No range through one original cell can lower the full peak. The transfer removes all 21 remaining negative ties.

**Half cells, with direct addition.** Here $`\theta=5/4`$ works in (10). Each word has a positive unit slope at an interior positive maximum. Use weight $`4/13`$ at one original cell and $`1/1024`$ at half a cell, with $`1/B`$ at any other short distance and on the transfer, where $`B=13\cdot 2^{20}`$.

* `11001101011110000000101110` has a positive run from five through nine. Its single remaining negative tie falls at the transfer.
* `1100101000000111010001001111011110` has a negative run from $`-10`$ through $`-3`$. Seven refined ties remain after the short move and four after the transfer. All four have strict slope at refined distance three.
* `1000111011011111100000000010110110` has six consecutive maxima on each sign. All three remaining negative ties fall at the transfer.

These are author checks. The bounded comparison for [the campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8091306807) includes the two branch catalogues and reviews, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal problem](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). We found no matching theorem in that comparison. The exact cutoff is restricted to the stated concavity class. A suitable initial mixture and ordinary continuation in general, finite attainment and the exact constant remain open.
