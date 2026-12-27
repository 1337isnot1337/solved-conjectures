# Continuing distance exchanges with corrections deeper than the smoothing range

**Partial theorem for Erdős #36. Independent mathematical review pending.** Suppose one has a sufficiently small short-distance improvement of the positive peak of a word with opposite ends. We give a continuation through arbitrarily many negative ties for the end patterns below. All distances act on the original word.

The [previous block criterion](intermediate-distances.md#a-criterion-using-sums-on-blocks) kept both end corrections within one native cell of the largest smoothing distance. Here one correction reaches almost twice that far. At such depths the two corrections can interact. We first remove the shifts where this matters, then use a bound on the **sum** of their depths. A triangular system supplies the small extra transfer needed to continue in the other row.

## The family and the starting hypothesis

Measure depth from either end starting at zero. Use integers
```math
 1\le r\le h,\qquad b\ge2h+2r,\qquad h+r\lt k\lt b-r ,
 \qquad q=b+k,\quad H=b+h,\quad p=q+H,\quad D=H+r-1 .
 \tag{1}
```
On a balanced word of length at least $`2p`$ specify the following first $`p`$ entries in each row, read inwards.
```math
 \begin{array}{c|c}
 A\text{ (red from the left)} & 1^q0^H
 \\ B\text{ (blue from the right)} & 1^h0^r1^b0^{q-r}
 \end{array}
 \tag{2}
```
The middle can be arbitrary subject to balance. In particular the ratio $`q/h`$ is unbounded. The case $`h=r=1`$ includes every $`b\ge5`$ with $`3\le k\le b-2`$. The previous family with $`h=r=1`$ had $`q=b+1`$.

Positive shifts count red followed by blue. Let $`C`$ be the signed overlap, $`m=\max C`$, $`F(j)=C(-j)`$ for $`j\ge0`$. Call a shift attaining $`m`$ a contact. An ordinary distance column $`V_s`$ adds to the red height at each cell the sum of the differences of its neighbors' red indicators from its own at distance $`s`$, using only on-board neighbors. Each column preserves mass.

**Theorem.** On some fixed subdivision into $`Q`$ equal parts per original cell, suppose there are arbitrarily small nonnegative combinations through distance $`h`$ in original units that lower the peak over nonnegative shifts below $`m`$. Then a nonnegative combination of ordinary columns on that grid lowers the full real peak.

In particular quarter cells suffice if
```math
 F(i-1)+F(i+1)-2F(i)\lt0
 \quad\text{whenever }i-1,i,i+1\text{ are positive integer contacts}.
 \tag{3}
```
This includes the case without a positive triple. The [two short exchanges (16)](reverse-end-transfer.md#the-two-early-exchanges) give the hypothesis under (3). No condition is imposed on the negative runs. An improving balanced profile in the unit box excludes finite attainment by this word via the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

## A continuation criterion with unequal supports

In this section use **fine units**, scaling lengths and counts by $`Q`$. Let $`L=2n`$ be the fine length, $`e=L-1`$. Write $`P,R`$ for a lower contact bound and a kernel radius, both positive multiples of $`Q`$ with $`P>R`$. Assume all negative contact magnitudes lie in $`[P,L-P]`$. In the application $`P=pQ`$ and $`R=HQ`$.

Use the [two row conventions](intermediate-distances.md#a-criterion-using-sums-on-blocks). In each row $`f`$ is the original indicator of its end color, $`c=1-f`$ on the board. Extend $`c`$ by zero at negative depths and one beyond the board, with $`f=1-c`$ everywhere. Thus $`c_l(i)=f_r(e-i)`$ and conversely. Let $`\ell`$ be the length of the solid end in that row. Then $`F(j)=(c_l*c_r)(e-j)`$ for $`j\ge0`$.

Suppose a candidate balanced profile in the box retains positive amounts of the original colors. Suppose it is obtained by adding signed distance columns with each coefficient below $`1/n`$. Let $`K`$ be a symmetric probability kernel on $`[-R,R]`$, positive at every multiple of $`Q`$ there. Require
```math
 c'_l(i)=(K*c_l)(i)-E_l(i)+E_r(e-i)
 \tag{4}
```
and the corresponding formula in the other row. In each row let $`[a,d]`$ be the smallest integer interval supporting $`E`$. Assume
```math
 \begin{aligned}
 -R\le a\le\ell,\qquad R\le d\lt P,\qquad
 d_l+d_r\le P+R-2,
 \\ E(a),E(d)>0,\qquad (K*E)(v)>0\quad (a-R\le v\le d+R).
 \end{aligned}
 \tag{5}
```
Finally assume strict slack below $`m`$ except possibly at knots $`-j`$ with $`P+R\le j\le L-P-R`$. Then the full real peak can be lowered by ordinary columns.

**Proof.** For the indicated knots the reflected terms in (4) drop out in the convolution at $`e-j`$, since a partner would have depth at most $`d-j\lt-R`$. Also $`e-j\ge P+R-1>d_l+d_r`$. Thus the two errors cannot interact, and the overlap equals
```math
 (K*K*F)(j)-\sum_{\text{rows}}\sum_v (K*E)(v) f(j+v).
 \tag{6}
```
All count samples are at nonnegative arguments. This is at most $`m`$. Equality requires $`F=m`$ from $`j-2R`$ through $`j+2R`$ and $`f(j+v)=0`$ for $`a-R\le v\le d+R`$ in each row. Indeed offsets divisible by $`Q`$ all have positive count weights. Between consecutive such samples the original overlap is affine if the samples are native knots. Otherwise each is interior to a native segment and forces that segment to be maximal.

Test the slopes at the candidate along the original columns $`V_s`$ starting at $`s=R+1`$. At each test keep only ties with all previous slopes zero. Inductively before testing $`s`$,
```math
 \begin{aligned}
 F&=m\quad\text{on }[j-s-R+1,j+s+R-1],
 \\ f(j+v)&=0\quad (a-s+1\le v\le d+s-1).
 \end{aligned}
 \tag{7}
```
In particular $`j-s,L-j-s\ge P+R-1`$. With $`\Delta_s`$ the centered second difference at step $`s`$, define
```math
 U_s(i)=
 \begin{cases}
 -c(i+s)&-s\le i\lt0,
 \\ c(i)&0\le i\lt s,
 \\ 0&\text{otherwise}.
 \end{cases}
```
The slope is
```math
 2(K*\Delta_s F)(j)
 -\sum_{\text{rows}}\sum_i E(i)\Delta_s f(j+i)
 +\sum_{\text{rows}}\sum_i U_s(i)c'_{\text{other}}(e-j-i).
 \tag{8}
```
Indeed the row change is $`\Delta_s c(i)+U_s(i)-U_s^{\text{other}}(e-i)`$ by deleting exterior copies and missing neighbors. The reflected term cannot meet a partner since $`j>s`$. On the remaining support $`i\ge-s`$ the partner has no reflected error since $`j+i\ge P+R-1>d`$. Pairing the second differences with (4) gives the first two terms exactly as in [the earlier slope identity (9)](intermediate-distances.md#continuing-through-the-remaining-ties).

The first term is nonpositive, with equality extending the count interval by one at both ends. In the second term only the two extremes $`-E(a)f(j+a-s)`$ and $`-E(d)f(j+d+s)`$ can survive per row, extending the zero intervals at equality. In the last term negative depths are harmless by feasibility. A positive multiplier requires $`\ell\le i\le s-1`$. Both $`j+i`$ and $`e-j-i`$ then exceed the two upper support limits, so the partner equals $`(K*f)(j+i)`$. Its samples lie within (7) since
```math
 a-s+1\le\ell-R,\qquad s-1+R\le d+s-1 .
```
Thus (7) propagates. No tie can persist indefinitely by the finite contact bound. If there are $`t`$ tests, append weights $`u^{t+i}`$ at $`R+i`$, $`1\le i\le t`$, with $`u>0`$ sufficiently small. The first strict slope acts before any quadratic product. The new columns point inward at the original colors, which the candidate retains. All other slack persists. Subtract the resulting signed coefficients from $`1/n`$ at every positive grid distance below $`L`$. The sum of all columns is $`n`$ times the change to the complementary word. These nonnegative weights therefore produce the complement, reversing the lags. Interpolation treats every real shift.

## Constructing the two corrections

Return to the parameters (1) in **native** units. A block at depth $`i`$ means $`iQ,\ldots,(i+1)Q-1`$ in fine units. All kernel distances and shift arguments in (4)–(8) remain fine indices.

By cancellation of red autocorrelations the native difference $`C(j)-C(-j)`$ is the sum of $`A_i+B_i-1`$ over $`0\le i\lt j`$, with the rows continued through the board. It is invariant under replacing $`j`$ by the board length minus $`j`$. Before $`q`$ the summands are $`B_i`$ and total $`H`$, since $`D\lt q`$. From $`q`$ to $`p-1`$ they equal minus one. Thus the first return to zero is at $`p`$. This proves the negative contact bounds in the criterion, also between native knots by interpolation.

Take the short move in the hypothesis small enough to have every coefficient below $`1/n`$ and twice their sum below one. Fill every missing distance through $`hQ`$ with a sufficiently small positive weight, preserving strict slack at nonnegative shifts and negative magnitudes through $`hQ`$. Let $`K_0`$ assign these weights at both signs with the remaining probability at zero. Both solid ends have length at least $`hQ`$, so (4) holds with zero errors. By the [short convolution argument](short-continuation.md#proof), every remaining equality is at $`-j`$ with $`F=m`$ on $`[j-2hQ,j+2hQ]`$. For clarity, the convolution at a magnitude between $`hQ`$ and $`2hQ`$ can sample the full-line count at a negative argument $`-v`$ with $`v\le hQ`$. This equals $`C(v)`$ by the solid ends, and the zero lag gives strict loss. In particular on the remaining ties
```math
 j,L-j\ge P+2hQ .
 \tag{9}
```
Hold the initial move fixed.

### Intermediate and long columns

For a sufficiently small parameter $`t>0`$ put
```math
 \epsilon=t^2,\qquad x=t^6,\qquad y=t^7 .
```
Add weight $`\epsilon`$ at distance $`HQ`$ and weight $`x`$ at every $`sQ`$ with $`h\lt s\lt H`$. Write $`w_s`$ for these new native weights. Add them at both signs to $`K_0`$ and deduct twice their sum at zero to form $`K`$.

Write $`\delta_i`$ for a unit vector of coefficients. Set $`z_D=1`$, set the other entries above $`k-h`$ to zero, and solve downwards for $`i=k-h,\ldots,0`$ by
```math
 z_i=-\sum_{v=i+1}^{D}z_v B_{v-i}.
 \tag{10}
```
Use the simultaneous long change
```math
 \begin{aligned}
 T&=-\sum_{v=0}^{p-1}\lambda_v V_{L-(v+1)Q},
 \\ \lambda&=\epsilon(\delta_{k-1}-\delta_{k+h+r-1}+\delta_{q-1}-\delta_{p-1})+y z .
 \end{aligned}
 \tag{11}
```
Terms at coincident distances are added. At depths $`i,j`$ with $`i+j=v`$ this contributes $`\lambda_v(A_i+B_j-1)`$ equally to the left increase and right decrease in red. The strips are disjoint. Denote the two total amounts by $`T_l(i),T_r(j)`$.

### Amounts and room in the box

The coefficient of $`\epsilon`$ on the left, for $`0\le i\lt q`$, is one precisely when
```math
 i\ge k-h,\qquad B_{q-1-i}=1,\qquad q-1-i\ge r,\qquad
 i\notin[k+r,k+h+r-1].
 \tag{12}
```
It is zero otherwise. At depths $`i\ge q`$ it is one on $`[p-h-r,p-h-1]`$ and zero elsewhere. On the right it is one on
```math
 [0,H-1]\setminus[k,k+h+r-1]
 \tag{13}
```
and zero elsewhere.

To verify (12), extend $`B`$ by zero at negative indices. For $`i\lt q`$ the coefficient is
```math
 B_{q-1-i}-B_{p-1-i}+B_{k-1-i}-B_{k+h+r-1-i}.
```
The second term removes exactly $`q-1-i\lt r`$, where the first term is one. For $`i\lt k`$ the last two terms subtract one exactly on $`[k-h-r,k-h-1]`$, canceling all remaining ones below $`k-h`$. For $`i\ge k`$ they subtract one on the excluded interval of (12). There $`q-1-i`$ lies in $`[b-h-r,b-r-1]`$, a subset of the second run of ones by (1). For $`i\ge q`$ only the last long depth $`p-1`$ contributes, when $`B_{p-1-i}=0`$. On the right the first three columns of (11) contribute $`B_j`$ except for the gap in (13), which lies within the second run of ones. The last column contributes $`1-B_j`$ below $`H`$ and $`-B_j`$ thereafter. This proves (13).

The coefficient of $`y`$ on the left is zero through $`k-h`$ by (10) and $`B_0=1`$. It is $`B_{D-i}`$ from $`k-h+1`$ through $`D`$ and zero later. On the right it is $`B_j\sum_{v\ge j}z_v`$, since $`D\lt q`$. In particular it equals $`B_j`$ on $`k-h\lt j\le D`$, including the whole gap in (13) and $`[H,D]`$.

For the left red cells moved outwards by (12), distance $`HQ`$ supplies $`\epsilon`$ of room since $`q\le i+H\lt p`$. The $`y`$ term starts one depth later, so distance $`(H-1)Q`$ supplies room for it. Left blue cells move inwards. On the right only blue cells need room. The first $`h`$ have it from the fixed short weights. For $`h+r\le j\le H-1`$ both $`j+H`$ and $`j+H-1`$ are in the final zero run of $`B`$. Thus $`\epsilon+x`$ suffices even at entries where (10) gives a large fixed coefficient, since $`y=o(x)`$. For $`H\le j\le D`$ the first zero at $`D+1`$ is within $`r\le h`$, giving fixed room. This proves feasibility. For sufficiently small $`t`$ the original colors retain positive mass and the signed coefficients are below $`1/n`$.

### Signs after convolution

The left error of (4) equals $`T_l`$, since $`q>H`$. On the right the only zeros of $`B`$ before $`H`$ are $`h,\ldots,h+r-1`$. Deleting exterior copies and absent neighbors gives the native block amounts
```math
 E_r=T_r+\sum_{s=h+1}^H w_s
 \sum_{i=h}^{\min(s,h+r)-1}(\delta_{i-s}-\delta_i).
 \tag{14}
```
Here a unit vector means one on its entire block.

The two support intervals in native blocks are
```math
 [k-h,p-h-1],\qquad [h-H,D].
```
All extreme values are positive. In fine units the upper depths sum to $`(p+H+r-h)Q-2\le P+R-2`$. Each is below $`P`$ and at least $`R`$. The lower depths satisfy (5). The left error is nonnegative, and the two extreme blocks alone give strict positivity of $`K*E_l`$ throughout the required interval. They are separated by $`p-1-k=2b+h-1\le2H`$ blocks. Every shift by a whole number of blocks through $`H`$ has positive kernel weight.

On the right only blocks $`h,\ldots,h+r-1`$ can be negative. There the $`\epsilon`$ terms cancel and the loss is $`O(x)`$ with fixed parameters. We check each fine site of the convolution.

* Below block $`h-H`$ no negative contribution is possible. Block $`h-H`$ reaches the lower extreme after convolution. In every block from $`h-H`$ through $`-1`$, (14) contributes at least $`x`$ via $`i=h`$ before convolution. The central weight stays bounded below. The loss is at most $`O(\epsilon x)`$ since the short kernel cannot carry a negative block this far.
* Every block from zero through $`H+h-1`$ is within $`h`$ of a positive block of size at least $`\epsilon/2`$. Indeed take (13) with the $`r`$ possibly negative blocks deleted. Both ends zero and $`H-1`$ remain, the two gaps are separated and each has length at most $`2h`$. Fixed positive short weights, including the central weight, dominate the $`O(x)`$ loss.
* In blocks $`H+h`$ through $`D+h`$ the weight at $`hQ`$ carries the amount $`y`$ from $`H`$ through $`D`$. Any loss costs at most $`O(\epsilon x)=o(y)`$.
* Beyond block $`D+h`$ the negative blocks cannot reach. The positive block $`D`$ reaches through the last required block $`D+H`$.

This proves all signs in (5).

### Where the corrections could meet

The last hypothesis of the criterion needs a separate argument. At ties in (9) the two errors could both occur in one product. Their interaction has order $`O(\epsilon^2)`$. Write $`E^{(1)}`$ for the coefficient of $`\epsilon`$ in either error. It is everywhere nonnegative by (12)–(14). The overlap at $`-j`$ equals
```math
 m+\epsilon\left(
 2(K_0*\Delta_R F)(j)
 -\sum_{\text{rows}}\sum_i(K_0*E^{(1)})(i)f(j+i)
 \right)+O(\epsilon^2).
 \tag{15}
```
Indeed at first order only one row is changed from the short profile. For the whole-line kernel term we have $`j-R-hQ>0`$ by (9) and $`P>R`$. A reflected correction has depth at least $`e-(P-1)`$ and cannot meet the unchanged partner supported at depths at least $`-hQ`$. Expanding (4) now gives (15) without a restriction on the product of two errors.

All central samples of $`K_0*F`$ at $`j`$ are maximal. If $`j\lt P+R`$ or $`L-j\lt P+R`$, at least one of $`j-R,j+R`$ is outside the contact bounds. Thus the count term in (15) is strictly negative by the positive central weight. The other term is nonpositive. A sufficiently small common $`t`$ handles these finitely many ties and keeps all earlier slack. At the deeper shifts (6) applies exactly. This proves the last hypothesis and the theorem.

## Checks and scope

Run `python3 -I -O -B check_deep_strips.py` in this directory. The [checker](check_deep_strips.py) tests the signed column formulas, box, full-line rows and every fine convolution entry on 537 parameter and grid choices, with $`h`$ through six and subdivisions one, two and five. It checks (6) independently against the exact overlaps on the four examples below, then checks every ordinary coefficient, the heights, mass and all overlap knots.

For the first three examples every cell occurs in a maximizing pair. Take quarter cells with initial weights $`(\tau^5,\tau,\tau^3,\tau^5)`$ where $`\tau=2^{-12}`$. For all four use $`t=2^{-120}`$ in (11). The first three have $`h=r=1`$ and the combined move removes every tie left by the short exchange.

| Word | $`(b,k)`$ | Remaining quarter-grid ties after the short move |
| --- | --- | --- |
| `1111111100000000000000010010101111111011111110000010` | (5,3) | 9 |
| `1111111110000000000000000000101011111110111111111100000010` | (6,3) | 9 |
| `11111111110000000000010000000000001011111111111111111100000010` | (6,4) | 5 |

The first has a positive triple at 13 through 15 and seven consecutive negative maxima at magnitudes 17 through 23. For a test of the continuation itself repeat every bit of `110000011000111110` twelve times and replace the two end strips of length 14 according to (2) with $`(h,r,b,k)=(1,1,5,3)`$. Use the native grid and initial weight $`2^{-12}`$ at one. There are 28 ties after this move, then six at magnitudes 48 through 53 on the negative side after (11) with the intermediate weights. The checker appends $`u^4,u^5,u^6`$ at distances seven through nine before complementation, with $`u=2^{-856}`$.

These are author checks. The [earlier comparison](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8092277258) and its source trail cover both permanent branches, the primary formulations above, [Ercan's variations](https://hexagonmath.org/pdf/2612.07534v1#page=11), [Fang's subdivisions](https://hexagonmath.org/pdf/2612.00872v1) and the [formal problem](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/). The unequal support criterion and (10)–(15) extend the [intermediate-distance construction](intermediate-distances.md) in the same campaign. We found no matching theorem in this bounded comparison. The starting move and feasibility of the continuation for arbitrary ends remain open. This does not resolve finite attainment or give the exact minimum-overlap constant.
