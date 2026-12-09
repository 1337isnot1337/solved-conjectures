# Sharp exchange ranges with complementary reflected ends

Write $`L=2n`$ for the board length in unit cells, $`a_i`$ for the red indicator, $`e=L-1`$ and $`c_\pm(j)=C_a(\pm j)`$ for the signed red-to-blue overlap counts at magnitude $`j`$. Both colors are zero outside the board. Write $`m`$ for the largest count. A maximizing run on one sign is a maximal interval of integer magnitudes $`[l,b]`$ on which its count is $`m`$. Its width is $`b-l`$, and $`W`$ is the largest such width on either sign. An ordinary exchange at distance $`s`$ transfers the difference of the colors across each on-board pair at that distance. We use nonnegative weights, with the resulting profile between zero and one. A strict decrease of the full peak excludes finite attainment by the continuous characterization. [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2)

**Theorem, independent review pending.** Suppose the first $`H`$ cells have the opposite colors to their reflections, so $`a_i+a_{e-i}=1`$ for $`0\le i\lt H`$. The colors can vary within these strips. On each nonsingleton maximizing run assume the count at the other sign is affine. At the two adjacent integer magnitudes just outside the run, assume that the other count is strictly below the extension of that affine function. Each singleton is unrestricted. Then for every $`0\lt r\le H`$ the following two statements hold.

- An ordinary exchange using distances at most $`r`$ lowers the full peak if and only if $`4r>W`$.
- Such a direction has strictly negative first variation at every maximizing shift if and only if $`2r>W`$. For this statement the two outside inequalities may be weak. They hold automatically if the opposite count is constant on the run.

In particular these hypotheses on the counts always hold when each maximizing interval of positive width also maximizes at its reflection. Any additional isolated maxima may occur independently. Thus $`W\lt4H`$ excludes finite attainment in that class, including words with many separated runs. The construction supplies a direction directly from the binary word.

**A second exclusion permits arbitrary end colors.** Suppose every nonsingleton maximizing run $`[l,b]`$ has a color $`z`$ such that $`a_j=a_{e-j}=z`$ for $`l\le j\lt b`$. The color may vary between runs, and no condition is imposed at isolated contacts. Every such word admits ordinary first-order descent. For any $`r>0`$ the sharp first-order condition in this class is $`2r>W`$. There is no restriction on the length of a run or on the reflected colors at the board ends.

## The first distance that reaches outside a run

Work first with integer distances. Set $`P(j)=c_+(j)-c_-(j)`$ and $`u_i=a_i-a_{e-i}`$. Subtracting the two overlaps gives $`P(j)=\sum_{i\lt j}u_i`$ for $`0\le j\le L`$, with the sum over board indices. Let $`H_s z`$ add $`z_j-z_i`$ at position $`i`$ for each neighbor $`j=i\pm s`$ on the board. Thus the direction $`V_s=H_s a`$ preserves mass. Write $`L_s(k)`$ for its first variation of $`C_a(k)`$ and $`\Delta_s h(k)=h(k-s)+h(k+s)-2h(k)`$.

At positive $`k`$ with $`s\le k\le L-s`$, the exact boundary formula is
```math
\begin{aligned}
L_s(k)={}&2\Delta_s c_+(k)
\\ &+\sum_{i=0}^{s-1}\big[
a_i(a_{k-s+i}-a_{k+i})
+(1-a_{e-i})(a_{e-k-i}-a_{e-k+s-i})\big].
\end{aligned}
```
Indeed, the full-line second differences of the two zero-extended colors contribute $`2\Delta_s c_+`$. At the left edge the on-board exchange restores $`a_i`$ and subtracts it at $`i-s`$. At the right edge the same calculation for the blue color uses $`1-a_{e-i}`$. The other two edge terms have no partner at this positive displacement. Interchanging red and blue gives the negative-shift formula. [Boundary formula for a general distance](shift-distribution.md#one-move-lowers-the-mean-on-every-maximizing-plateau)

Fix $`k`$ in a nonsingleton run. Put $`d=\min(k-l+1,b-k+1)`$, its first integer distance to the outside. In particular $`d\le k,L-k`$. Write $`b_\pm`$ for the two affine extensions on the run, one of which equals $`m`$. Define
```math
D_\pm^-=b_\pm(k-d)-c_\pm(k-d),\qquad
D_\pm^+=b_\pm(k+d)-c_\pm(k+d).
```
These quantities vanish on a side still inside. On an exited side the maximizing sign has a positive integer deficit. On $`[l,b)`$ the asymmetry $`u_j`$ is the constant slope $`u_*`$ of $`b_+-b_-`$. Its departures at $`k-d`$ and $`k+d-1`$ are respectively $`D_+^--D_-^-`$ and $`D_-^+-D_+^+`$. In particular, for a constant opposite count the outside deficit on that sign is at least the maximizing deficit minus one, since then $`u_*=0`$ and $`\lvert u_j\rvert\le1`$.

For $`s\le H`$, the sum in the boundary formula becomes $`\sum_{i\lt s}a_i(u_{k-s+i}-u_{k+i})`$. It vanishes for $`s\lt d`$, as does the second difference. For $`s=d\le H`$, substitution gives
```math
L_d(k)=-(2-a_0)D_+^- -a_0D_-^-
        -(2-a_{d-1})D_+^+ -a_{d-1}D_-^+ .
```
The formula for $`L_d(-k)`$ replaces $`a`$ by $`1-a`$ and interchanges the two signs. A positive deficit on the maximizing sign at either end strictly decreases its slope when all the other deficits are nonnegative. For a singleton on either sign the two neighboring counts each lose at least one. The boundary formula at $`s=1`$ then gives $`L_1\le-2`$ for every choice of end colors.

For the second exclusion, the two near-shift strings have the same constant color on $`[l,b)`$. Hence the sum in the general boundary formula again vanishes when $`s\lt d`$. At $`s=d`$, only the very first summand at a left exit and the very last at a right exit can contribute. A coefficient pair $`(a_i,1-a_{e-i})`$ with at most one nonzero entry can cost at most one per exit. A pair $`(1,1)`$ sees the change in $`u`$, also at most one because $`u_*=0`$. Each exit costs the second-difference term at least two. Thus the maximizing slope is strictly negative at its first exit distance for either sign.

On a grid with integer cap $`R`$, take $`v=\sum_{s=1}^R t^s V_s`$. At each contact with $`d\le R`$ the first nonzero slope coefficient is negative. One sufficiently small $`t>0`$ works at all such knots. With $`d>R`$ its slope is zero.

## The first nonzero quadratic coefficient

Return to complementary end strips and $`R\le H`$. Define the even spin $`z_i=a_i+a_{e-i}-1`$ on the board and the odd spin $`u_i=a_i-a_{e-i}`$. Extend both by zero. With $`A_{h,g}(k)=\sum_i h_i g_{i+k}`$ and $`A_h=A_{h,h}`$, reflection cancels the mixed terms in the autocorrelation of an even and an odd vector added together. Therefore
```math
T(j)=A_z(j)+A_u(j)=L-j-2(c_+(j)+c_-(j)),\qquad 0\le j\le L .
```
Indeed $`z+u=2a-1`$ and each unlike pair subtracts two from the spin correlation. The function $`T`$ is affine on the run.

At a knot with $`d>R`$ examine, for $`1\le p,q\le R`$,
```math
B_{p,q}(k)=A_{H_pz,H_qz}(k)+A_{H_pu,H_qu}(k).
```
Here $`\Delta_p`$ applied to a sequence acts on its full zero extension. The even spin vanishes on the two end strips, hence $`H_p z=\Delta_p z`$ on the whole line. For the odd spin the difference $`E_p=H_pu-\Delta_pu`$ has left part $`\sum_{i=0}^{p-1}u_i(\delta_i-\delta_{i-p})`$ and right part its negative reflection. These identities include the values just outside the board.

If $`p+q\lt d`$, then $`B_{p,q}(k)=0`$. If $`p+q=d`$, the exact coefficient is
```math
\begin{aligned}
B_{p,q}(k)={}&2(1-u_0)D_+^-+2(1+u_0)D_-^-
 \\ &+(2-u_{p-1}-u_{q-1})D_+^+
   +(2+u_{p-1}+u_{q-1})D_-^+ .
\end{aligned}
```
To verify this, the two full-line products sum to $`\Delta_p\Delta_q T(k)`$. This annihilates the affine extension and sees only the two extreme deficits at $`p+q=d`$, with total $`2(D_+^-+D_-^-+D_+^++D_-^+)`$. The two boundary errors have no mutual product since $`p+q\le k,L-k`$. In $`A_{E_p,\Delta_q u}(k)`$ only the left end error can meet the translated full-line difference. All its sampled values of $`u`$ equal $`u_*`$ except possibly $`u_{k-d}`$ and $`u_{k+d-1}`$. Their departures have coefficients $`-u_0`$ and $`u_{p-1}`$ respectively. Reflection gives the same expression with $`p,q`$ interchanged for $`A_{\Delta_p u,E_q}(k)`$. Adding the contributions proves both identities, including the zero coefficient before either edge is reached.

Every displayed deficit coefficient is nonnegative. The pair of coefficients at each exit sums to four. If both deficits at each exit are positive, then $`B_{p,q}(k)>0`$ whenever $`p+q=d`$. For the direction $`v`$ above,
```math
4 A_v(k)=\sum_{p,q=1}^R t^{p+q}B_{p,q}(k).
```
This follows by applying the even and odd decomposition to the entire direction. If $`R\lt d\le2R`$, the first nonzero coefficient on the right is strictly positive. Choose $`t>0`$ small enough for all these inequalities as well as the strict linear slopes. The exact overlap change under $`\epsilon v`$ is $`\epsilon L_v(k)-\epsilon^2 A_v(k)`$. A common small positive $`\epsilon`$ lowers every maximizing knot if $`2R\ge\max d`$. All other knots have slack and the overlap interpolates affinely between grid knots because the profile is constant on each grid cell. The weights are positive, and a sufficiently small amplitude gives the box constraints.

## Real distances and the sharp thresholds

Refine the cells by a factor $`Q`$. Counts scale by $`Q`$ at old magnitudes and interpolate at the intervening knots. Runs have width $`QW`$ at most, their affine extensions retain the stated inequalities at the first outside knot, and the largest exit distance is $`\lfloor QW/2\rfloor+1`$. The same-color hypothesis in the second exclusion also persists. For $`4r>W`$, choose $`Q`$ large enough that $`2\lfloor Qr\rfloor`$ reaches this exit distance. The preceding quadratic argument gives ordinary exchanges of distances at most $`r`$ in original units. For $`2r>W`$ the cap $`\lfloor Qr\rfloor`$ itself reaches every exit distance and the linear argument suffices. The second exclusion may cap the allowed distances at the board length.

For necessity, take the midpoint of a longest run. Any finite set of rational distances at most $`W/2`$ becomes integral on a common refinement that also makes the midpoint integral. All linear coefficients there vanish because no distance reaches outside the run. Under the complementary-end hypothesis the same argument at distances at most $`W/4`$ makes every quadratic coefficient zero, even at finite amplitude. In both cases one also restricts to the allowed strip depth when that hypothesis is used. The value at the midpoint is therefore protected at equality. For any finite distance measure, approximate its weights by finite sums at rational distances within the cap. The map $`s\mapsto V_s`$ is continuous in $`L^1`$ by translation continuity and the moving on-board cutoffs. The approximants have uniformly bounded profiles for fixed total weight, so the first variations and overlaps converge uniformly. The midpoint identities pass to the limit. For $`W=0`$ the necessity statements concern only the null distance.

## The four correlations that govern a general distance mixture

There is a sufficient curvature test for **arbitrary end colors** and for opposite-sign counts that bend inside a maximizing run. For each $`0\le i\lt\lceil r\rceil`$ choose a function $`F_i(j)`$ from the table, using only distances within the length of the board. Write $`A_{\rm red}(j)=\sum_x a_x a_{x+j}`$ and define $`A_{\rm blue}`$ using the blue indicator. The same selected functions work for both signed shifts.

| Left and reflected colors at depth $`i`$ | Function $`F_i`$ |
|---|---|
| Blue, red | $`c_+`$ |
| Red, blue | $`c_-`$ |
| Blue, blue | $`-A_{\rm red}`$ |
| Red, red | $`-A_{\rm blue}`$ |

On every nonsingleton maximizing run $`[l,b]`$, assume that each selected function is concave on the integer interval $`[l-1,b+1]`$, meaning its adjacent slopes are nonincreasing. If $`2r>W`$, an ordinary direction through distance $`r`$ has strictly negative first variation at every contact. If all these functions also have a strict decrease of slope at $`l`$ and at $`b`$, then $`4r>W`$ suffices for strict descent at finite amplitude. These are sufficient conditions. With complementary reflected ends, only signed overlap counts appear in the table. In that case concavity of the opposite count suffices for the first conclusion, and strict bends in that count at both ends suffice for the second.

To prove this, use integer distances with cap $`R`$, let $`\alpha_s\ge0`$, and write $`g=a+\sum_{s=1}^R\alpha_s V_s`$. Let $`K`$ be convolution by the symmetric kernel with mass $`\alpha_s`$ at each of $`\pm s`$ and remaining mass $`1-2\sum\alpha_s`$ at zero. For a sequence $`f`$ define $`\nabla f(j)=f(j+1)-f(j)`$ and
```math
J_{s,i} f(j)=\nabla f(j+i)-\nabla f(j+i-s).
```
The exact signed values for $`2R\le k\le L-2R`$ are
```math
C_g(\pm k)=
K\left[c_\pm+\sum_{s=1}^R\alpha_s\sum_{i=0}^{s-1} J_{s,i}F_i\right](k).
\tag{1}
```
In particular, a concave function has $`J_{s,i}f\le0`$.

For the derivation put $`Z(j)=\sum_{i\lt j}z_i`$, so $`\nabla Z=z`$ and $`\nabla P=u`$. Moving the odd spin across the cut at $`k`$ gives the signed prefix difference of $`g`$ as $`KP(k)`$ for $`R\le k\le L-R`$. For each spin $`v=z,u`$, its new value equals $`Kv`$ plus end errors with left part $`\sum_s\alpha_s\sum_{i\lt s} v_i(\delta_i-\delta_{i-s})`$ and right part its reflected copy with the parity sign of $`v`$. At the specified $`k`$, the two error factors have zero correlation with each other. Correlating one error factor with $`Kv`$ and reflecting for the other gives twice
```math
K\sum_s\alpha_s\sum_{i\lt s} v_i J_{s,i}S_v(k),\qquad S_z=Z,\quad S_u=P ,
```
where $`K`$ acts on the sequence in $`k`$. This uses the zero-extended spins. In the correlation of the two full-line terms $`K^2`$ fixes the affine portion $`L-k`$ of the spin formula. Substituting both correlations and the signed prefix difference into $`4C_g(\pm k)`$, and using $`\sum_{i\lt s}J_{s,i}=\Delta_s`$, gives (1) with
```math
F_i=(c_++c_- -u_i P-z_i Z)/2 .
```
For opposite colors this is the corresponding signed count in the table. For two blue cells it is $`n-j/2-A_{\rm red}(j)`$, and for two red cells it is $`n-j/2-A_{\rm blue}(j)`$. Adding an affine function has no effect on $`J_{s,i}`$, proving the table. The derivation works coefficient by coefficient. The linear coefficient of $`\alpha_s`$ only requires $`s\le k,L-k`$, and the coefficient of $`\alpha_p\alpha_q`$ only requires $`p+q\le k,L-k`$. These are exactly the bounds used to separate the two end errors and retain affine $`L-k`$ in the respective terms.

Choose $`\alpha_s=t^s`$ for sufficiently small $`t>0`$, so $`K`$ is a positive probability kernel. At a nonsingleton contact $`k`$, keep $`c_\pm`$ for the maximizing sign and the selected $`F_i`$ on $`[k-d,k+d]`$, and continue each of these sequences affinely to either side using its outermost segment. Each continuation is globally concave, and the maximizing sequence stays at most $`m`$. The coefficients through degree $`d`$ in the right side of (1) use only the retained values. They agree with the actual overlap even when $`2R>k`$ or $`2R>L-k`$ by the coefficientwise statement. The difference from this continued expression is $`O(t^{d+1})`$.

When $`d\le R`$, averaging the maximizing sequence with $`K`$ loses at least $`t^d`$ because one of the two samples at distance $`d`$ leaves its run. Every $`J`$ term of the continued expression is nonpositive. For the first variation, linearize (1) in a common amplitude multiplying all the $`\alpha_s`$. The outer kernel on the $`J`$ terms then becomes the identity, and the same loss applies to that linearization. When $`R\lt d\le2R`$, take $`p+q=d`$ with $`1\le p,q\le R`$. On a left exit use the outer kernel sample $`k-q`$ and the inner term $`J_{p,0}F_0`$. Its slope difference crosses the strict bend at $`l=k-d+1`$. On a right exit use $`k+q`$ and $`J_{p,p-1}F_{p-1}`$ at the bend $`b=k+d-1`$. Either contributes at most $`-\gamma t^d`$ for a positive slope change magnitude $`\gamma`$. The other terms are nonpositive. At a singleton the negative linear term in $`t`$ suffices. Thus one small $`t`$ handles all the original maximizing knots. Refinement as above gives the assertion for real $`r`$, since each count and each same-color autocorrelation also interpolates linearly between native knots.

The finite-amplitude test only needs a strict bend for one available exit and one such decomposition at contacts with $`d>R`$ on the chosen grid. This can be checked separately at each knot. In particular, if an exchange obstruction survives all radii, some maximizing run must violate the concavity test for a function selected by an end pair through distance just above $`W/2`$.

## Exact checks and scope

The word `10010000111111101100000110` has $`n=13`$, peak six, and maximizing magnitudes $`2,4,5,6,7,8,9`$ on both signs. Every cell participates in a maximizing pair. Its solid ends last only one cell, but the complementary reflected strips last four. The longest run has width five. The exact range thresholds are $`5/4`$ at finite amplitude and $`5/2`$ at first order. The single move $`a+2V_{3/2}/5`$ lowers the normalized peak from $`6/13`$ to $`146/325`$. Replacing every cell by $`d`$ copies preserves the ratio and gives $`5d+1`$ consecutive maximizing shifts on each sign.

The word `10000011111101100111000010` has peak six at $`\pm2,\ldots,\pm6`$ and at the extra shift $`+12`$. The two thresholds are one and two within the complementary strips of depth two. The move $`a+V_{3/2}/2`$ has normalized peak $`23/52`$ below $`6/13`$. For the equal-ended word `00100011111100111110000100` the first two and last two cells are blue. The selected function is the negative red autocorrelation. It is concave on all three nonsingleton maximizing runs with strict bends at their endpoints, in the sense of the curvature test. The move $`a+V_{3/2}/3`$ lowers $`6/13`$ to $`17/39`$.

The 18-cell word `101110000010011110` has a positive maximizing run from one through five. The counts on its reflected magnitudes are $`3,4,4,4,4`$. At the nominal threshold $`W/4=1`$, the single move $`a+V_1/3`$ lowers $`4/9`$ to $`35/81`$. This shows why the midpoint protection uses information about the opposite curve. All four examples pass the endpoint test at every cell. Their starting ratios already exceed Haugland's upper bound. Their role is to distinguish the exchange conditions. [Haugland's construction](https://arxiv.org/abs/1609.08000)

Run the exact check from this directory.

```sh
python3 -I -O -B check_reflected_ends.py
```

The [exact verifier](check_reflected_ends.py) checks the first-exit formula, the ordered quadratic coefficients, and direct signed overlaps. The continuous formulation is due to Swinnerton-Dyer and Haugland. The earlier short-range result uses two solid end runs. Fang studies refinements that preserve the means of parent cells. The complementary-strip threshold here uses cancellation of the even spin at both ends and of differences of the odd spin on each run. General finite nonattainment, strict ordinary exchange descent for arbitrary partitions, and the value of the Erdős constant remain open. [Earlier solid-end theorem](opposite-end-exchanges.md) · [Fang](https://hexagonmath.org/pdf/2612.00872v1) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
