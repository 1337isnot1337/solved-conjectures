# Lowering three arbitrary signed overlaps at once

**Research candidate, December 23 UTC.** On a board of length $`L=2n`$, let $`a`$ indicate red, $`b=1-a`$ indicate blue and give each color mass $`n`$. Extend each by zero. Write
```math
C(k)=\int a(x)b(x+k)\,dx,\qquad m=\max_k C(k),\qquad
g_k(x)=b(x+k)-a(x-k).
```
For a balanced change $`v`$ of red height on the board, the first variation at $`k`$ is $`L_v(k)=\int v g_k`$. Call $`v`$ inward if $`-1\le v\le0`$ on red and $`0\le v\le1`$ on blue. Then $`a+\epsilon v`$ is feasible for $`0\le\epsilon\le1`$. The target in [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) is the exact limiting minimum of the normalized peak. A strictly better fractional competitor excludes attainment by the given partition, by the continuous characterization in [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704). We use $`n/m\le66/25`$ from White's Theorem 1.

**Three-shift theorem.** For any three signed shifts $`k_i`$ with
```math
C(k_i)\ge (1-1/1024)m,
```
there is one balanced inward $`v`$ with $`L_v(k_i)\lt-m/200`$ for all three. The red set can be any measurable set. No relation among the magnitudes is required. The direction is a transfer of color and may use every cell. For a binary word and integer shifts, it can be taken constant on each cell.

The [earlier three-distance theorem](three-related-distances.md) for magnitudes $`p,q,p+q`$ supplies nonnegative weights on just those distances. Here we allow arbitrary triples. The next criterion states when this proof supplies ordinary distance exchanges.

## Application to the full peak

For a word on unit cells let $`K`$ be the set of signed integer maxima. Choose three integer representatives as in the theorem, allowing repetitions. Define
```math
R=\max_{k\in K}\min_i\sum_{j=0}^{L-1}|g_k(j)-g_{k_i}(j)|.
```
If $`R\le m/200`$, the full peak can be decreased. For example, if every maximizing integer shift is within $`r`$ of one of the three representatives and the word has $`J`$ interior color changes, it suffices that $`400(J+1)r\le m`$. The total variations of the two zero-extended colors sum to $`2J+2`$. Each translated difference costs at most the variation times the translation distance in the integral of its absolute value.

Here is a version allowing ordinary exchanges and a limited number of exceptional cells. Let $`S`$ be the real span of the native distance columns
```math
V_s(j)=\sum_{\ell=j\pm s,\,0\le\ell\lt L}(a_\ell-a_j),\qquad 1\le s\lt L.
```
Set aside $`b_0`$ cells. Partition the rest by their common value of
```math
(a_j,g_{k_1}(j),g_{k_2}(j),g_{k_3}(j)).
```
Suppose $`S`$ contains every balanced vector constant on each of these classes and zero on the cells set aside. If
```math
R+2b_0\le m/200,
```
a nonnegative combination of ordinary distance exchanges strictly lowers the full peak. Full rank $`L-1`$ with $`b_0=0`$ is sufficient. To test the weaker span condition one may subtract the uniform probability vector on a fixed nonempty class from the uniform vector on each other class and test these differences for membership in $`S`$.

Indeed, restrict the theorem's vector to the retained cells. Restore balance by reducing the larger remaining total transfer to the smaller, which is possible by scaling one color's changes toward zero. The total change of the vector in the sum of absolute values is at most $`2b_0`$. Average within each class, preserving the three resulting slopes. Since $`\lvert g_k\rvert\le1`$ and the direction remains inward, we lose at most $`2b_0+R`$ at any old maximum. The same argument without deletions or a span condition gives the fractional conclusion. Strict slopes at all maximizing knots suffice by the positive slack at the other knots, the quadratic remainder $`-\epsilon^2\int v(x)v(x+k)\,dx`$ and linear interpolation between knots of a step profile.

For the ordinary conclusion write the resulting direction as $`\sum_s\beta_s V_s`$. The [complement identity](exchange-distances.md#all-real-distances-in-the-first-order-test) gives $`\sum_s V_s=n(1-2a)`$. Using weights $`1/n-\epsilon\beta_s`$, nonnegative for sufficiently small positive $`\epsilon`$, gives the exact complement of the improving profile. Its signed peak is unchanged under color exchange.

There is also a restriction on a distribution $`\lambda`$ on $`K`$ with nonnegative average slope for every balanced inward direction. For **each** such triple,
```math
\sum_{k\in K}\lambda_k\min_i\|g_k-g_{k_i}\|_1>m/200.
```
Simply average the three-shift estimate with the error at each knot. In particular no such distribution can concentrate on just three signed knots. A finite extremizer needs such a distribution by finite minimax. A distribution tested only against the original nonnegative distance columns has weaker requirements.

## From a common direction to a finite list of weights

Reflect if needed and order the three signed lags as $`p,\sigma q,\tau r`$, with $`0\lt p\le q\le r\lt L`$ and signs $`\sigma,\tau=\pm1`$. Put $`u=a-b`$ on the board. Write the change as $`v=-u z`$, with $`0\le z\le1`$ and $`\int u z=0`$. For any probability weights $`\alpha_i`$ on the three rows, put $`g=\sum_i\alpha_i g_{k_i}`$. The largest weighted decrease is
```math
\max_z\int u z g=\min_{-1\le t\le1}\int [u(g+t)]_+ .
```
This is linear programming duality for the single balance constraint. All functions involved are constant on finitely many types given by the center color and the three scores, so averaging on types makes the problem finite. The parameter $`t`$ is the multiplier for balance. Outside the indicated interval one of the colors has zero positive part and moving toward the interval cannot increase the integral.

The integral on the right is piecewise linear in $`(\alpha_1,\alpha_2,\alpha_3,t)`$. Intersect the probability simplex and $`[-1,1]`$ with the planes
```math
\sum_i\alpha_i z_i-t=0,\qquad z\in\{-1,0,1\}^3 .
```
This includes both endpoints of the multiplier interval and every possible change of sign. The minimum on each closed piece occurs at a vertex. Take three independent planes, including the coordinate faces $`\alpha_i=0`$ among the choices, form their signed three-by-three minors, and normalize by the sum of the first three coordinates. Retain nonnegative probabilities and multipliers in range. The [checker](check_three_signed_shifts.py) also includes the harmless subdivision $`t=0`$. There are 140 distinct normalized vertices. Write each as $`(a_1,a_2,a_3,T)/A`$ with primitive integers and $`A=\sum_i a_i>0`$.

Below we prove that the positive-part integral is strictly above $`m/200`$ at each vertex. The finite minimax theorem then supplies one balanced inward direction with all three decreases strictly above $`m/200`$.

## Exact local calculation

For each real $`x`$ inspect the seven sites
```math
x-r,\quad x-q,\quad x-p,\quad x,\quad x+p,\quad x+q,\quad x+r .
```
Use letters 0 for outside, 1 for red and 2 for blue. For each pattern with a nonempty consecutive block on the board, let $`X_\omega`$ be its measure divided by $`m`$. These nonnegative variables have total at most $`(L+2r)/m\le16`$. A pattern with a nonempty block flanked on both sides by outside sites is impossible if the gap between the flanking sites is at most $`r`$. For this exclusion use only single magnitudes and differences of two magnitudes. Coincident sites require fewer patterns and preserve the identities below.

At an on-board center put $`F_\omega=[u(\sum_i a_i g_{k_i}+T)]_+`$, and put $`F_\omega=0`$ elsewhere. The integral divided by $`m`$ is $`\sum X_\omega F_\omega/A`$. We use the following constraints.

1. Center red and blue counts agree and the red count times 25 is at most 66.
2. Counts specifying red or blue at up to four sites agree under common translation. Use the formal offsets in $`p,q,r`$ to recognize equal shapes. Every ordered red-blue pair count is at most one. The three marked counts are at least $`1023/1024`$.
3. For two sites at positive separation $`d`$, the normalized count with one specified site on the board and the other outside equals $`\min(d,L)/m`$. The counts from the center to the three positive offsets therefore supply $`p/m,q/m,r/m`$. Use the linear upper bound $`d/m`$ for each missing count, with equality for single magnitudes and differences. For a sum of two magnitudes use each summand divided by $`m`$ as a lower bound.

These constraints suffice except at signs $`(+,+,-)`$ and vertex $`(1,1,2,0)/4`$. For this case the following four calculations cover all possibilities.

| Case | Restriction | Additional observations |
| --- | --- | --- |
| wide | $`2r\ge L`$ | The two extreme sites cannot both be on the board. |
| upper | $`2r\le L,\ 2p\ge r`$ | Compare $`p`$ with $`r`$ using the larger inner position. |
| lower | $`2r\le L,\ 2q\le r`$ | Compare $`q`$ with $`r`$ using the smaller inner position. |
| split | $`2r\le L,\ 2p\le r\le2q`$ | Compare $`p`$ with $`r`$ using the smaller position and $`q`$ with $`r`$ using the larger. |

When $`2r\le L`$ a nonempty pattern cannot have both extreme sites outside. To compare $`s`$ with $`r`$, let $`i=\min(s,r-s)`$, $`j=\max(s,r-s)`$. Use an auxiliary seven-site pattern at offsets $`-r,-j,-i,0,i,j,r`$, with $`r=i+j`$. Use the [two-contact constraints](two-active-distances.md#seven-positions-and-their-constraints) on this pattern, relaxing both exact-contact equalities to upper bounds of one. In particular only translation through size three, the weaker balance bound $`3n/m\le8`$, the pair caps and the missing-count constraints are needed there. These constraints remain valid for $`i=0`$ and coincident sites. Match every nonempty five-letter count at offsets $`-r,-s,0,s,r`$ between the auxiliary and primary patterns. The two sets describe the same points of the same coloring. Each auxiliary population has total at most 16 and contributes zero directly to the objective.

## Integer verification

The [certificate](three-signed-shifts.json) lists sparse signed integer multipliers for each of $`4\cdot140-1+4=563`$ calculations. For a row $`M_jX\le b_j/1024`$ require its multiplier $`y_j\le0`$ and allow either sign on an equality. Put $`D=10^7`$ and
```math
e=\max\big(0,\max_\omega(\sum_j y_jM_{j,\omega}-DF_\omega)\big).
```
If there are $`B`$ populations including the primary one, the bound on the normalized integral is
```math
\frac{\sum_j y_j b_j-1024\cdot16B e}{1024DA}.
```
This follows by summing the weighted constraints and subtracting the maximum possible error on the nonnegative pattern counts. The least replayed bound is $`210643507/40960000000>1/200`$. A numerical linear program supplied candidate multipliers. Only the integer inequalities are used in the proof.

## An example with arbitrarily long ties

Take the 38-cell word
```text
01111101110000100000001011001000111111
```
and integers $`d\ge40h`$, $`h\ge1`$. Replace each bit by a block whose first $`h`$ cells carry its mirror partner's bit and whose remaining $`d-h`$ cells carry the original bit. The new word has $`19d`$ cells of each color. Its peak is $`9d-h`$ at
```math
-7d,\quad -5d,\quad [9d-h,9d].
```
Its three magnitudes at the block knots have no sum relation. Taking $`d=40h+1`$ gives arbitrarily long runs of ties even after common dilation factors are removed, since the first two color runs have lengths $`h,d-h`$. The base maximizing pairs at the three knots use 19 red and 18 blue endpoints. In the unreflected portions these give at least $`19(d-h)`$ and $`18(d-h)`$ endpoints of the new maximizing pairs. Thus the [endpoint test](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts) passes since $`37(9d-h)\le342(d-h)`$.

The ordinary move $`V_d/3`$ lowers the full peak to $`(77d-6h)/9`$ at $`-7d`$. To check both formulas, the heights before and after the move are constant on the two parts of each block. The possible overlap breakpoints are $`kd,kd+h,kd-h`$. At each such lag, intersection lengths and hence overlaps are linear in $`d,h`$ on $`d\ge3h\ge0`$, because the ordering of the shifted and original endpoints is fixed there. The checker evaluates the generating rays $`(1,0),(3,1)`$. Their maximizing knots are respectively $`-7,-5,9`$ and $`-21,-15,26,27`$ before the move, and $`-7,-6`$ and $`-21`$ after it. Only common equalities survive positive combinations of the rays. Interpolation gives the stated interval.

This family illustrates the distinction between the transfers and the distance test. Its explicit exchange works independently of the spanning hypothesis. The base word itself has full exchange rank, verified modulo two. The calculation makes no rank claim for the expanded words.

```sh
python3 -I -O -B check_three_signed_shifts.py
```

**Scope and attribution.** The [earlier two-contact calculation](two-active-distances.md), [related triple](three-related-distances.md) and [signed span criterion](cell-transfers.md) are antecedents. The arbitrary triple bound uses a single balance multiplier and matched five-site counts. The bounded December 23 check covered White, [Haugland](https://doi.org/10.1006/jnth.1996.0064), the [bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html), the [formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/), both permanent branches and the [campaign history](https://github.com/1337isnot1337/solved-conjectures/issues/1278). No matching published result was located. Independent mathematical review is pending. Ordinary exchanges for unrestricted partitions, finite attainment in general and the exact value of the constant remain open.
