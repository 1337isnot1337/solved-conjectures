# Lowering two maximizing overlaps at once

Consider a balanced measurable red-blue coloring of an interval $`I=[0,L]`$, with $`L=2n`$. Write $`a,b`$ for the two indicator functions, separately extended by zero, and put $`C(k)=\int a(x)b(x+k)\,dx`$ and $`m=\max_k C(k)`$. A *contact* is a signed shift with $`C(k)=m`$. For a binary coloring zero is inactive, $`m>0`$, and all contacts have magnitude below $`L`$. Erdős asks for the sharp asymptotic minimum of $`m/n`$. The Swinnerton-Dyer equivalence proved in Haugland's work permits a competitor with complementary fractional heights of mass $`n`$ each. White's Theorem 1 gives $`m/n\ge0.379005>3/8`$. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White](https://arxiv.org/pdf/2201.05704#page=2)

**Two-contact theorem, submitted for review.** For any two signed contacts $`k,\ell`$, there is an integer $`j\in[0,256]`$ for which the single direction
```math
W=\frac{jV_{\lvert k\rvert}+(256-j)V_{\lvert\ell\rvert}}{256}
```
has first variation strictly below $`-m/32`$ at both shifts. The weight may depend on the coloring. Other shifts can also attain $`m`$. The theorem applies at interior points of a plateau and on boards of arbitrary size.

Here $`V_s(x)=\sum_{e\in\{-s,s\}}\mathbf1_I(x+e)(a(x+e)-a(x))`$ on the board and is zero elsewhere. Write $`B_{k,s}=L_{V_s}(k)`$, where $`L_v(k)=\int v(x)(b(x+k)-a(x-k))\,dx`$. The two ends of each exchanged pair contribute opposite changes of mass, and $`a+\epsilon W`$ has admissible heights for $`0\le\epsilon\le1/2`$. The one-distance bound $`B_{k,\lvert k\rvert}\le C(2k)-2m\le-m`$ settles equal magnitudes. Also $`\lvert B_{k,s}\rvert\le\lVert V_s\rVert_1=2(C(s)+C(-s))\le4m`$. [One-distance proof and exact expansion](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)

## Seven positions and their constraints

Order the two magnitudes as $`u\lt v`$, and reflect the board if needed so the first signed contact is $`u`$ and the second is $`\sigma v`$, $`\sigma\in\{-1,1\}`$. Put $`p=\min(u,v-u)`$, $`q=\max(u,v-u)`$. Then $`v=p+q\lt L`$, and $`u`$ is either $`p`$ or $`q`$. At each real $`x`$ record the seven letters at offsets
```math
-p-q,\quad -q,\quad -p,\quad 0,\quad p,\quad q,\quad p+q .
```
Each letter is outside, red, or blue. The on-board letters form a consecutive block. For each of the 494 possible nonempty patterns $`\omega`$, let $`X_\omega`$ be the measure of its occurrences divided by $`m`$. Their total is at most $`(L+2v)/m\le3L/m\le16`$. Coincident positions when $`p=q`$ can only remove patterns. The following constraints hold for every such population.

1. Counts of specified red or blue letters on one, two, or three sites are invariant under simultaneous translation. The checker groups shapes using the formal coefficients of $`p,q`$ in their offsets. Additional coincidences at particular ratios preserve all these identities.
2. Red and blue center counts agree. Three times the normalized red center count is at most eight by White's bound.
3. The normalized count of ordered red-blue pairs at any represented displacement is at most one. It equals one at the two signed contacts. Translation invariance lets the checker use any representative pair.
4. For sites $`i\lt j`$ at offsets $`s_i,s_j`$ let $`M_{ij}`$ be the normalized count with $`i`$ on the board and $`j`$ outside. Then $`mM_{ij}=\min(L,s_j-s_i)`$. Write $`s_j-s_i=hp+tq`$. The normalized missing counts from the center to $`p,q`$ are exactly $`p/m,q/m`$. Thus $`M_{ij}\le h(p/m)+t(q/m)`$. Equality holds whenever $`t\le1`$ and $`h+t\le2`$. Indeed $`(h-1)p+(t-1)q\le0`$ throughout $`0\le p/q\le1`$ by checking both endpoints, so the gap is at most $`p+q`$.

For a signed offset $`d`$, let $`P_d`$ indicate red at the center and blue at $`d`$, or blue at the center and red at $`-d`$. Let $`Q_d`$ indicate red at the center and red at $`-d`$, or blue at the center and blue at $`d`$. At a red center $`V_s`$ is minus the number of blue neighbors, and at a blue center it is the number of red neighbors. Multiplication by the first-variation kernel gives the same pattern formula on both colors.
```math
B_{d,s}/m=\sum_\omega X_\omega (Q_d-P_d)(P_s+P_{-s}) .
```
The all-outside pattern contributes zero throughout.

## Certificate and choice of weight

For a grid numerator $`j`$ put $`G_d(j)=(jB_{d,u}+(256-j)B_{d,v})/(256m)`$. Each of the four order and sign cases has an integer partition of $`[0,256]`$. For every successive interval $`[a,b]`$, the certificate proves
```math
\min\big(G_u(a),G_{\sigma v}(b)\big)\lt-1/32 .
```
At zero the second row is below the threshold by the one-distance bound. At 256 the first row is below it. If the first row is already below at zero, both are good there. Otherwise take the first partition endpoint where the first row is below. The first row was at least the threshold at the preceding endpoint, so the certified inequality forces the second row below at the new endpoint. This proves the theorem. Reversing the original order replaces $`j`$ with $`256-j`$ on the same grid.

| Smaller magnitude | Larger signed contact | Intervals | Largest certified numerator |
| --- | --- | ---: | ---: |
| $`p`$ | $`-v`$ | 16 | −80,175,488 |
| $`p`$ | $`+v`$ | 9 | −90,511,104 |
| $`q`$ | $`-v`$ | 19 | −83,153,408 |
| $`q`$ | $`+v`$ | 15 | −81,663,744 |

The common denominator is 2,560,000,000, so the threshold numerator is −80,000,000. Each interval supplies an integer $`T`$ between zero and $`S=10^7`$. The checker bounds $`(T/S)G_u(a)+(1-T/S)G_{\sigma v}(b)`$ from above. It subtracts integer multiples of the constraints after clearing the denominator $`256S`$. Inequality multipliers must be nonnegative and equality multipliers may have either sign. To the weighted sum of the right sides it adds 16 times the positive part of the largest residual coefficient among the 494 patterns. Nonnegativity of $`X_\omega`$ and its mass bound justify this final term. The table gives the least favorable verified bound in each case. Floating-point linear programming supplied the candidate multipliers. The proof uses the integer data and the exact check. [Certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-36-minimum-overlap/two-active-distances.json) · [Standard-library checker](check_two_active_distances.py)

## Lowering the whole peak

Let $`K`$ be the full set of real contacts. Suppose there are two positive distances $`s,t`$ and a number $`0\le R\lt m/32`$ such that every $`k\in K`$ satisfies
```math
\min\{\lVert V_{\lvert k\rvert}-V_s\rVert_1,\ \lVert V_{\lvert k\rvert}-V_t\rVert_1\}\le R .
```
Then some grid mixture $`W=\alpha V_s+(1-\alpha)V_t`$ has $`L_W(k)\le-m/32+R\lt0`$ at **every** contact. Consequently a small positive multiple of $`W`$ lowers the peak over all real shifts.

Assign each contact to a representative satisfying the bound. For each row $`k`$, the grid weights meeting the asserted weak inequality form an interval in the ordered grid, since $`L_W(k)`$ is affine in $`\alpha`$. Two rows assigned to the same representative meet at its pure weight by the one-distance bound. For rows in different groups first apply the two-contact theorem at their actual magnitudes. Replace each distance in the resulting mixture by its representative. The direction changes by at most $`R`$ in $`L^1`$, and the first-variation kernel is bounded by one at either row. The two intervals therefore intersect. A single row also has a good endpoint. Pairwise intersecting intervals in a finite ordered set have a common member, the largest of their left endpoints. This works for infinitely many rows as well. Finally $`C`$ and $`L_W`$ are continuous, all contacts are in a compact interval, and the quadratic remainder is bounded uniformly by $`\epsilon^2\lVert W\rVert_2^2`$. The negative margin on the contact set extends to a neighborhood, and its complement in $`[-L,L]`$ has positive slack. This proves strict improvement of the entire peak.

For a word with $`J`$ interior color changes, $`\lVert V_h-V_{h'}\rVert_1\le 2(J+1)\lvert h-h'\rvert`$. If every maximizing **real** magnitude lies in the union of two intervals each of length at most $`w`$ and $`(J+1)w\lt m/32`$, take their midpoints. Such a word cannot attain the limiting constant. The intervals may be arbitrarily far apart and contain arbitrarily many consecutive maximizing integer shifts. To check the premise on a unit-cell word, join every consecutive pair of maximizing integer knots by its entire real interval. [Translation estimate](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)

There is also a restriction when more groups are present. Suppose a finite word has a probability distribution on maximizing native knots whose averaged first variation is nonnegative for every nonnegative combination of native distance exchanges. At finite attainment such a distribution exists by finite minimax. On the subset of knots of any two given magnitudes, the interval argument with $`R=0`$ supplies one mixture with row slopes at most $`-m/32`$. All other rows have slope at most $`4m`$. Thus the mass $`\theta`$ at these two magnitudes satisfies $`0\le-\theta m/32+4m(1-\theta)`$, so $`\theta\le128/129`$. In particular any such obstruction requires at least three distinct magnitudes. [Minimax argument](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts)

## Examples, checks and scope

On `01110100` with red denoted by one, the peak is two. At shifts $`-1,4`$, the rows of the first-variation matrix for $`V_1,V_4`$ are $`(-5,2)`$ and $`(1,-4)`$. Either pure exchange raises one of these two overlaps. Their equal mixture has slope $`-3/2`$ at both.

For an example with three plateaus, start with red and alternate runs of lengths
```math
2,\ 3069,\ 4095,\ 1023,\ 2042,\ 1025,\ 2047,\ 3069 .
```
Here $`n=8186`$, $`m=4092`$ and $`J=7`$. The full signed contact set consists of the real intervals $`[-4095,-4090]`$, $`[2042,2047]`$ and $`[4090,4095]`$. All 8,186 cells of each color are endpoints of maximizing pairs, and $`2m/n\le1`$ passes the endpoint condition. The contact magnitudes lie in two intervals of width five, and $`(J+1)5=40\lt m/32`$. The two-distance theorem applies. In this case an explicit finite move $`a+(V_{2044}+V_{4092})/5`$ gives normalized peak $`17611/40930\lt4092/8186`$ uniquely at shift 1023. Dilating all run lengths and both exchange distances by any positive integer $`d`$ preserves the two normalized peaks and yields $`5d+1`$ consecutive maximizing signed shifts on each original plateau.

A second family shows why one may need both groups for a first-order improvement. Start with blue and alternate runs with the lengths below.
```math
513,\ 511,\ 128,\ 128,\ 128,\ 384,\ 128,\ 256,\ 128,\ 128,\ 128,\ 513,\ 255,\ 128,\ 640 .
```
Here $`n=2048`$, $`m=1023`$, and every cell is a maximizing endpoint. The contact set is $`[-513,-511]\cup[511,513]\cup[1023,1024]`$. Call the magnitude intervals the short and long bands. Since $`J=14`$, the translation estimate bounds the $`L^1`$ distance of every normalized mixture within a single band from its representative $`V_{512}`$ or $`V_{1024}`$ by 30. The direct values $`B_{1024,512}=127`$ and $`B_{-512,1024}=385`$ show that every mixture confined to either band strictly raises some contact at first order. The move $`a+(V_{512}+V_{1024})/5`$ lowers the full normalized peak to $`4713/10240`$, uniquely at $`-128`$. Dilating by $`d`$ preserves these conclusions and gives runs of $`2d+1`$ maximizing shifts on both signs.

The two bands differ at finite amplitude. The short move $`a+V_{512}/3`$ gives normalized peak $`939/2048`$ at $`+128`$. For a normalized long-band mixture $`W`$, the red cell $`[1153,1154)`$ always sees two blue neighbors, so $`W=-2`$ there and feasibility forces $`\epsilon\le1/2`$. Write $`Q_v=\int v(x)v(x-512)\,dx`$. Direct summation gives $`Q_{V_{1024}}=128`$. Expanding the difference of the two products gives $`\lvert Q_W-Q_{V_{1024}}\rvert\le4\lVert W-V_{1024}\rVert_1\le120`$ because both directions have supremum norm at most two. Hence $`L_W(-512)-\epsilon Q_W\ge385-30-248/2=231>0`$. Every positive feasible move confined to the long band raises the overlap at $`-512`$.

The checker also tests all 884 unordered pairs of distinct contacts in the 350 balanced words through ten cells. It cross-checks the pattern constraints and the derivative formula against direct cell counts for both relative signs, including equal site spacings. Each worked profile is checked at every native shift, which suffices by linear interpolation. Run the checker from this folder.
```sh
python3 -I -O -B check_two_active_distances.py
```

**Attribution and status.** The continuous formulation and numerical lower bound used here come from Haugland and White. Earlier work in this campaign supplies the one-distance estimate, the endpoint condition and the six-in-eight necessary condition. The simultaneous two-contact estimate and its consequences above are candidate partial results with exact author checks, awaiting independent mathematical review. A bounded search of the primary literature, the bounds catalogue, existing switching and fixed-mean refinement work, and the repository branches and tracking records found no previous simultaneous two-contact theorem. The exhibited normalized ratios already exceed published upper bounds. The examples verify the exchange mechanism. Whether all finite balanced partitions admit an improvement and the value of the sharp constant both remain open. [Previous necessary conditions](clustered-shifts.md) · [Earlier exchanges and literature](plateau-exchanges.md) · [Bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
