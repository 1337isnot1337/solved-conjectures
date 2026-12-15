# Exchanges at three distances when one is the sum of the other two

Split an interval $`I`$ of length $`L=2n`$ into red and blue sets of measure $`n`$. Write $`a,b`$ for their indicators, extended separately by zero. Put $`C(t)=\int a(x)b(x+t)\,dx`$ and $`m=\max C`$. A contact is a signed shift attaining $`m`$. Erdős asks for the sharp asymptotic minimum of $`m/n`$. The Swinnerton-Dyer equivalence in Haugland's work permits complementary fractional heights as competitors. White's Theorem 1 gives $`m/n\ge0.379005>25/66`$. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White, equations (1.1) and (2.1) and Theorem 1](https://arxiv.org/pdf/2201.05704#page=2)

**Three-distance theorem, independent review pending.** Let $`0\lt p\le q`$ and $`v=p+q`$. Mark one sign for each of $`p,q,v`$. If all three marked overlaps are at least $`(1-1/1024)m`$, a single convex mixture of $`V_p,V_q,V_v`$ has first variation **strictly below $`-m/256`$ at each marked shift**. The theorem holds for measurable binary colorings at all board sizes and allows other contacts.

**Exclusion of finite attainment.** Let a finite word have $`J`$ interior color changes. Suppose every maximizing real magnitude is within $`r`$ of one of $`p,q,p+q`$. If $`1024(J+1)r\lt m`$, some mixture at these three distances lowers the peak over every real shift. This covers multiple positive and negative plateaus in each group. The spacing and number of tied native shifts are unrestricted under the covering condition. A version using the actual changes in the coloring under translation is proved below.

The direction on the board is $`V_s(x)=\sum_{e\in\{-s,s\}}\mathbf1_I(x+e)(a(x+e)-a(x))`$, extended by zero. For a direction $`W`$ the first variation is $`L_W(k)=\int W(x)(b(x+k)-a(x-k))\,dx`$. Write $`B_{k,s}=L_{V_s}(k)`$. The two ends of each exchanged pair balance in mass. At a red point a convex mixture $`W`$ takes values in $`[-2,0]`$, and at a blue point in $`[0,2]`$. Thus $`a+\epsilon W`$ is feasible for $`0\le\epsilon\le1/2`$. [First variation and quadratic expansion](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)

## Local counts on nine positions

Reflect the board to make the marked $`p`$ positive. Write the other signs as $`\sigma,\tau`$. The marked shifts in order are $`k_1=p,\ k_2=\sigma q,\ k_3=\tau v`$. The near-maximum hypothesis implies $`v\lt L`$. At each real $`x`$ inspect the nine positions
```math
x+ip+jq,\qquad i,j\in\{-1,0,1\}.
```
Their order is fixed on each of $`0\le p/q\le1/2`$ and $`1/2\le p/q\le1`$. At a shared endpoint use the order from either neighboring interval. The letter at each site is outside, red or blue. All on-board letters occupy one consecutive block. Discard the all-outside pattern. A block with sites missing on both sides is also impossible when its two immediate outside neighbors have separation at most $`v`$ throughout the chosen ratio interval. They would have to straddle the entire board. These rules leave 1,956 patterns on the first interval and 1,916 on the second. Coincident sites impose additional restrictions which every actual population satisfies.

Let $`X_\omega\ge0`$ be the measure of points giving pattern $`\omega`$, divided by $`m`$. Their total is at most $`(L+2v)/m\le3L/m\le16`$. The exact verifier constructs these constraints.

1. A specified configuration of red or blue letters on one to four sites has the same normalized count at every formal translate. The displacement of a site is stored as its two integer coefficients of $`p,q`$. Formal translation always gives an actual translation, including at coincident spacings.
2. The red and blue center counts agree, and 25 times the red center count is at most 66 by White's bound.
3. For each represented ordered displacement, the red-to-blue count is at most one. At the three marked displacements it is at least $`1023/1024`$. One representative suffices by translation.
4. If a site is on the board and a later site at distance $`d=hp+tq`$ is outside, their normalized count is $`\min(L,d)/m`$. Missing counts from the center to $`p,q`$ are $`p/m,q/m`$. This supplies an upper bound $`h(p/m)+t(q/m)`$ for each missing count, with equality whenever $`d\le v`$ throughout the ratio interval. The latter linear inequality is checked at its two endpoints.

For a signed offset $`k`$ let $`P_k`$ indicate red at the center and blue at $`k`$, or blue at the center and red at $`-k`$. Let $`Q_k`$ indicate red at the center and red at $`-k`$, or blue at the center and blue at $`k`$. Put $`g_i=Q_{k_i}-P_{k_i}`$ and $`F_s=P_s+P_{-s}`$. The number $`F_s`$ counts opposite-color neighbors of the center at distance $`s`$. On multiplying the signed exchange by the first-variation kernel on each center color one obtains
```math
B_{k_i,s}/m=\sum_\omega X_\omega g_i(\omega) F_s(\omega),\qquad F_s\ge0 .
```
The two-contact proof uses the same signed identity. [Earlier calculation](two-active-distances.md#seven-positions-and-their-constraints)

## One mixture for the three marked shifts

Let $`\lambda`$ be any probability vector on the three marked rows. It is enough to show that some column $`s\in\{p,q,v\}`$ has weighted slope below $`-m/256`$. Indeed the maximum over $`\lambda`$ of the minimum column slope equals the minimum over convex column mixtures of the maximum row slope, by finite matrix minimax. The certificate gives a uniform strict margin below the threshold.

Cover the probability triangle by recursively bisecting all three sides and retaining all four closed subtriangles. The vertices have nonnegative integer barycentric numerators summing to $`D=4096`$. In a terminal triangle with vertices $`u`$ in these numerator units define, for each pattern,
```math
H_\omega=\max_u\sum_{i=1}^3 u_i g_i(\omega).
```
For any $`\lambda`$ in that triangle, $`\sum_i\lambda_i g_i(\omega)\le H_\omega/D`$. This bound can be multiplied by $`F_s(\omega)`$ because it is nonnegative. At each terminal triangle the certificate supplies three nonnegative integers $`a_s`$ summing to $`S=10^7`$ and signed constraint multipliers $`h_j`$. Inequalities require $`h_j\ge0`$. Write each constraint as $`\sum_\omega X_\omega f_j(\omega)\le b_j/1024`$, with equality for the translation, balance and applicable board identities. With
```math
R_\omega=H_\omega\sum_s a_s F_s(\omega)-D\sum_j h_j f_j(\omega),
```
the mixture with weights $`a_s/S`$ has weighted slope divided by $`m`$ at most
```math
\frac{D\sum_j h_j b_j+16\cdot1024\max(0,\max_\omega R_\omega)}
     {D S\cdot1024}.
```
The term with 16 bounds the residual using nonnegativity and total mass. The verifier checks strict comparison with $`-1/256`$ in every terminal triangle. A mixture with weighted slope below the threshold must have at least one such column. This completes the minimax argument. The partition and multipliers were found by numerical linear programming. The proof checks only integers. [Exact verifier](check_related_distances.py) · [Compressed JSON certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-36-minimum-overlap/related-distance-certificates.json.xz)

The common denominator is 41,943,040,000,000. The threshold numerator is −163,840,000,000. Each listed upper numerator is the largest over the completed triangles in that case.

| Ratio interval | Signs of q and v | Terminal triangles | Largest upper numerator |
| --- | --- | ---: | ---: |
| $`[0,1/2]`$ | −, − | 277 | −187,429,175,296 |
| $`[0,1/2]`$ | −, + | 259 | −279,792,435,200 |
| $`[0,1/2]`$ | +, − | 262 | −212,976,873,472 |
| $`[0,1/2]`$ | +, + | 340 | −169,794,465,792 |
| $`[1/2,1]`$ | −, − | 358 | −193,653,313,536 |
| $`[1/2,1]`$ | −, + | 319 | −170,598,965,248 |
| $`[1/2,1]`$ | +, − | 415 | −172,431,777,792 |
| $`[1/2,1]`$ | +, + | 355 | −176,374,620,160 |

The compressed JSON contains eight records in ratio and sign order. In each tree, an internal node contains the four children and a leaf contains the three weights and the nonzero row multipliers. For fast integer replay the checker stores a coefficient vector as a polynomial evaluated at $`2^{64}`$. Before extracting the residuals it checks the bound $`2DS+D\sum_j\lvert h_j\rvert\max_\omega\lvert f_j(\omega)\rvert\lt2^{63}`$ using upper bounds for the individual row heights. Adding $`2^{63}`$ to each coefficient therefore leaves every digit in $`[0,2^{64})`$ and makes extraction exact.

## Three groups of contacts

For a shift difference $`h\ge0`$ define
```math
T(h)=\lVert a(\cdot+h)-a\rVert_1+\lVert b(\cdot+h)-b\rVert_1
=2\big(\min(h,L)+C(h)+C(-h)\big).
```
Where exactly one of the two positions is on the board, the contribution is one. Inside their overlap two unlike colors contribute two. For $`\lvert k-k'\rvert=h`$ the zero integral of each translated difference gives
```math
\lvert C(k)-C(k')\rvert\le T(h)/4,\qquad
\lvert L_W(k)-L_W(k')\rvert\le2T(h)
```
for every convex exchange mixture $`W`$. For the first inequality multiply the difference of the two blue translates by $`0\le a\le1`$ and bound its integral by half its $`L^1`$ norm. Changing variables gives the same estimate with red in place of blue. Take the smaller of the two bounds. The second inequality uses $`\lVert W\rVert_\infty\le2`$. Also $`\lVert V_s-V_t\rVert_1\le T(\lvert s-t\rvert)`$ for $`s,t\in[0,L]`$. [Distance translation estimate](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s)

Suppose each signed contact under consideration can be assigned to $`s\in\{p,q,p+q\}\subset(0,L)`$ so that $`T(\lvert\lvert k\rvert-s\rvert)\le R\lt m/512`$. There is one convex mixture $`W`$ on the three representatives satisfying
```math
L_W(k)\le-m/256+2R\lt0
```
at every such contact. To prove this, each row $`k`$ cuts out a closed convex set of mixture weights in the two-dimensional probability triangle by the displayed weak inequality. Consider any three rows.

* If at most two representatives are assigned, the earlier two-distance argument gives a common mixture at those representatives with slopes at most $`-m/32+R`$. Its hypotheses follow from the bound on $`\lVert V_{\lvert k\rvert}-V_s\rVert_1`$. This also handles one or two rows. [Two-group proof](two-active-distances.md#lowering-the-whole-peak)
* If all three representatives are assigned, give each representative the sign of its row. By the translation estimate each marked overlap is at least $`m-R/4>(1-1/1024)m`$. The three-distance theorem supplies a mixture with slopes below $`-m/256`$ there. Returning to the actual shifts costs at most $`2R`$ at each row.

Every three of the convex sets intersect. The planar Helly theorem gives a common point in every finite subfamily. Compactness of the probability triangle gives a common point even for infinitely many contacts. If these are all the contacts, strict first variation with a uniform negative margin lowers the whole peak. Indeed $`L_W`$ is continuous by continuity of translations in $`L^2`$. The old peak has positive slack on the compact set away from a neighborhood of its maximizers, and the quadratic error is bounded by $`\epsilon^2\lVert W\rVert_2^2`$ at every shift.

For a word with $`J`$ interior jumps, $`T(h)\le2(J+1)h`$ because an on-board color change over length $`h`$ must cross an interior jump. This proves the stated width criterion. If an unused representative lies outside the board, discard its empty group and use the two-group proof. An assigned representative within the stated radius has positive overlap with its assigned sign by the same translation estimate and must lie inside the board.

Two consequences concern any distribution on maximizing native shifts whose weighted first variation is nonnegative at every native distance. At finite attainment such a distribution exists by finite minimax. On the rows of three native magnitudes $`p,q,p+q`$ use the preceding argument with $`R=0`$. The resulting mixture has slopes at most $`-m/256`$ there and at most $`4m`$ elsewhere, by $`\lvert B_{k,s}\rvert\le2(C(s)+C(-s))`$. Thus at least $`1/1025`$ of the probability lies outside those three magnitudes. More generally, suppose the distribution is supported on precisely three magnitudes $`u_1\lt u_2\lt u_3`$. Write $`e=u_3-u_2-u_1`$. Choosing $`p=u_1+e/3`$ and $`q=u_2+e/3`$ places the three representatives within $`\lvert e\rvert/3`$ of their rows. Positivity follows from $`e>-u_1`$. A real exchange at an integer row has the linear interpolation of its two adjacent integer-distance slopes, so nonnegativity of the distribution extends to all real distances. The exclusion therefore requires
```math
1024(J+1)\lvert u_3-u_2-u_1\rvert\ge3m .
```
[Minimax distribution](plateau-exchanges.md#a-necessary-condition-on-sums-of-maximizing-shifts) · [Interpolation in real distance](exchange-distances.md#all-real-distances-in-the-first-order-test)

## Exact examples and scope

The earlier 40-cell word `0000100100111010111111110101100111000000` has peak eight. At the three contacts $`-1,2,3`$, the response matrix for distances $`1,2,3`$ is diagonal with all three diagonal entries equal to $`-16`$. Every strictly descending mixture drawn from these three distances must use all three. [Earlier word and unrestricted finite-amplitude results](exchange-distances.md)

For a full-peak example start with blue and alternate runs of lengths
```math
8192,\ 4096,\ 4097,\ 6143,\ 2048,\ 12289,\ 2047,\ 2048,\ 4096,\ 2048,\ 6144 .
```
Here $`n=26624`$, $`m=12288`$, and both maximizing endpoint sets have size $`n`$. The complete signed contact set consists of $`[-16385,-16384]`$, $`[-4097,-4096]`$, $`[4096,4097]`$ and $`[12288,12289]`$. The three distance representatives are $`4096,12288,16384`$. Their covering radius is one, with $`1024(J+1)=11264\lt m`$. Any two intervals satisfying the previous width criterion miss one of the three representatives. The feasible profile
```math
a+\frac{2V_{4096}+V_{12288}+V_{16384}}{10}
```
has normalized peak $`236747/532480\lt6/13`$, uniquely at $`-2048`$. Replacing each cell by $`d`$ equal-colored cells multiplies the shifts and counts by $`d`$, preserves both normalized peaks and puts $`d+1`$ consecutive native contacts on each of the four plateaus.

The checker replays all 2,585 triangles, checks the predicted common-weight inequalities on 836 systems in all 1,274 balanced words through twelve cells, and recomputes the examples. Actual pattern histograms check the signed identity and the population constraints under both orders and sign choices, including $`p=q`$ and $`q=2p`$. The full peak of a native step profile is attained at a native knot by linear interpolation. From this directory run
```sh
python3 -I -O -B check_related_distances.py
```

**Attribution and status.** The continuous formulation, White's bound, finite matrix minimax and planar Helly are established ingredients. The two-contact theorem and translation estimates come from the earlier research package. The new candidate results are the near-maximum three-distance certificate, the common exchange for the covered contact sets, and the restriction on three-magnitude obstructions. A bounded check of the primary papers, current bounds and formal-statement catalogues, both repository branches and the #36 issue and review history found no prior three-distance result of this scope. The worked word's initial ratio already exceeds published upper bounds. These results have exact author checks and await independent mathematical review. General finite attainment and the exact value of the constant remain open. [Two-contact result](two-active-distances.md) · [Bounds and sources](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/) · [Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
