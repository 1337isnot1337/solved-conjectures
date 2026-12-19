# Which cells can move in an exchange at tied shifts?

Let $`a`$ be a balanced binary word on $`L=2n`$ unit cells numbered from zero. Extend red $`a`$ and blue $`b=1-a`$ separately by zero outside the board. Write $`C_f(t)=\int f(x)(1-f)(x+t)\,dx`$ with the same on-board complement convention, $`m=\max C_a`$ and $`K=\{k\in\mathbb Z:C_a(k)=m\}`$. A balanced fractional competitor with peak strictly below $`m`$ excludes attainment of the limiting minimum by $`a`$. The real maximizing set consists of the native contacts together with the intervals between adjacent native contacts. [Erdős, §18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2)

**Research results, independent review pending.** There is a finite alternative for strict first-order descent by signed, box-feasible distance directions, including those implemented on the original board by exchanging the two colors. It identifies which joint changes of cells each distribution on maximizing shifts has to obstruct. Ordinary distances on a subdivision can also allocate different such changes to different portions of each native cell. This can lower the full peak even when spreading exactly the same amounts uniformly through the cells raises an original maximizing overlap at every positive amplitude. The results allow arbitrarily long original plateaus. The general exclusion of finite attainment remains open.

## A finite alternative for the whole set of maximizing shifts

For integer $`s`$ put $`V_s(i)=\sum_{j=i\pm s,\ j\text{ on board}}(a_j-a_i)`$, with $`V_0=V_L=0`$. Let $`S`$ be the real span of these columns, $`c=L-\dim S`$ and $`\sigma_i=1-2a_i`$. A vector $`v\in S`$ is feasible at small positive amplitude exactly when $`\sigma_i v_i\ge0`$ for all $`i`$. Its mass is zero. Define
```math
g_i(k)=b_{i+k}-a_{i-k},\qquad L_v(k)=\sum_i g_i(k)v_i,\qquad A_v(k)=\sum_i v_i v_{i+k}.
```
The exact change of overlap is $`\epsilon L_v-\epsilon^2 A_v`$. Strict first-order descent at all native contacts lowers the full peak for small amplitude by the slack at the other native knots and affine interpolation.

A signed construction gives ordinary nonnegative distance coefficients. On a grid with $`N`$ cells of each color, $`\sum_s V_s=N(1-2a)`$. If $`v=\sum_s\beta_s V_s`$, the ordinary coefficients $`1/N-\epsilon\beta_s`$ are nonnegative for small positive $`\epsilon`$ and give the exact complement of $`a+\epsilon v`$. The two profiles have identical peak heights with the shift signs reversed. The same argument works for coefficients polynomial in $`\epsilon`$ that vanish at zero. We count the changed cells relative to either original color orientation and state which orientation realizes the construction. [Complement identity and projection of real distances onto the native cells](exchange-distances.md#all-real-distances-in-the-first-order-test)

Take a basis of $`S^\perp`$ starting with the all-ones vector. Denote the remaining $`c-1`$ entries at cell $`i`$ by $`z_i\in\mathbb R^{c-1}`$. After normalizing the total transferred mass to one, a direction takes amounts $`p_i`$ from red cells and gives amounts $`q_j`$ to blue cells. It belongs to $`S`$ precisely when the two probability vectors have the same mean of $`z`$,
```math
\sum_{i\ {\rm red}}p_i z_i=\sum_{j\ {\rm blue}}q_j z_j .
```
This follows by orthogonality to the chosen basis. In particular every red-to-blue pair is individually available when $`c=1`$.

Exactly one of the following holds.

1. A feasible signed distance direction has $`L_v(k)\lt0`$ for all $`k\in K`$.
2. There are a probability $`\lambda`$ on $`K`$ and an affine function $`H`$ of $`z`$ such that $`g_\lambda(i)=\sum_k\lambda_k g_i(k)`$ is at most $`H(z_i)`$ on red cells and at least $`H(z_i)`$ on blue cells.

Indeed the normalized feasible directions form a nonempty compact polytope. Apply finite minimax to their slopes. A distribution that is nonnegative on the whole feasible cone has $`g_\lambda=h+\sigma u`$, coordinatewise, with $`h\in S^\perp`$ and $`u_i\ge0`$ by finite-dimensional linear programming duality. Conversely this representation has nonnegative pairing with every feasible direction. Its $`h_i`$ are exactly the affine functions $`H(z_i)`$. The native test also characterizes existence of strict first-order descent allowing signed directions at real distances that satisfy the box condition. Their native cell averages belong to $`S`$, keep the inward signs and have exactly the original slopes at integer shifts. A successful native direction interpolates across all the real contacts.

For each choice of $`\lambda`$, it suffices to test feasible transfers on **at most $`c+1`$ cells**. An extreme point of the normalized polytope has at most $`c+1`$ nonzero entries because there are two probability normalizations and $`c-1`$ further scalar equalities. Any negative linear functional value already occurs at a vertex. If strict descent exists, one combined direction needs at most $`c+\lvert K\rvert`$ changed cells. Minimize the largest contact slope by introducing one free upper-bound variable. At an optimal vertex the number of positive transfer coordinates plus this free variable is at most $`c+1`$ plus the number of tight contact inequalities. An optimum vertex exists since the transfer polytope is compact and the optimum face is its graph at a fixed upper-bound value. This support argument is the usual polyhedral decomposition into sign-compatible elementary vectors. [Rockafellar's result and its polyhedral formulation in Müller–Regensburger](https://arxiv.org/abs/1512.00267)

There is a second-order restriction at the same time. For a weakly descending $`v`$ let $`Z=\{k\in K:L_v(k)=0\}`$. If no curve $`a+\epsilon v+\epsilon^2 w`$ with $`w\in S`$ lowers the peak, the second alternative has a certificate supported on $`Z`$ with
```math
u_i=0\quad\text{at every changed cell of }v,\qquad
\sum_{k\in Z}\lambda_k A_v(k)\le0.
```
To see this, $`w`$ is unrestricted in sign at cells already moving inwards and must point inwards at the other cells. If $`L_w(k)\lt A_v(k)`$ on $`Z`$, the quadratic coefficient is negative there. At the other contacts the linear coefficient is negative. A small amplitude therefore works. Otherwise separation of the achievable slope cone from the open inequalities gives a probability on $`Z`$ with nonnegative weighted slope on every such $`w`$ and nonpositive weighted $`A_v`$. The dual of the sign constraints now uses $`u_i`$ only at the unmoved cells. For either dual certificate the weighted slope at each native distance equals $`\sum_i u_i d_s(i)`$, where $`d_s(i)`$ counts opposite-colored neighbors at distance $`s`$. This last identity follows from $`V_s(i)=\sigma_i d_s(i)`$.

## A uniformly weak decrease always gives a strict finite move

There is an explicit exclusion allowing even consecutive zero-slope contacts. Suppose the uniform direction $`G=1-2a=n^{-1}\sum_sV_s`$ has $`L_G(k)\le0`$ for every $`k\in K`$. Equivalently every such $`k`$ satisfies $`\lvert k\rvert+C_a(-k)\ge L-3m`$. Then a nonnegative combination of ordinary native distances gives raw peak at most $`m-1/(2048L^3)`$. Thus failure of full-peak descent requires a contact with the **strict reverse** score inequality.

Indeed at a contact count the same-color pairs at displacement $`k`$ and subtract the two opposite-color counts. This gives
```math
L_G(k)=L-\lvert k\rvert-3m-C_a(-k),\qquad
A_G(k)=L_G(k)+m-C_a(-k).
```
When the first slope vanishes and the opposite shift is inactive, $`A_G(k)\ge1`$. If the opposite shift also maximizes, both quantities vanish and $`\lvert k\rvert=L-4m`$. There is at most one such magnitude. In this case use $`w=V_{L-4m}/(4L)`$, and otherwise use $`w=0`$. At either contact of this magnitude the exchange at its own distance has slope at most $`-m`$. [Self-distance inequality](plateau-exchanges.md#exchanging-the-colors-of-pairs-at-distance-s) · [Uniform first variation](shift-distribution.md#the-uniform-exchange)

Take $`\epsilon=1/(16L)`$ and the profile $`a+\epsilon G+\epsilon^2w`$. It preserves the box and balance. For every zero-slope contact, $`L_w-A_G\le-1/(4L)`$, using $`\lvert L_w\rvert\le1/2`$ at the unmatched contacts. At any native knot, $`\lvert A_G\rvert\le L`$, the absolute mixed quadratic coefficient of $`G,w`$ is at most one, and $`\lvert A_w\rvert\le1/(4L)`$. These follow from $`\lVert w\rVert_\infty\le1/(2L)`$. The terms of orders three and four have combined magnitude at most $`\epsilon^2(\epsilon+\epsilon^2/(4L))\lt\epsilon^2/(8L)`$. A strictly negative integer first slope is at most minus one and the higher terms cost less than $`\epsilon/8`$ there. At inactive knots the old slack is at least one and the total change has magnitude below $`1/8`$ since $`\lvert L_G\rvert\le L`$. Interpolation proves the stated deficit $`\epsilon^2/(8L)`$.

For example, `0010011000111111110000` has $`m=5`$, six consecutive maximizing shifts on each sign, and all 22 cells among the maximizing endpoints. The uniform direction has zero slope at $`-2,2,3`$. Its overlap at $`\pm2`$ is exactly five for every amplitude. With the distance-2 correction the larger example-specific choice $`\epsilon=1/4`$ lowers the normalized peak from $`5/11`$ to $`450257/991232`$. This mechanism works without testing how many native knots are tied.

## Applying exchanges on part of every cell

For real distance $`s`$, use the same two on-board neighbor exchanges on the interval. For $`0\lt t\lt1/2`$, let $`M_t`$ mean multiplication by the indicator that the fractional part of the coordinate lies in $`(t,1-t)`$. The following identity holds almost everywhere for $`0\le j\lt L`$,
```math
V_{j+1-t}-V_{j+t}=M_t(V_{j+1}-V_j).
```
At within-cell coordinate $`x`$, the forward neighbor changes from cell $`i+j`$ to $`i+j+1`$ when the fractional part of the distance passes $`1-x`$. The backward neighbor changes from $`i-j`$ to $`i-j-1`$ when it passes $`x`$. Both thresholds are passed between $`t`$ and $`1-t`$ if $`t\lt x\lt1-t`$, and neither is passed otherwise. An off-board summand is zero throughout the comparison until its neighbor enters the board. Summing the identity over $`j`$ from zero to $`s-1`$ realizes $`M_tV_s`$ for every positive integer $`s`$. Taking differences of these central intervals realizes any stepwise choice of directions in $`S`$ that is symmetric about the midpoint of every cell and uses the same subdivision across cells. For rational subdivision points the complement construction implements each feasible small change with ordinary nonnegative distances on that fine grid.

**Second-order descent with prescribed cell means.** Take inward directions $`v_1,\ldots,v_p\in S`$, positive weights $`\alpha_j`$ of sum one and mean direction $`v=\sum_j\alpha_jv_j`$. Assume $`L_v(k)\le0`$ at every native maximizer. Suppose its zero-slope set $`Z`$ contains no two consecutive integers and
```math
\sum_j\alpha_j A_{v_j}(k)>0\qquad(k\in Z).
```
Then for all sufficiently small positive $`\epsilon`$ there is a balanced profile with the exact native means $`a+\epsilon v`$ and strictly smaller full peak. Its complement is a nonnegative distance exchange on the original word. The original maximizing intervals may extend across any number of native cells. Only the zero-slope knots of the mean direction have the separation requirement.

The weights may be assumed rational. For nearby positive rational weights $`\alpha'_j`$ summing to one replace $`v_j`$ by $`(\alpha_j/\alpha'_j)v_j`$. This preserves the mean and inward signs, and the strict quadratic inequalities persist. Choose a small positive rational $`\gamma`$. On the first and last portions of length $`\gamma`$ of each cell use the direction $`v`$. In the middle, divide the interval into equal small periods. In each period use the directions $`v_j`$ in proportions $`\alpha_j`$, arranging the pieces symmetrically about the period midpoint. Write $`w_x`$ for the native vector used at within-cell coordinate $`x`$. This realizes an inward direction $`w`$ on a rational fine grid and preserves its native mean $`v`$ exactly.

At native $`k`$ the first variation is $`L_v(k)`$. At a fractional shift the reflection $`w_x=w_{1-x}`$ gives
```math
L_w(k+h)=L_v(k)+\int_0^h\big(L_{w_x}(k+1)-L_{w_x}(k)\big)\,dx,\qquad 0\le h\le1.
```
Split each shifted cell integral where it enters the next cell. The forward terms use the terminal interval of length $`h`$, the backward terms the initial interval of length $`h`$, and their integrals agree by reflection. For $`h\le\gamma`$ and $`h\ge1-\gamma`$ the resulting slope equals the affine interpolation of the two native slopes. In the middle, the difference from this interpolation is bounded by the period length times a fixed bound on the slope differences. Every pair of adjacent contacts has at least one strictly negative native slope. Hence its interpolant has a strictly negative maximum on $`[\gamma,1-\gamma]`$. The finitely many intervals admit a common sufficiently short period. On the original real contacts the only slope zeros are now the native knots in $`Z`$.

At those knots the autocorrelation is exactly
```math
A_w(k)=2\gamma A_v(k)+(1-2\gamma)\sum_j\alpha_j A_{v_j}(k).
```
Here both points have the same within-cell coordinate. Choosing $`\gamma`$ sufficiently small makes all these quantities positive before choosing the period. The quadratic term strictly lowers their overlaps. All other fine-grid knots either have a strictly negative slope at an old contact or positive old slack. A common small amplitude works and affine interpolation gives the full-peak assertion.

One all-size consequence makes the choice of directions explicit. Suppose $`S`$ contains every balanced vector, and let $`r`$ be the number of distinct magnitudes in the nonempty set $`Z`$ above. For each such magnitude assume there are two moved cells of the same color separated by that distance and more than $`4r`$ moved cells of the other color. Take one opposite-color cell outside the translates of the two selected cells by all signed residual magnitudes. There are at most $`4r`$ forbidden positions. Move in the three-cell direction with magnitudes $`1,1,2`$, giving the same sign to the two selected cells and making all entries inward. At every residual magnitude its autocorrelation is nonnegative and at the selected distance it equals one. Construct one such $`u_j`$ per magnitude. For small fixed $`\tau>0`$, $`v-\tau\sum_j u_j`$ is still inward. Give each direction $`\tau u_j/\delta`$ a small probability $`\delta`$ and the rescaled remainder the remaining probability. The mean is $`v`$. The contribution at the selected magnitude grows as $`\tau^2/\delta`$, while the remainder's contribution stays bounded. The prescribed-mean construction applies.

There is a limitation on a whole interval of zero slopes. If a profile $`f`$ is symmetric within each native cell and $`\bar f`$ is its vector of cell means, then
```math
\int_k^{k+1}C_f(t)\,dt=\frac{C_{\bar f}(k)+C_{\bar f}(k+1)}2 .
```
The two subcell coordinates range over one triangle for cell pairs at separation $`k`$ and the other triangle at separation $`k+1`$. Simultaneous reflection interchanges the triangles, so each contributes half the product of the cell means. If $`k,k+1\in Z`$ and $`A_v(k)+A_v(k+1)\le0`$, this integral is at least $`m`$ for every symmetric profile with means $`a+\epsilon v`$. Such profiles cannot lower the full peak. This identifies a remaining difficulty when consecutive zero-slope knots persist. [Earlier triangle identity for fixed-mean refinements](README.md#necessity) · [Asymmetric exchanges at consecutive zero-slope knots](adjacent-contacts.md)

## Exact examples with four consecutive maximizing shifts on each sign

Cell indices start at zero. Both examples have all cells among the maximizing endpoints. An individual cell is counted as changed if the profile differs from the chosen binary coloring on a set of positive measure in that cell.

**Four changed cells are necessary even at finite amplitude.** On the 54-cell word `110011111000010000000111100000000111011111111001011100` the distance columns have rank 51. With $`c=3`$ the vectors $`z_i`$ lie in a plane. Exactly three red–blue pairs have coincident vectors, namely $`(0,53),(1,52),(5,48)`$. No cell's vector is a strictly positive two-point average of the vectors of two distinct cells of the other color. The verifier obtains the plane coordinates by rational row reduction and checks the segment tests with integer cross products. Consequently any nontrivial direction changing at most three native cells must change just one of the three pairs. Each has nonnegative slope at some old contact. A change confined to a red and a blue cell has $`A_v(k)\le0`$ at every nonzero integer $`k`$, even with arbitrary variation inside the cells. Its native slopes depend only on the means. This proves the lower bound for all amplitudes and real distances, including comparison with the original color complement.

Take
```math
v=-55998 e_6+18179 e_{17}+25210 e_{18}+12609 e_{27}.
```
This vector belongs to $`S`$. From cell 6 each of the three destinations has weakly smaller gradient at every maximizing shift. Together they cover all fifteen contacts strictly, with largest slope $`-12609`$. At $`\epsilon=1/1260900`$ the normalized peak decreases from $`13/27`$ to $`433/900`$, attained at shifts $`6,8`$. The exact nonnegative implementation realizes the complementary profile. The earlier two-distance move gives a larger finite decrease on this word. The new calculation determines the minimum number of changed native cells and gives strict first variation on the full maximizing set. [Previous end-transfer obstruction and finite move](end-depths.md#two-finite-checks-on-the-scope)

**Three cells suffice at second order, and four are necessary at first order.** On the 34-cell word `1111101000010000001010001111111100` the contact set, ordered for the calculations, is
```math
3,4,5,6,8,\quad -8,-10,-11,-12,-13,-15 .
```
Its peak is eight, and the distance columns have full balanced rank 33. With $`u=-5e_2+3e_{14}+2e_{22}`$ the only zero-slope contact is $`-8`$, where $`A_u(-8)=6`$. The change $`a+u/50`$ lowers the full normalized peak from $`8/17`$ to $`9997/21250`$. No two-cell change lowers the peak at finite amplitude, by the same quadratic sign and the pair slopes. No direction on three cells has strictly negative slope at every contact. To verify the last assertion, choose a single source or sink and two cells of the other color. The split fraction lies in $`[0,1]`$. The slope per unit moved is affine with its two endpoint values in $`\{-2,-1,0,1,2\}`$. It suffices to test one point in each interval cut by $`0,1/3,1/2,2/3,1`$ since a strictly feasible fraction would have an open neighborhood of feasible fractions in $`[0,1]`$. This native lower bound again applies to real distances by cell averaging. The four-cell direction $`-e_2-e_{27}+e_{14}+e_{32}`$ has maximum contact slope minus one.

On this same word put $`v'=-2e_2+e_{10}+e_{13}`$. The cell-constant direction $`u+v'`$ has zero slope at $`-8`$ and autocorrelation minus one there. Its overlap at that shift is $`8+\epsilon^2`$ for every amplitude. In each cell use $`2u`$ in the two outer quarters and $`2v'`$ on the middle half. This has **exactly the same native means**. At $`-8`$ its autocorrelation is $`2(A_u(-8)+A_{v'}(-8))=2(6-2)=8`$. The other old maximizing quarter-grid knots have strictly negative slopes. At $`\epsilon=1/1200`$ the full normalized peak becomes $`1439999/3060000`$, uniquely at $`-8`$. Integer overlaps on the quarter grid check every real shift by interpolation. The verifier constructs the ordinary distance coefficients of the complement and checks every fine-cell height. Dilation of either example by a positive integer $`e`$ preserves the normalized improvement and turns each original four-member run into $`3e+1`$ consecutive maximizing shifts.

**Scope and attribution.** These are structural partial results. The finite examples already have starting ratios above Haugland's published upper bound. The continuous formulation, finite minimax and the elementary-vector decomposition are prior results. The distance identity on subcells, the resulting prescribed-mean descent criterion, the application of the dual and the exact support distinctions are submitted for independent review. The bounded check covered Haugland, White, the switching-potential discussion, the fixed-mean refinement note, the formal problem, both permanent branches and the existing campaign. The exact constant and full finite nonattainment remain open. [Haugland](https://arxiv.org/abs/1609.08000) · [White](https://arxiv.org/abs/2201.05704) · [Switching potential](https://az9713.github.io/proof-foundry/) · [Fixed-mean subdivisions](https://hexagonmath.org/pdf/2612.00872v1) · [Formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/) · [Exact verifier](check_cell_transfers.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
