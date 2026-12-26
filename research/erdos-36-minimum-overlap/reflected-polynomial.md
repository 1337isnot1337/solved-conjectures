# Interpolating the first variation on both signs in Erdős #36

**Partial theorem.** An [internal review](https://github.com/1337isnot1337/solved-conjectures/pull/2940#issuecomment-8082825334) checked the interpolation proof and reproduced the example. A polynomial of the coloring gives a sufficient condition to lower the peak even when the maximizing shifts form long runs on both signs. The left half may disagree with its reflection in either direction. The condition counts the sign changes of the polynomial and needs a weak first move. We give a separate criterion for realizing the improvement by ordinary distance exchanges. We also give an exact polynomial test beyond the sign-change bound.

On a [26-cell example](#a-partition-with-a-directed-path), every cell is a maximizing endpoint. With the specified change of cell means, the single incidence direction has the wrong sign on two intervals and the earlier directed path test is inconclusive. The new construction gives an ordinary exchange lowering the full peak. [Exact replay](check_reflected_polynomial.py)

## The two tests

Let $`a_i`$ be the red indicators of a word on $`L=2n`$ cells numbered from zero with $`n`$ red cells. Put $`b_i=1-a_i`$ and $`\sigma_i=b_i-a_i`$ on the board and extend all vectors by zero. Use
```math
\begin{aligned}
[x,y]_k&=\sum_i x_i y_{i+k},\quad C(k)=[a,b]_k,\quad m=\max C,\quad K=\{k:C(k)=m\},
\\ B_x(k)&=[x,b]_k-[a,x]_k,\quad A_x(k)=[x,x]_k,
\\ H_k(i)&=b_{i+k+1}-b_{i+k}+a_{i-k-1}-a_{i-k}.
\end{aligned}
```
The change in the overlap on adding $`x`$ is $`B_x-A_x`$. For profiles use integrals. The overlap of step profiles is affine between successive grid shifts. A balanced profile in the unit box with peak strictly below $`m`$ excludes attainment of the limiting ratio by this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For $`X=\cos t`$ use the polynomials
```math
C_j(X)=\frac{\cos((j+1/2)t)}{\cos(t/2)},\qquad
S_j(X)=\frac{\sin((j+1/2)t)}{\sin(t/2)},\qquad T_j(X)=\cos(jt).
```
The subscript distinguishes $`C_j`$ from the overlap $`C(k)`$. Each family has degree $`j`$ at index $`j`$ by the cosine recurrence. Write
```math
e_i=a_i+a_{L-1-i}-1,\qquad
G(X)=\sum_{\ell=0}^{n-1}e_{n+\ell}C_\ell(X).
\tag{1}
```
Balance gives $`G(1)=0`$. Assume $`G\ne0`$ and let $`r`$ count its distinct roots of odd multiplicity in $`(-1,1)`$. The excluded case has every mirror pair of opposite colors and hence exactly half of each color in the middle half. The [central mass bound](central-mass.md) excludes it at ratios at most $`0.382`$.

Fix a **weak move** $`d`$ with
```math
\sum_i d_i=0,\qquad \sigma_i d_i\ge0,\qquad B_d(k)\le0\quad(k\in K).
\tag{2}
```
Write $`M=\{i:d_i\ne0\}`$, $`Z=\{k\in K:B_d(k)=0\}`$, and $`E=\{k:k,k+1\in Z\}`$. For $`k\in E`$ its inner magnitude is $`j(k)=\max(k,-k-1)`$. The intervals on the two signs with inner magnitude $`j`$ start at $`j`$ and $`-j-1`$.

**Integer shifts.** Suppose the central $`2w`$ cells $`n-w,\ldots,n+w-1`$ lie in $`M`$, with $`1\le w\le n`$. If
```math
|k|+r\le w-2\qquad(k\in Z),
\tag{3}
```
there is an inward balanced move on the original cells with **strictly negative** first variation at every maximizer. It suffices to perturb $`d`$ by a small symmetric balanced vector on the central cells.

**Tied intervals.** Suppose now that $`M`$ is the whole board. If
```math
j(k)+r\le n-1\qquad(k\in E),
\tag{4}
```
a balanced box-valued profile strictly lowers the full real peak. The isolated members of $`Z`$ may be arbitrarily far away. There is no restriction on the changes of the opposite counts along a run.

Empty sets impose no restrictions. The [ordinary distance conditions](#ordinary-distance-exchanges) below apply to both conclusions. The proof of (4) also gives an interval correction supported on the central $`2w`$ cells if $`n`$ on its right side is replaced by $`w`$.

For example, if a finite minimizer has **no** [strict color comparison](mirror-paths.md#necessary-flow-for-a-finite-minimizer), it admits a strictly inward move in (2). For every such move it must have an interval of zero slopes with inner magnitude at least $`n-r`$. Moreover the interval probability required by the earlier argument must give positive mass to such intervals. The precise polynomial obstruction is given below.

## Two moment identities

Use the inner product
```math
\langle P,Q\rangle=\frac2\pi\int_0^\pi
P(\cos t)Q(\cos t)\sin^2t\,dt .
```
Throughout this section $`0\le j\lt L`$. For an antisymmetric vector $`z`$ and a symmetric balanced vector $`y`$, each supported on the central $`2w`$ cells, define
```math
P_z=\sum_{\ell=0}^{w-1} z_{n+\ell}S_\ell,\qquad
(X-1)Q_y=\sum_{\ell=0}^{w-1} y_{n+\ell}C_\ell.
```
The second polynomial on the right vanishes at one. These maps are bijections onto the polynomials of degrees at most $`w-1`$ and $`w-2`$ respectively, taking a negative degree bound to mean the zero space.

The two signs give exactly the same responses on these spaces.
```math
\begin{aligned}
H_j\cdot z=H_{-1-j}\cdot z
&=[e,z]_{j+1}-[e,z]_j=\langle G P_z,C_j\rangle,
\\ B_y(j)=B_y(-j)&=-[e,y]_j=\langle G Q_y,T_j\rangle.
\end{aligned}
\tag{5}
```
Indeed, $`H_k\cdot z`$ is the forward difference at $`k`$ of $`[z,b]_k+[a,z]_k`$. Reflection makes that sum $`[e,z]_k`$, an odd sequence. The negative-side difference therefore agrees with the positive one. Similarly $`[y,b]_k-[a,y]_k=-[e,y]_k`$ is even. This uses the on-board complement, including at the ends.

To verify the integrals, center the Fourier sum by using the phase $`\exp(\mathrm i(i-n+1/2)t)`$ at cell $`i`$. The transforms of $`e,z,y`$ are respectively
```math
2\cos(t/2)G,\qquad 2\mathrm i\sin(t/2)P_z,\qquad
2\cos(t/2)(X-1)Q_y.
```
In the product of the conjugate first transform and the second, the coefficient at lag $`j`$ is $`[e,z]_j`$. Its integral involves $`2\sin t\sin(jt)`$. Taking the difference uses $`\sin((j+1)t)-\sin(jt)=\sin t\,C_j(X)`$. The first transform times the third is $`-2\sin^2t\,GQ_y`$. This proves (5).

## Why sign changes give interpolation

Choose the sign of the product $`R`$ of the $`r`$ linear factors from the sign changes so that $`GR\ge0`$ on $`[-1,1]`$. For any list of distinct inner magnitudes satisfying $`j+r\le w-1`$, the interval rows on antisymmetric vectors are independent. In fact if a linear combination vanishes, set $`P=\sum_j c_j C_j`$ with its coefficients and choose $`P_z=RP`$. The degree bound permits this choice. Equation (5) gives
```math
0=\langle GRP,P\rangle .
```
The weight is positive except at finitely many points in the open interval, so $`P=0`$. The $`C_j`$ have distinct degrees, giving $`c_j=0`$. For the integer rows use $`P=\sum_j c_j T_j`$ and $`Q_y=RP`$ instead, with $`j+r\le w-2`$. Thus arbitrary responses can be prescribed by magnitude. Opposite signs at one magnitude receive the same value.

For (3), prescribe $`B_y(k)=-1`$ on $`Z`$. Then $`d+\tau y`$ stays inward and has strictly negative slopes on $`K`$ for sufficiently small $`\tau>0`$. Taking a sufficiently small positive multiple lowers the peak by interpolation. For (4), prescribe $`H_k\cdot z=-1`$ on $`E`$. Use $`d-\tau z,d+\tau z`$ on the two halves of each cell. At $`k+h`$ with $`0\le h\le1`$, the [first variation](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) is
```math
(1-h)B_d(k)+hB_d(k+1)+\tau\min(h,1-h)H_k\cdot z .
```
For small positive $`\tau`$ this gives the strict sign in every open maximizing interval. To handle the integer knots too, apply the [inward pulses with a correction of the means](harmonic-correction.md#realizing-the-correction-without-losing-the-interiors). For unrestricted transfers the pair $`\sigma\pm\mathbf1`$ points inward and satisfies the required inequality
```math
A_\sigma(k)+A_{\mathbf1}(k)-B_\sigma(k)
=m-C(-k)+L-|k|>0\qquad(k\in Z).
```
This is the [unrestricted version of the construction](mirror-paths.md#getting-strict-descent-at-the-integers-as-well). The strict signs at every cell in (2) are used here.

### Exact obstruction for arbitrary magnitudes

Write $`U_\ell(\cos t)=\sin((\ell+1)t)/\sin t`$. These polynomials form an orthonormal basis in each bounded degree for our inner product, by sine orthogonality. Thus an antisymmetric correction supported on the central $`2w`$ cells with strict interval signs fails to exist **if and only if** there is a probability $`p`$ on the distinct inner magnitudes of $`E`$ with
```math
G\sum_j p_j C_j\ \in\ \mathop{\mathrm{span}}\{U_\ell:\ell\ge w\}.
\tag{6}
```
Only indices up to the degree of the product need be kept. Indeed, separation from the open negative orthant gives a probability annihilating every such response. Group the two signs by (5), then use the full range of $`P_z`$. The converse follows by pairing with any $`P_z`$. The same proof with $`T_j`$ and cutoff $`w-1`$ tests strict integer slopes on a specified set of magnitudes using balanced symmetric vectors. Allowing arbitrary nonzero signed coefficients instead of probabilities tests failure of row independence.

In particular any probability on intervals annihilating the entire unrestricted midpoint map gives (6) at $`w=n`$. The sign-change proof forces at least one inner magnitude $`j\ge n-r`$ in its support. A solution of (6) alone need not annihilate the symmetric vectors, so it does not certify a local minimum.

## Ordinary distance exchanges

For a signed integer $`s`$ use $`F_s(i)=a_{i+s}-a_i`$ when both cells are on the board, zero otherwise. For $`1\le s\lt L`$ put
```math
V_s=F_s+F_{-s},\quad D_s=F_s-F_{-s},\quad
S=\mathop{\mathrm{span}}\{V_s\},\quad O=\mathop{\mathrm{span}}\{D_s\}.
```
Use the same on-board rule on step functions for real distances. An ordinary exchange is a nonnegative linear combination of the $`V_s`$ of the original coloring, giving final heights in the box. All such exchanges preserve total mass.

* For (3) it suffices that $`d,y\in S`$. This holds if the even columns have rank $`L-1`$, since they are balanced. A small signed combination is implemented up to complement by subtracting its coefficients from $`1/n`$ at each positive integer distance, using $`\sum_s V_s=n\sigma`$. Complementing reflects the overlap and preserves the peak.
* For (4) it suffices that $`d\in S`$, that $`H z\in H O`$ for the matrix of rows in $`E`$, and that either $`\mathbf1\in O`$ or the first Fourier harmonic of $`a`$ is nonzero. The last alternative holds at $`m/n\le2/5`$ by [the first harmonic estimate](harmonic-correction.md#why-the-first-harmonic-is-present-at-low-peaks). Use the same pulse proof with a preimage in $`O`$, using [the harmonic pairs](harmonic-correction.md#the-correction-on-integer-contacts) if necessary. Its subdivision and complement identities give ordinary coefficients.

Here is a sufficient condition for the second implementation that only needs $`d`$ and the ranks, in addition to (4). Let
```math
(I d)_i=\sum_{\ell\lt i}d_\ell+\tfrac12d_i.
```
Suppose $`d\in S`$, the odd columns have rank $`L-1`$ and $`\sigma\cdot I d\ne0`$. Since $`d`$ is balanced, $`I d`$ vanishes off the board. The centered difference identity $`(I d)_{i+1}-(I d)_i=(d_{i+1}+d_i)/2`$ gives
```math
H_k\cdot I d=-\tfrac12(B_d(k)+B_d(k+1))=0\qquad(k\in E).
```
Indeed the forward difference of $`[I d,b]_k`$ acts by the backward difference on the first argument with a minus sign, and that of $`[a,I d]_k`$ acts directly on the second. Each odd column is perpendicular to $`\sigma`$ since an unlike pair contributes equally at its ends. By rank, $`O=\sigma^\perp`$, which contains $`\mathbf1`$. Replace $`z`$ by
```math
z-\frac{\sigma\cdot z}{\sigma\cdot I d}I d\ \in O
```
without changing the responses. The same correction works with any vector in the kernel of $`H`$ pairing nontrivially with $`\sigma`$.

## A partition with a directed path

Take `11000000110111110110101000`. Here $`n=13`$, $`m=6`$, all cells occur as endpoints of maximizing pairs and
```math
K=(-10,-8,-7,-6,1,2,3,4,5,6,7,10).
```
In the same order the slopes of the following strictly inward move are $`(-41,0,0,0,0,0,0,0,0,0,0,-51)`$.
```math
\begin{aligned}
d={}&(-1,-1,10,2,1,1,1,1,-10,-2,8,-1,-1,
\\ &-1,-12,-7,1,-1,-1,1,-9,1,-11,12,12,7).
\end{aligned}
```
Since $`A_d(4)=-155`$, the native move raises the peak at every positive amplitude. Both distance ranks are 25. The [graph](mirror-paths.md#the-graph) has marks 1 and 7 on opposite signs and the path $`7\to10\to18=7^*`$ using inner magnitudes 3 and 7. This prevents the earlier path criterion from giving the correction at these means. The sum of the odd columns has response 12 at each mark.

The polynomial is
```math
\begin{aligned}
G(X)=2(1-X)\big(&512X^9+256X^8-768X^7-320X^6+384X^5
\\ &+128X^4-80X^3-20X^2+8X+1\big).
\end{aligned}
```
A rational Sturm count gives $`r=5`$, and the largest inner magnitude is 7. Thus (4) holds with equality there. Choose the antisymmetric vector whose right half in increasing index order is
```math
(0,1,-1,0,-1,-2,-2,-2,2,-2,0,-3,-2).
```
It gives $`H_j\cdot z=-1`$ for every $`0\le j\le7`$. We have $`\sigma\cdot z=4`$ and $`\sigma\cdot I d=18`$. Hence $`u=9z-2I d\in O`$ satisfies $`H_k\cdot u=-9`$ on the eight rows under consideration, $`k\in E=\{-8,-7,1,2,3,4,5,6\}`$. The zero shift is outside $`E`$. There $`H_0\cdot I d=-58`$, giving $`H_0\cdot u=107`$.

### An explicit exchange

Use $`N=2048`$ subcells per cell and $`t=2^{-48}`$. On the first quarter use direction $`d-u/60`$. On the second quarter alternate $`d-|d|`$ and $`d+|d|`$ for 256 periods, one subcell per value. Reflect onto the second half reversing the deviations from $`d`$. Write $`W`$ for the resulting direction. The two deviations are in $`O`$ since $`\sigma\cdot |d|=\sum_i d_i=0`$. Also $`|u_i|\le60|d_i|`$. Hence $`a+tW`$ is balanced and in the box.

At integer shifts the products give
```math
7200 A_W(k)=7200 A_d(k)+3600 A_{|d|}(k)+A_u(k).
```
The minimum over $`Z`$ is 32795 at shift 4. The [checker](check_reflected_polynomial.py) directly multiplies the reversed red polynomial by the blue polynomial on the fine grid, packing the coefficients in disjoint byte blocks wide enough to prevent carries. Among all 106,495 fine lags it verifies that the unique peak of $`a+tW`$ is at shift 4 with value
```math
6-\frac{6559}{1440}t^2.
```
Interpolation accounts for the entire real line.

For implementation write $`d=\sum b_s V_s`$, $`u=\sum p_s D_s`$ and $`|d|=\sum q_s D_s`$. The [odd mask identity](adjacent-contacts.md#what-a-distance-exchange-can-do-on-the-two-halves-of-a-cell) applied to one interval and its reflected partner costs at most $`8s`$ in absolute coefficients for $`D_s`$. This follows by subtracting two telescoping sums, each with $`s`$ four-term masks. The exact expansions give
```math
\sum_s |b_s|+8\sum_s s\left(|p_s|/60+512|q_s|\right)
\lt 51970580\lt\frac1{13Nt}.
```
Thus subtracting the scaled signed coefficients from the uniform fine-grid reserve $`1/(13N)`$ gives nonnegative weights and realizes the complement. Its peak occurs at shift $`-4`$. This example addresses the prescribed weak move and lies above the known upper bound for a minimizing ratio. It makes no claim that other changes of the means fail.

Run `python3 -I -O -B check_reflected_polynomial.py` here. In addition to the example the script tests (5) on bases, for every balanced word of lengths four through ten. The internal review reproduced the original checks. We added a separate check of the zero shift after that review. The general proof is written and has no Lean verification.

**Scope and comparison.** [Fang](https://hexagonmath.org/pdf/2612.00872v1) studies fixed-mean subdivisions. [Ercan, sections 6–7 and 14](https://hexagonmath.org/pdf/2612.07534v1) studies stationary probabilities and contact restrictions. The earlier [reciprocal criterion](moving-cell-means.md#a-reciprocal-polynomial-criterion-for-two-signs) concerns the polynomial of a moving direction, and the [endpoint criterion](endpoint-correlations.md) uses the antisymmetric part of the coloring. Here the polynomial comes from its symmetric part. The new argument interpolates the responses by magnitude and uses the existing pulse and distance identities to turn the signs into descent. Finding suitable weak moves, ruling out the general obstruction and determining the exact constant remain open. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
