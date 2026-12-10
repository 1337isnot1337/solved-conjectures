# Geometric exchanges at consecutive maximizing shifts

A balanced binary partition on $`L=2n`$ cells has red indicators $`a_0,\ldots,a_e`$, where $`e=L-1`$. Both $`a`$ and its on-board complement $`b`$ are zero off the board. Write $`c_k=\sum_i a_i b_{i+k}`$, $`m=\max_k c_k`$ and call $`k`$ a contact when $`c_k=m`$. It is paired when $`c_{-k}=m`$ also. Between integer knots, the step profile's overlap is affine. A balanced profile in the unit box with a smaller peak excludes finite attainment for this partition. The exact Erdős constant and unrestricted finite attainment remain open. The results below await independent mathematical review. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704#page=2)

**Theorem.** Suppose every contact is paired. For some $`0\lt q\lt1`$ suppose
```math
\sum_{i=0}^e (a_i+a_{e-i}-1)q^i=0,\qquad
\lambda=\frac{q}{(1-q)^2}\le 2m.
```
Then a change of the cell means strictly lowers the full peak. If the two discounted red masses $`\sum_i a_iq^i`$ and $`\sum_i a_{e-i}q^i`$ agree, a positive combination of ordinary integer distance exchanges does so at arbitrarily small amplitude. In particular, for **any palindrome**, a single zero of $`\sum_i(2a_i-1)q^i`$ in the indicated range suffices. There is no restriction on the number or length of tied intervals or on the curvature of either same-color autocorrelation. An alternative to the inequality on $`\lambda`$ is given in the proof.

For arbitrary words, including unpaired contacts and nonzero endpoint moments, the comparison below gives a sufficient inequality for the same ordinary exchange. On a 52-cell palindrome a selected autocorrelation bends upward inside a run of six maxima. The theorem applies and an explicit geometric exchange lowers $`6/13`$ below $`9/20`$. A separate exhaustive check excludes every palindromic partition through 56 cells with three or more consecutive maximizing shifts. On an asymmetric 40-cell word the entire cone of geometric exchanges has a positive first variation at one contact, yet a finite geometric move improves the peak.

## The equation on the signed lags

Use the nearest-neighbor second difference $`\Delta`$ on the integers. On the board let $`\Delta_N`$ omit each off-board edge, and solve $`(I-\lambda\Delta_N)g=a`$. The matrix has row and column sums one and is strictly diagonally dominant. The discrete maximum principle gives $`0\lt g_i\lt1`$ because the board is connected and both colors occur. Also $`\sum g_i=n`$. Write $`\alpha=g_0`$, $`\beta=g_e`$ and put
```math
\delta=\frac{1-\alpha-\beta}{2},\qquad
\theta_k=\frac{1+\mathop{\mathrm{sgn}}(k)(\alpha-\beta)}2\quad(k\ne0).
```
Here and below $`\mathop{\mathrm{sgn}}(k)`$ is the sign of the lag. For $`0\le r\le L`$ set
```math
P(r)=\sum_{i\lt r}(a_i-a_{e-i})=c_r-c_{-r},\qquad
Z(r)=\sum_{i\lt r}(a_i+a_{e-i}-1),
```
where the sums start at zero. The equality for $`P`$ follows by subtracting the two signed counts, whose red autocorrelation terms cancel. Both prefix functions vanish at $`0,L`$. Write $`\bar g_i=1-g_i`$ on the board and extend both by zero. Define
```math
T(k)=\sum_i[g_i b_{i+k}+a_i\bar g_{i+k}],\qquad
W(k)=T(k)-\theta_k(c_k-c_{-k})+\delta Z(\lvert k\rvert).
```
Take $`W(0)=T(0)`$. The first variation along $`g-a`$ is $`T(k)-2c_k`$. The corrected overlap has boundary values $`W(-L)=W(L)=0`$ and satisfies
```math
(I-\lambda\Delta)W(k)=
\begin{cases}
(2-\theta_k)c_k+\theta_k c_{-k}+\delta Z(\lvert k\rvert),&0\lt\lvert k\rvert\lt L,
\\ \lambda,&k=0.
\end{cases}
```

To verify this, extend $`g`$ by zero. On the full integer line its equation acquires the source $`\lambda[\alpha(\mathbf1_0-\mathbf1_{-1})+\beta(\mathbf1_e-\mathbf1_L)]`$, with $`\mathbf1_j`$ the point mass at $`j`$. The complement has the same formula with the two endpoint values complemented. Apply the second difference to the smoothed factor in each summand of $`T`$. For $`0\lt k\lt L`$, the extra source divided by $`\lambda`$ is
```math
\alpha(b_k-b_{k-1})+(1-\beta)(a_{e-k}-a_{e-k+1})
=-\theta_k\Delta P(k)+\delta\Delta Z(k).
```
Interchanging colors gives the negative-lag formula. At zero the extra source before the correction, divided by $`\lambda`$, is $`\alpha+\beta+(1-2\alpha)a_0+(1-2\beta)a_e`$. Passing to $`W`$ adds $`(\alpha-\beta)(a_0-a_e)-2\delta(a_0+a_e-1)`$. Their sum is one. This calculation includes the change of sign at the origin.

The mass-one kernel on the full line for $`(I-\lambda\Delta)^{-1}`$ is
```math
K(j)=\frac{1-q}{1+q}q^{\lvert j\rvert}.
```
Substitution gives a unit source at zero and zero elsewhere. Continue $`g`$ constantly with value $`\alpha`$ on the left and $`\beta`$ on the right. It equals $`K`$ convolved with $`a`$ continued by the same constants, by the equation and uniqueness of its bounded solution. Evaluating at the endpoints gives
```math
\alpha=(1-q)\sum_iq^ia_i+q^L\beta,\qquad
\beta=(1-q)\sum_iq^ia_{e-i}+q^L\alpha .
```
Thus the polynomial condition in the theorem is exactly $`\delta=0`$. Equality of the two discounted masses is exactly $`\alpha=\beta`$.

Under the polynomial condition the source for $`W`$ away from zero is at most $`2m`$. When $`\lambda\le2m`$ the same bound holds at zero. Both boundary values are strictly below $`2m`$. The discrete strong maximum principle gives $`W(k)\lt2m`$ everywhere in the interior. Indeed an interior maximum of at least $`2m`$ would have to equal $`2m`$ and propagate to both neighbors, reaching the boundary. At a paired contact $`T(k)=W(k)`$. Alternatively, if
```math
\sum_i a_i(1-g_i)\le m,
```
then $`W(0)=2\sum_i a_i(1-g_i)\le2m`$. Applying the same comparison separately on the two half intervals yields strictness at every nonzero contact for any $`\lambda>0`$. All inactive knots have positive slack. A sufficiently small move toward $`g`$ therefore strictly improves the peak on all real shifts.

There is a scale test using only the number $`J`$ of color changes between consecutive cells. If $`Jq/(1-q^2)\le m`$, the last energy condition holds. To prove it, follow the word by its reversal on a circle of length $`2L`$. The reflected extension of $`g`$ solves the circle equation there. On this circle there are $`J`$ red-to-blue edges in either orientation. A displacement by $`j`$ carries at most $`J\lvert j\rvert`$ red starting points to blue, by counting crossings of those edges. Averaging with $`K`$ gives twice the original lost red mass, since the two halves contribute equally. Using $`\sum_j\lvert j\rvert K(j)=2q/(1-q^2)`$ proves the bound.

## Ordinary exchanges and a comparison for unpaired contacts

For an ordinary distance $`s`$ let $`V_s(i)=\sum_{j=i\pm s,\ 0\le j\lt L}(a_j-a_i)`$. Put $`U_s=V_s+V_{L-s}`$. This takes the difference across both circular neighbors, including multiplicity two when $`s=n`$. Let $`g^\circ`$ solve the same averaging equation on the circle. Periodizing $`K`$ gives
```math
g^\circ-a=\frac{q(1-q)}{(1+q)(1-q^L)}D_q,\qquad
D_q=\sum_{s=1}^{L-1}q^{s-1}U_s .
```
Indeed a jump with residue $`s`$ has total mass proportional to $`q^s+q^{L-s}`$; jumps of residue zero leave the word fixed. If $`\alpha=\beta`$ the path solution already solves the circle equation. This proves the ordinary-exchange conclusion of the theorem.

The discrepancy in general is one explicit vector. Its entries are
```math
g_i-g_i^\circ=
\frac{q(\alpha-\beta)}{(1+q)(1-q^L)}
(q^i-q^{e-i}).
```
Adding the closing edge adds $`\lambda dd^{\mathsf T}`$ to $`I-\lambda\Delta_N`$, where $`d=\mathbf1_0-\mathbf1_e`$. Consequently the discrepancy is $`\lambda(\alpha-\beta)(I-\lambda\Delta_{\mathrm{circle}})^{-1}d`$. Subtracting the two adjacent translates of the periodized kernel gives the display.

Here is a test using the original signed counts. Define $`F(0)=\lambda`$ and $`F(j)=(2-\theta_j)c_j+\theta_j c_{-j}`$ for $`j\ne0`$ on the entire line, with counts zero outside the board's lag range. Set
```math
E_q=\frac{2q}{1-q^2}\left(\lvert\delta\rvert+
\lvert\alpha-\beta\rvert\frac{1-q^n}{1+q^n}\right).
```
If at every active signed $`k`$ one has
```math
2m-(K*F)(k)>\theta_k(m-c_{-k})+E_q ,
```
then $`D_q`$ strictly lowers the full peak to first order. The criterion allows distinct endpoint colors and unpaired maxima inside or outside long tied runs.

For the proof let $`R`$ be the inverse of $`I-\lambda\Delta`$ on the interior signed lags with zero values at $`\pm L`$. Write $`u(k)=Z(\lvert k\rvert)`$. The recurrence gives $`W=RF+\delta Ru`$. Since $`F\ge0`$, its full-line convolution with $`K`$ is nonnegative at the endpoints, so $`RF\le K*F`$ by comparison. Moreover,
```math
\lvert Ru(k)-u(k)\rvert\le \sum_j\lvert j\rvert K(j)=\frac{2q}{1-q^2}.
```
To see this, start a simple symmetric random walk at $`k`$. At each time before stepping, stop with probability $`1/(1+2\lambda)`$, independently. On the line its stopping displacement has law $`K`$ by the same recurrence. Stopping also on first reaching $`\pm L`$ gives expected payoff $`Ru(k)`$ because $`u`$ vanishes at the boundary. Since $`u`$ is 1-Lipschitz, the error is bounded by the expected absolute displacement at the earlier stop. Conditional on the independent geometric time, the absolute displacement is a submartingale up to that fixed time. Its expected value cannot increase on stopping earlier.

At an active $`k`$ this bounds $`T(k)-2m`$ from above by $`(K*F)(k)-2m+\theta_k(m-c_{-k})+2q\lvert\delta\rvert/(1-q^2)`$. Passing from the path to the circle costs at most $`\sum_i\lvert g_i-g^\circ_i\rvert`$ because each coefficient $`b_{i+k}-a_{i-k}`$ of the first variation lies in $`[-1,1]`$. Summing the displayed discrepancy gives the remaining term of $`E_q`$. The circular direction is a positive multiple of $`D_q`$, as required.

For example, on `10000001011011101111111010000010` the peak is seven. The positive contacts include one and five through nine, with $`c_{-1}=6`$. Uniform mixing raises the contact at one. At $`q=3/4`$ the left side of the last test exceeds the right side by more than $`3/10`$ at every active knot. Both endpoint corrections are nonzero.

## An upward bend and a first-order obstruction

The palindrome `1001110000000010111110011111100111110100000000111001` has peak twelve at magnitudes $`3,4,5,6,7,8,10,12`$, on both signs. Every cell occurs as an endpoint of a maximizing pair. The negative of the blue autocorrelation takes values $`-12,-12,-11`$ at $`5,6,7`$. This is an upward bend inside the six-shift plateau for the correlation selected by the two red endpoints. The signed color polynomial is positive at $`3/4`$ and negative at $`4/5`$. Hence it has an interior root with $`\lambda\le20\lt24`$. For a direct rational move, $`a+D_{1/2}/8`$ has normalized peak below $`9/20`$, attained at shifts $`\pm6`$. Repeating each cell $`h`$ times transports the move by multiplying each distance by $`h`$. It gives $`5h+1`$ consecutive maxima and the same normalized improvement. [Earlier curvature test](reflected-end-strips.md)

The 40-cell word `0000100100111010111111110101100111000000` has eight consecutive positive contacts. At the active shift six, form the polynomial $`p(q)=\mathcal L_{D_q}(6)=\sum_{s=1}^{39}B_s q^{s-1}`$, where
```math
B_s=\sum_i[U_s(i)b_{i+6}-a_i U_s(i+6)] .
```
The 39 coefficients of $`(1+x)^{38}p(x/(1+x))`$, computed by the binomial theorem, are all positive integers. Their minimum is one and the last is 120. Thus every nonzero positive mixture of these geometric directions raises shift six to first order. At finite amplitude $`a+2D_{1/2}/9`$ has normalized peak below $`79/200`$, attained at shift five, down from $`2/5`$. This identifies an obstruction to an all-words proof using only the first variations of this family. Both example ratios already exceed Haugland's published upper bound. The conclusions about which exchanges improve them are distinct from the bound on the constant. [Earlier exchanges on the 40-cell word](exchange-distances.md) · [Haugland](https://arxiv.org/abs/1609.08000)

## Exact finite check and scope

Through 56 cells a balanced palindrome has length divisible by four, and complementation lets its first cell be fixed red. Of 27,088,870 such representatives, 285,698 have at least three consecutive maximizing shifts, including 44,046 with at least four. **Every one of the 285,698 admits ordinary descent.** For a palindrome the uniform direction has slope $`L-\lvert k\rvert-4m`$ at a contact. Whenever all these slopes are nonpositive, the previously proved single-distance correction gives strict improvement. In the 3,722 remaining cases, including 802 with at least four ties, the scan certifies strictly negative slopes for $`D_q`$ on every contact at some $`q=j/101`$ with $`1\le j\le100`$. The scan also covers all 17,464 representatives with at least two consecutive maxima that pass the endpoint test and fail uniform mixing. [Uniform correction](cell-transfers.md#a-uniformly-weak-decrease-always-gives-a-strict-finite-move)

White's lower bound and Haugland's upper bound already exclude every ratio with denominator at most 28. The larger interval $`(0.379,0.38093)`$ contains no such rational number. The enumeration supplies an improving ordinary distance exchange for each of these tied palindromes. [White, Theorem 1](https://arxiv.org/pdf/2201.05704) · [Haugland's upper bound](https://arxiv.org/abs/1609.08000)

The C++ checker enumerates the half-words with the required population count. It evaluates each slope polynomial by Horner's rule, rounding upwards after scaling by $`2^{28}`$. A strictly negative final upper bound certifies the sign in exact integer arithmetic. Reflection gives the slopes on the other half of the signed lag domain. The Python checker compares the lag equations, endpoint identities, cycle correction and global inequality with direct rational sums on all 350 balanced words through ten cells at two rational scales. It also verifies the root bracket, polynomial obstruction and finite moves on the larger examples. [Enumeration](check_geometric_scan.cpp) · [Rational checks](check_geometric_exchanges.py)

```sh
python3 -I -O -B check_geometric_exchanges.py
c++ -std=c++20 -O3 check_geometric_scan.cpp -o /tmp/erdos36-geometric-scan
/tmp/erdos36-geometric-scan
```

The continuous characterization comes from Swinnerton-Dyer and Haugland. The path resolvent and discrete maximum principle are standard. The signed-lag source and its boundary corrections here give the application to minimum overlap. Earlier campaign work handles longest runs of up to three at every size, along with special classes of longer runs. A bounded search of the original sources, subsequent work, the optimization catalogue and the two repository branches found no general finite-attainment resolution or earlier version of this geometric-exchange criterion. The proof and finite scan leave asymmetric partitions and larger palindromes outside the stated conditions open. [Previous three-shift exclusion](four-consecutive-shifts.md) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White](https://arxiv.org/abs/2201.05704) · [Optimization catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Research review](https://github.com/1337isnot1337/solved-conjectures/pull/1308)
